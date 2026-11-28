(* Generic, C-program-independent allocator model for AutoCorres2.
   TRUSTED: the definitions realloc_rel / free_rel below are the libc
   contract.  See README.md. *)
theory Alloc_Spec
  imports "AutoCorres2_Main.AutoCorres_Main"
begin

text \<open>Ghost allocator table: base address of every live block returned by
  the allocator and its size in bytes.  Installed as the C parser ghost
  state (\<open>ghostty\<close>), so it is a component of the global state.\<close>
type_synonym alloc_table = "addr \<Rightarrow> nat option"

text \<open>Memory typed in \<open>d\<close> keeps its contents.  Untyped bytes may change
  arbitrarily (allocator metadata lives there).\<close>
definition mem_agree :: "heap_typ_desc \<Rightarrow> heap_mem \<Rightarrow> heap_mem \<Rightarrow> bool" where
  "mem_agree d m m' \<equiv> \<forall>a. fst (d a) \<longrightarrow> m' a = m a"

text \<open>Releasing a region makes every byte in it untyped (no object lives there).\<close>
definition release :: "addr set \<Rightarrow> heap_typ_desc \<Rightarrow> heap_typ_desc" where
  "release A d \<equiv> override_on d (\<lambda>_. (False, Map.empty)) A"

text \<open>A candidate block for a fresh allocation of \<open>sz\<close> bytes of element type \<open>'a\<close>:
  non-null, no wrap-around, aligned for \<open>'a\<close>, untyped (so it overlaps no live
  C object: globals, stack frames, other heap objects) and disjoint from every
  live allocator block.\<close>
definition fresh_block :: "'a::mem_type itself \<Rightarrow> alloc_table \<Rightarrow> heap_typ_desc \<Rightarrow> addr \<Rightarrow> nat \<Rightarrow> bool" where
  "fresh_block T tbl d a sz \<equiv>
     0 \<notin> {a ..+ max sz 1} \<and> unat a + sz \<le> addr_card \<and>
     align_of TYPE('a) dvd unat a \<and>
     (\<forall>x \<in> {a ..+ sz}. \<not> fst (d x)) \<and>
     (\<forall>b bsz. tbl b = Some bsz \<longrightarrow> {a ..+ sz} \<inter> {b ..+ bsz} = {})"

text \<open>Typing of a fresh block of \<open>n\<close> elements: \<open>n\<close> root objects of type \<open>'a\<close>
  (as for AutoCorres2 stack allocation, cf. \<open>stack_allocs\<close>).\<close>
definition alloc_typing :: "'a::mem_type ptr \<Rightarrow> nat \<Rightarrow> heap_typ_desc \<Rightarrow> heap_typ_desc" where
  "alloc_typing q n d \<equiv> fold (\<lambda>i. ptr_force_type (q +\<^sub>p int i)) [0..<n] d"

text \<open>Old block of a realloc argument (size 0 for NULL).\<close>
definition old_size :: "alloc_table \<Rightarrow> 'a::c_type ptr \<Rightarrow> nat" where
  "old_size tbl p \<equiv> if p = NULL then 0 else the (tbl (ptr_val p))"

definition realloc_pre :: "alloc_table \<Rightarrow> 'a::c_type ptr \<Rightarrow> bool" where
  "realloc_pre tbl p \<equiv> p = NULL \<or> ptr_val p \<in> dom tbl"

text \<open>The C realloc contract, typed: result NULL with typed memory, typing and
  table unchanged; or a fresh block \<open>q\<close> of \<open>n\<close> elements of \<open>'a\<close>, chosen after
  the old block has been released (so \<open>q = p\<close> and overlap with the old block are
  allowed), holding the old bytes in its first \<open>min old new\<close> bytes; every
  other byte that is typed after the release keeps its value.\<close>
definition realloc_rel ::
  "'a::mem_type ptr \<Rightarrow> nat \<Rightarrow> heap_raw_state \<times> alloc_table \<Rightarrow> ('a ptr \<times> heap_raw_state \<times> alloc_table) set" where
  "realloc_rel p n \<equiv> \<lambda>(h, tbl).
     {(r, h', tbl'). r = NULL \<and> hrs_htd h' = hrs_htd h \<and> tbl' = tbl \<and>
                     mem_agree (hrs_htd h) (hrs_mem h) (hrs_mem h')} \<union>
     {(q, h', tbl'). 
        let osz = old_size tbl p;
            d0 = release {ptr_val p ..+ osz} (hrs_htd h);
            tbl0 = (if p = NULL then tbl else tbl(ptr_val p := None));
            sz = n * size_of TYPE('a)
        in q \<noteq> NULL \<and> fresh_block TYPE('a) tbl0 d0 (ptr_val q) sz \<and>
           hrs_htd h' = alloc_typing q n d0 \<and> tbl' = tbl0(ptr_val q \<mapsto> sz) \<and>
           mem_agree d0 (hrs_mem h) (hrs_mem h') \<and>
           (\<forall>j < min osz sz. hrs_mem h' (ptr_val q + of_nat j) = hrs_mem h (ptr_val p + of_nat j))}"

definition free_pre :: "alloc_table \<Rightarrow> 'a::c_type ptr \<Rightarrow> bool" where
  "free_pre tbl p \<equiv> p = NULL \<or> ptr_val p \<in> dom tbl"

definition free_rel :: "'a::c_type ptr \<Rightarrow> heap_raw_state \<times> alloc_table \<Rightarrow> (unit \<times> heap_raw_state \<times> alloc_table) set" where
  "free_rel p \<equiv> \<lambda>(h, tbl).
     {((), h', tbl').
        let d0 = release {ptr_val p ..+ old_size tbl p} (hrs_htd h)
        in hrs_htd h' = d0 \<and> tbl' = (if p = NULL then tbl else tbl(ptr_val p := None)) \<and>
           mem_agree d0 (hrs_mem h) (hrs_mem h')}"

text \<open>Sanity: the contract is never vacuous (an empty outcome set would act
  as \<open>assume False\<close> for every caller).\<close>
lemma realloc_rel_nonempty: "(NULL, h, tbl) \<in> realloc_rel p n (h, tbl)"
  by (simp add: realloc_rel_def mem_agree_def)

lemma free_rel_nonempty:
  "((), hrs_htd_update (release {ptr_val p ..+ old_size tbl p}) h,
        (if p = NULL then tbl else tbl(ptr_val p := None))) \<in> free_rel p (h, tbl)"
  by (simp add: free_rel_def mem_agree_def Let_def hrs_htd_update hrs_mem_update)

section \<open>Derived facts about the model (proved, not trusted)\<close>

lemma intvl_Suc_mult_split:
  "{x ..+ Suc n * sz} = {x ..+ n * sz} \<union> {x + of_nat (n * sz) ..+ sz}"
proof (intro set_eqI iffI)
  fix y assume "y \<in> {x ..+ Suc n * sz}"
  then obtain k where k: "k < Suc n * sz" "y = x + of_nat k" by (auto simp: intvl_def)
  show "y \<in> {x ..+ n * sz} \<union> {x + of_nat (n * sz) ..+ sz}"
  proof (cases "k < n * sz")
    case True then show ?thesis using k by (auto simp: intvl_def)
  next
    case False
    then have "y = x + of_nat (n * sz) + of_nat (k - n * sz)" "k - n * sz < sz"
      using k by (auto simp: of_nat_diff)
    then show ?thesis by (auto simp: intvl_def)
  qed
next
  fix y assume "y \<in> {x ..+ n * sz} \<union> {x + of_nat (n * sz) ..+ sz}"
  then show "y \<in> {x ..+ Suc n * sz}"
  proof
    assume "y \<in> {x ..+ n * sz}" then show ?thesis by (auto simp: intvl_def)
  next
    assume "y \<in> {x + of_nat (n * sz) ..+ sz}"
    then obtain k where "k < sz" "y = x + of_nat (n * sz) + of_nat k" by (auto simp: intvl_def)
    then have "n * sz + k < Suc n * sz" "y = x + of_nat (n * sz + k)" by (auto simp: add.assoc)
    then show ?thesis unfolding intvl_def by (auto intro!: exI[of _ "n * sz + k"])
  qed
qed

lemma ptr_span_ptr_add_nat:
  "ptr_span ((q::'a::c_type ptr) +\<^sub>p int n) = {ptr_val q + of_nat (n * size_of TYPE('a)) ..+ size_of TYPE('a)}"
  by (simp add: ptr_add_def)

lemma alloc_typing_0[simp]: "alloc_typing q 0 d = d"
  by (simp add: alloc_typing_def)

lemma alloc_typing_Suc:
  "alloc_typing q (Suc n) d = ptr_force_type (q +\<^sub>p int n) (alloc_typing q n d)"
  by (simp add: alloc_typing_def)

lemma alloc_typing_other:
  "a \<notin> {ptr_val q ..+ n * size_of TYPE('a)} \<Longrightarrow> alloc_typing (q::'a::mem_type ptr) n d a = d a"
  by (simp add: alloc_typing_def fold_ptr_force_type_other)

lemma alloc_typing_inside_indep:
  fixes q :: "'a::mem_type ptr"
  shows "a \<in> {ptr_val q ..+ n * size_of TYPE('a)} \<Longrightarrow> alloc_typing q n d a = alloc_typing q n d' a"
proof (induct n)
  case 0 then show ?case by simp
next
  case (Suc n)
  show ?case
    using Suc
    by (auto simp add: alloc_typing_Suc ptr_force_type_split ptr_span_ptr_add_nat
             intvl_Suc_mult_split[where sz="size_of TYPE('a)"] simp del: mult_Suc)
qed

lemma alloc_typing_eq:
  fixes q :: "'a::mem_type ptr"
  assumes "\<And>a. a \<notin> {ptr_val q ..+ n * size_of TYPE('a)} \<Longrightarrow> d a = d' a"
  shows "alloc_typing q n d = alloc_typing q n d'"
proof
  fix a show "alloc_typing q n d a = alloc_typing q n d' a"
    using assms alloc_typing_inside_indep[of a q n d d'] alloc_typing_other[of a q n]
    by (cases "a \<in> {ptr_val q ..+ n * size_of TYPE('a)}") auto
qed

lemma alloc_typing_root_ptr_valid:
  fixes q :: "'a::mem_type ptr"
  assumes nz: "0 \<notin> {ptr_val q ..+ n * size_of TYPE('a)}"
  assumes al: "ptr_aligned q"
  assumes i: "i < n"
  shows "root_ptr_valid (alloc_typing q n d) (q +\<^sub>p int i)"
proof -
  let ?S = "{ptr_val q ..+ n * size_of TYPE('a)}"
  let ?d' = "override_on d stack_byte_typing ?S"
  have eq: "alloc_typing q n d = alloc_typing q n ?d'"
    by (rule alloc_typing_eq) (simp add: override_on_def)
  have stack: "\<forall>a \<in> ?S. root_ptr_valid ?d' (PTR(stack_byte) a)"
  proof
    fix a assume a: "a \<in> ?S"
    have "valid_root_footprint ?d' a (typ_uinfo_t TYPE(stack_byte))"
      using a stack_byte_typing_footprint
      by (auto simp add: valid_root_footprint_def override_on_def)
    moreover have "c_guard (PTR(stack_byte) a)"
      using a nz
      by (auto simp add: c_guard_def c_null_guard_def ptr_aligned_def intvl_def)
    ultimately show "root_ptr_valid ?d' (PTR(stack_byte) a)"
      by (simp add: root_ptr_valid_def)
  qed
  show ?thesis
    apply (subst eq)
    apply (unfold alloc_typing_def)
    by (rule root_ptr_valid_retyps_stack[OF stack al i])
qed

end
