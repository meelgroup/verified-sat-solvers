theory Vec_Alloc
  imports Alloc_Spec
begin

install_C_file "vec.c" [ghostty="alloc_table"]

init-autocorres "vec.c"

section \<open>Allocator prototypes: specifications (trusted libc contract)\<close>

text \<open>The prototype bodies are defined (not axiomatised) by overloading the
  constants that the C parser declared for the bodiless prototypes.  The body
  fails (UB guard) if the precondition is violated and otherwise
  nondeterministically picks an outcome of the contract relation; it reads
  and writes only the raw heap and the ghost allocator table.\<close>

abbreviation (input) realloc_ints_spec ::
  "32 signed word ptr \<Rightarrow> 64 word \<Rightarrow> (exit_status, 32 signed word ptr, globals) exn_monad" where
  "realloc_ints_spec p n \<equiv>
     L2_guarded (\<lambda>s. realloc_pre (ghost'state_' s) p)
      (L2_assume (\<lambda>s. {(r, t). \<exists>h' tbl'.
          (r, h', tbl') \<in> realloc_rel p (unat n) (t_hrs_' s, ghost'state_' s) \<and>
          t = s\<lparr>t_hrs_' := h', ghost'state_' := tbl'\<rparr>}))"

abbreviation (input) free_ints_spec ::
  "32 signed word ptr \<Rightarrow> (exit_status, unit, globals) exn_monad" where
  "free_ints_spec p \<equiv>
     L2_guarded (\<lambda>s. free_pre (ghost'state_' s) p)
      (L2_assume (\<lambda>s. {(r, t). \<exists>h' tbl'.
          (r, h', tbl') \<in> free_rel p (t_hrs_' s, ghost'state_' s) \<and>
          t = s\<lparr>t_hrs_' := h', ghost'state_' := tbl'\<rparr>}))"

overloading ms_realloc_ints_body \<equiv> ms_realloc_ints_body
begin
definition
  "ms_realloc_ints_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(p::32 signed word ptr, n::64 word). realloc_ints_spec p n)
     (\<lambda>upd. locals_update (cupdate 2 upd))"
end

declare_prototype ms_realloc_ints_body_def
done

overloading ms_free_ints_body \<equiv> ms_free_ints_body
begin
definition
  "ms_free_ints_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>p::32 signed word ptr. free_ints_spec p)
     (\<lambda>upd. (\<lambda>s. s))"
end

declare_prototype ms_free_ints_body_def
done

autocorres [no_heap_abs = ms_realloc_ints ms_free_ints] "vec.c"

section \<open>Heap typing facts for this program (no addressable fields: \<open>\<T> = []\<close>)\<close>

lemma addressable_field_trivial: "vec.addressable_field r f t \<Longrightarrow> r = t \<and> f = []"
  by (erule vec.addressable_field.cases) (auto simp: \<T>_def)

lemma ptr_valid_root: "PTR_VALID('a::mem_type) d p \<longleftrightarrow> root_ptr_valid d p"
  unfolding vec.ptr_valid_def vec.ptr_valid_u.simps[of _ d]
  apply (auto simp add: root_ptr_valid_root_ptr_valid_u_conv dest!: addressable_field_trivial)
  apply (rule exI[of _ "typ_uinfo_t TYPE('a)"], rule exI[of _ "[]"], rule exI[of _ "ptr_val p"])
  apply (simp add: vec.addressable_field.addressable_field_refl)
  done

lemma root_ptr_valid_frame:
  fixes p :: "'a::mem_type ptr"
  assumes "\<forall>a \<in> ptr_span p. d' a = d a"
  shows "root_ptr_valid d' p \<longleftrightarrow> root_ptr_valid d p"
  using valid_root_footprint_cong_state[of "typ_uinfo_t TYPE('a)" "ptr_val p" d d'] assms
  by (simp add: root_ptr_valid_def size_of_tag)

lemma root_ptr_valid_typed:
  fixes p :: "'a::mem_type ptr"
  assumes "root_ptr_valid d p" "a \<in> ptr_span p"
  shows "fst (d a)"
  using assms
  by (auto simp add: root_ptr_valid_def valid_root_footprint_def intvl_def size_of_tag Let_def)

lemma read_dedicated_heap_frame:
  fixes p :: "'a::mem_type ptr"
  assumes ty: "\<forall>a \<in> ptr_span p. hrs_htd h' a = hrs_htd h a"
  assumes mem: "\<forall>a \<in> ptr_span p. fst (hrs_htd h a) \<longrightarrow> hrs_mem h' a = hrs_mem h a"
  shows "read_dedicated_heap h' p = read_dedicated_heap h p"
proof (cases "PTR_VALID('a) (hrs_htd h) p")
  case True
  then have v': "PTR_VALID('a) (hrs_htd h') p"
    using ty root_ptr_valid_frame[of p "hrs_htd h'" "hrs_htd h"] by (simp add: ptr_valid_root)
  have "h_val (hrs_mem h') p = h_val (hrs_mem h) p"
    unfolding h_val_def
    using mem True root_ptr_valid_typed[of "hrs_htd h" p]
    by (auto intro!: arg_cong[where f=from_bytes] heap_list_h_eq2 simp: ptr_valid_root)
  then show ?thesis
    using True v' by (simp add: read_dedicated_heap_def vec.ptr_valid.ptr_valid_plift_Some_hval)
next
  case False
  then have "\<not> PTR_VALID('a) (hrs_htd h') p"
    using ty root_ptr_valid_frame[of p "hrs_htd h'" "hrs_htd h"] by (simp add: ptr_valid_root)
  then show ?thesis
    using False vec.ptr_valid.plift_Some_iff[of h p] vec.ptr_valid.plift_Some_iff[of h' p]
    by (auto simp add: read_dedicated_heap_def)
qed

section \<open>Frames on the lifted state\<close>

text \<open>\<open>lframe A s t\<close>: \<open>t\<close> differs from \<open>s\<close> only inside the address set \<open>A\<close>:
  heap typing and ghost allocator table agree outside \<open>A\<close>, every typed heap
  agrees on every pointer whose footprint avoids \<open>A\<close>.\<close>
definition lframe :: "addr set \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "lframe A s t \<equiv>
     phantom_machine_state_'' t = phantom_machine_state_'' s \<and>
     (\<forall>a. a \<notin> A \<longrightarrow> ghost'state_'' t a = ghost'state_'' s a) \<and>
     (\<forall>a. a \<notin> A \<longrightarrow> heap_typing t a = heap_typing s a) \<and>
     (\<forall>p. ptr_span p \<inter> A = {} \<longrightarrow> heap_w64 t p = heap_w64 s p) \<and>
     (\<forall>p. ptr_span p \<inter> A = {} \<longrightarrow> heap_w32 t p = heap_w32 s p) \<and>
     (\<forall>p. ptr_span p \<inter> A = {} \<longrightarrow> heap_w32'ptr t p = heap_w32'ptr s p) \<and>
     (\<forall>p. ptr_span p \<inter> A = {} \<longrightarrow> heap_MsIntVec_C t p = heap_MsIntVec_C s p)"

lemma lframe_refl[simp]: "lframe A s s"
  by (simp add: lframe_def)

lemma lframe_trans: "lframe A s t \<Longrightarrow> lframe B t u \<Longrightarrow> lframe (A \<union> B) s u"
  by (simp add: lframe_def Int_Un_distrib)

lemma lframe_mono: "lframe A s t \<Longrightarrow> A \<subseteq> B \<Longrightarrow> lframe B s t"
  unfolding lframe_def by blast

lemma lframe_valid:
  fixes p :: "'a::mem_type ptr"
  shows "lframe A s t \<Longrightarrow> ptr_span p \<inter> A = {} \<Longrightarrow> PTR_VALID('a) (heap_typing t) p \<longleftrightarrow> PTR_VALID('a) (heap_typing s) p"
  unfolding lframe_def ptr_valid_root
  by (intro root_ptr_valid_frame) blast

lemma lift_global_heap_lframe:
  assumes ty: "\<And>a. a \<notin> A \<Longrightarrow> hrs_htd (t_hrs_' g') a = hrs_htd (t_hrs_' g) a"
  assumes mem: "\<And>a. a \<notin> A \<Longrightarrow> fst (hrs_htd (t_hrs_' g) a) \<Longrightarrow> hrs_mem (t_hrs_' g') a = hrs_mem (t_hrs_' g) a"
  assumes gh: "\<And>a. a \<notin> A \<Longrightarrow> ghost'state_' g' a = ghost'state_' g a"
  assumes ph: "phantom_machine_state_' g' = phantom_machine_state_' g"
  shows "lframe A (lift_global_heap g) (lift_global_heap g')"
  unfolding lframe_def lift_global_heap_def
  using ty mem gh ph
  by (auto intro!: read_dedicated_heap_frame simp: disjoint_iff)

lemma lframe_empty: "lframe {} s t \<Longrightarrow> t = s"
  by (cases s; cases t) (auto simp: lframe_def fun_eq_iff)

section \<open>Lifted specifications of the allocator wrappers\<close>

abbreviation (input) icell :: "32 signed word ptr \<Rightarrow> nat \<Rightarrow> 32 word ptr" where
  "icell q i \<equiv> PTR_COERCE(32 signed word \<rightarrow> 32 word) (q +\<^sub>p int i)"

text \<open>What a caller (in the heap-lifted world) may assume after
  \<open>q = ms_realloc_ints(p, n)\<close>.  Derived from the trusted contract.\<close>
definition realloc_post ::
  "32 signed word ptr \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> 32 signed word ptr \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "realloc_post p n s q t \<equiv>
   (q = NULL \<and> t = s) \<or>
   (q \<noteq> NULL \<and>
     (let tbl = ghost'state_'' s; osz = old_size tbl p;
          OB = {ptr_val p ..+ osz}; NB = {ptr_val q ..+ n * 4} in
     lframe (OB \<union> NB \<union> (if p = NULL then {} else {ptr_val p}) \<union> {ptr_val q}) s t \<and>
     ghost'state_'' t = (if p = NULL then tbl else tbl(ptr_val p := None))(ptr_val q \<mapsto> n * 4) \<and>
     (\<forall>x \<in> NB. x \<in> OB \<or> \<not> fst (heap_typing s x)) \<and>
     (\<forall>b bsz. b \<noteq> ptr_val p \<longrightarrow> tbl b = Some bsz \<longrightarrow> NB \<inter> {b ..+ bsz} = {}) \<and>
     (\<forall>x \<in> OB - NB. \<not> fst (heap_typing t x)) \<and>
     (\<forall>i < n. PTR_VALID(32 word) (heap_typing t) (icell q i)) \<and> n * 4 \<le> addr_card \<and>
     (\<forall>i < n. 4 * i + 4 \<le> osz \<longrightarrow> PTR_VALID(32 word) (heap_typing s) (icell p i) \<longrightarrow>
         heap_w32 t (icell q i) = heap_w32 s (icell p i))))"

lemma read_dedicated_heap_valid:
  "PTR_VALID('a::mem_type) (hrs_htd h) p \<Longrightarrow> read_dedicated_heap h p = h_val (hrs_mem h) p"
  unfolding vec.read_dedicated_heap_def
  apply (subst vec.ptr_valid.ptr_valid_plift_Some_hval, assumption)
  apply (subst vec.addressable_fields_def)
  apply (simp add: \<T>_def)
  done

lemma h_val_bytes_eq:
  fixes x y :: "'a::mem_type ptr"
  assumes "\<And>k. k < size_of TYPE('a) \<Longrightarrow> m' (ptr_val x + of_nat k) = m (ptr_val y + of_nat k)"
  shows "h_val m' x = h_val m y"
  unfolding h_val_def using assms
  by (auto intro!: arg_cong[where f=from_bytes] nth_equalityI simp: heap_list_nth)

lemma typ_uinfo_sword[simp]: "typ_uinfo_t TYPE(32 signed word) = typ_uinfo_t TYPE(32 word)"
  by simp

lemma ptr_val_sw_add: "ptr_val ((q::32 signed word ptr) +\<^sub>p int i) = ptr_val q + 4 * of_nat i"
  by (simp add: ptr_add_def)

lemma ptr_valid_icell_iff:
  "PTR_VALID(32 word) d (icell q i) \<longleftrightarrow> root_ptr_valid d (q +\<^sub>p int i)"
  by (simp add: ptr_valid_root root_ptr_valid_def c_guard_def ptr_aligned_def c_null_guard_def)

lemma ptr_val_icell: "ptr_val (icell q i) = ptr_val q + of_nat (4 * i)"
  by (simp add: ptr_add_def)

lemma old_size_NULL[simp]: "old_size tbl NULL = 0"
  by (simp add: old_size_def)

lemma realloc_rel_post:
  assumes rel: "(v, h', tbl') \<in> realloc_rel p n (t_hrs_' g, ghost'state_' g)"
  shows "realloc_post p n (lift_global_heap g) v (lift_global_heap (g\<lparr>t_hrs_' := h', ghost'state_' := tbl'\<rparr>))"
proof -
  let ?h = "t_hrs_' g" let ?d = "hrs_htd ?h" let ?m = "hrs_mem ?h" let ?tbl = "ghost'state_' g"
  let ?g' = "g\<lparr>t_hrs_' := h', ghost'state_' := tbl'\<rparr>"
  from rel consider
      (fail) "v = NULL" "hrs_htd h' = ?d" "tbl' = ?tbl" "mem_agree ?d ?m (hrs_mem h')"
    | (ok) "v \<noteq> NULL"
        "fresh_block TYPE(32 signed word) (if p = NULL then ?tbl else ?tbl(ptr_val p := None))
             (release {ptr_val p ..+ old_size ?tbl p} ?d) (ptr_val v) (n * 4)"
        "hrs_htd h' = alloc_typing v n (release {ptr_val p ..+ old_size ?tbl p} ?d)"
        "tbl' = (if p = NULL then ?tbl else ?tbl(ptr_val p := None))(ptr_val v \<mapsto> n * 4)"
        "mem_agree (release {ptr_val p ..+ old_size ?tbl p} ?d) ?m (hrs_mem h')"
        "\<forall>j < min (old_size ?tbl p) (n * 4). hrs_mem h' (ptr_val v + of_nat j) = ?m (ptr_val p + of_nat j)"
    by (auto simp: realloc_rel_def Let_def)
  then show ?thesis
  proof cases
    case fail
    have "lframe {} (lift_global_heap g) (lift_global_heap ?g')"
      by (rule lift_global_heap_lframe) (use fail in \<open>auto simp: mem_agree_def\<close>)
    then show ?thesis using fail by (simp add: realloc_post_def lframe_empty)
  next
    case ok
    let ?osz = "old_size ?tbl p"
    let ?OB = "{ptr_val p ..+ ?osz}" let ?NB = "{ptr_val v ..+ n * 4}"
    let ?dr = "release ?OB ?d"
    let ?tblr = "if p = NULL then ?tbl else ?tbl(ptr_val p := None)"
    have sz: "n * size_of TYPE(32 signed word) = n * 4" by simp
    have fresh: "0 \<notin> {ptr_val v ..+ max (n * 4) 1}" "align_of TYPE(32 signed word) dvd unat (ptr_val v)"
      "unat (ptr_val v) + n * 4 \<le> addr_card"
      "\<forall>x \<in> ?NB. \<not> fst (?dr x)"
      "\<forall>b bsz. ?tblr b = Some bsz \<longrightarrow> ?NB \<inter> {b ..+ bsz} = {}"
      using ok(2) by (auto simp: fresh_block_def)
    have nz: "0 \<notin> ?NB"
    proof
      assume "0 \<in> ?NB"
      then obtain k where "k < n * 4" "0 = ptr_val v + of_nat k" by (auto simp: intvl_def)
      then have "0 \<in> {ptr_val v ..+ max (n * 4) 1}" by (auto simp: intvl_def intro!: exI[of _ k])
      with fresh(1) show False by simp
    qed
    have d0_out: "\<And>x. x \<notin> ?OB \<Longrightarrow> ?dr x = ?d x" by (simp add: release_def)
    have d0_in: "\<And>x. x \<in> ?OB \<Longrightarrow> ?dr x = (False, Map.empty)" by (simp add: release_def)
    have htd_out: "\<And>x. x \<notin> ?NB \<Longrightarrow> hrs_htd h' x = ?dr x"
      using ok(3) alloc_typing_other[where q=v and n=n] by simp
    have frame: "lframe (?OB \<union> ?NB \<union> (if p = NULL then {} else {ptr_val p}) \<union> {ptr_val v}) (lift_global_heap g) (lift_global_heap ?g')"
    proof (rule lift_global_heap_lframe)
      fix a assume "a \<notin> ?OB \<union> ?NB \<union> (if p = NULL then {} else {ptr_val p}) \<union> {ptr_val v}"
      then have a: "a \<notin> ?OB" "a \<notin> ?NB" "p \<noteq> NULL \<Longrightarrow> a \<noteq> ptr_val p" "a \<noteq> ptr_val v"
        by (auto split: if_splits)
      then show "hrs_htd (t_hrs_' ?g') a = hrs_htd (t_hrs_' g) a"
        using htd_out d0_out by simp
      show "fst (hrs_htd (t_hrs_' g) a) \<Longrightarrow> hrs_mem (t_hrs_' ?g') a = hrs_mem (t_hrs_' g) a"
        using ok(5) a d0_out by (simp add: mem_agree_def)
      show "ghost'state_' ?g' a = ghost'state_' g a"
        using ok(4) a by (simp add: fun_upd_apply)
    qed simp
    have valid_new: "\<forall>i < n. PTR_VALID(32 word) (hrs_htd h') (icell v i)"
    proof (intro allI impI)
      fix i assume "i < n"
      have "root_ptr_valid (alloc_typing v n ?dr) (v +\<^sub>p int i)"
        by (rule alloc_typing_root_ptr_valid)
           (use nz fresh(2) \<open>i < n\<close> in \<open>simp_all add: ptr_aligned_def\<close>)
      then show "PTR_VALID(32 word) (hrs_htd h') (icell v i)"
        by (simp add: ptr_valid_icell_iff ok(3))
    qed
    have content: "\<forall>i < n. 4 * i + 4 \<le> ?osz \<longrightarrow> PTR_VALID(32 word) ?d (icell p i) \<longrightarrow>
         read_dedicated_heap h' (icell v i) = (read_dedicated_heap ?h (icell p i) :: 32 word)"
    proof (intro allI impI)
      fix i assume i: "i < n" "4 * i + 4 \<le> ?osz" and vp: "PTR_VALID(32 word) ?d (icell p i)"
      have "h_val (hrs_mem h') (icell v i) = (h_val ?m (icell p i) :: 32 word)"
      proof (rule h_val_bytes_eq)
        fix k assume "k < size_of TYPE(32 word)"
        then have k: "k < 4" by simp
        then have "4 * i + k < min ?osz (n * 4)" using i by simp
        then have "hrs_mem h' (ptr_val v + of_nat (4 * i + k)) = ?m (ptr_val p + of_nat (4 * i + k))"
          using ok(6) by blast
        then show "hrs_mem h' (ptr_val (icell v i) + of_nat k) = ?m (ptr_val (icell p i) + of_nat k)"
          by (simp add: ptr_val_sw_add add.assoc)
      qed
      then show "read_dedicated_heap h' (icell v i) = (read_dedicated_heap ?h (icell p i) :: 32 word)"
        using valid_new i vp by (simp add: read_dedicated_heap_valid)
    qed
    have nb_typed: "\<forall>x \<in> ?NB. x \<in> ?OB \<or> \<not> fst (?d x)"
      using fresh(4) d0_out by force
    have tbl_disj: "\<forall>b bsz. b \<noteq> ptr_val p \<longrightarrow> ?tbl b = Some bsz \<longrightarrow> ?NB \<inter> {b ..+ bsz} = {}"
    proof (intro allI impI)
      fix b bsz assume "b \<noteq> ptr_val p" "?tbl b = Some bsz"
      then have "?tblr b = Some bsz" by (auto simp: fun_upd_apply)
      then show "?NB \<inter> {b ..+ bsz} = {}" by (rule fresh(5)[rule_format])
    qed
    have ob_free: "\<forall>x \<in> ?OB - ?NB. \<not> fst (hrs_htd h' x)"
      using htd_out d0_in by simp
    show ?thesis
      unfolding realloc_post_def Let_def
      using ok(1,4) frame valid_new content nb_typed tbl_disj ob_free fresh(3)
      by (simp add: lift_global_heap_def)
  qed
qed

lemma realloc_ints_lifted:
  assumes pre: "realloc_pre (ghost'state_'' s) p"
  assumes post: "\<And>q t. realloc_post p (unat n) s q t \<Longrightarrow> Q (Result q) t"
  shows "exec_concrete lift_global_heap (ms_realloc_ints' p n) \<bullet> s \<lbrace>Q\<rbrace>"
  unfolding ms_realloc_ints'_def
  apply (rule runs_to_exec_concrete)
  apply runs_to_vcg
  subgoal using pre by (simp add: lift_global_heap_def)
  subgoal for g v a b tbl' using post realloc_rel_post by blast
  done

text \<open>What a caller may assume after \<open>ms_free_ints(p)\<close>.\<close>
definition free_post :: "32 signed word ptr \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "free_post p s t \<equiv>
     let tbl = ghost'state_'' s; OB = {ptr_val p ..+ old_size tbl p} in
     lframe (OB \<union> (if p = NULL then {} else {ptr_val p})) s t \<and>
     ghost'state_'' t = (if p = NULL then tbl else tbl(ptr_val p := None)) \<and>
     (\<forall>x \<in> OB. \<not> fst (heap_typing t x))"

lemma free_rel_post:
  assumes rel: "(v, h', tbl') \<in> free_rel p (t_hrs_' g, ghost'state_' g)"
  shows "free_post p (lift_global_heap g) (lift_global_heap (g\<lparr>t_hrs_' := h', ghost'state_' := tbl'\<rparr>))"
proof -
  let ?h = "t_hrs_' g" let ?d = "hrs_htd ?h" let ?tbl = "ghost'state_' g"
  let ?OB = "{ptr_val p ..+ old_size ?tbl p}"
  let ?g' = "g\<lparr>t_hrs_' := h', ghost'state_' := tbl'\<rparr>"
  from rel have r: "hrs_htd h' = release ?OB ?d" "tbl' = (if p = NULL then ?tbl else ?tbl(ptr_val p := None))"
    "mem_agree (release ?OB ?d) (hrs_mem ?h) (hrs_mem h')"
    by (auto simp: free_rel_def Let_def)
  have frame: "lframe (?OB \<union> (if p = NULL then {} else {ptr_val p})) (lift_global_heap g) (lift_global_heap ?g')"
  proof (rule lift_global_heap_lframe)
    fix a assume "a \<notin> ?OB \<union> (if p = NULL then {} else {ptr_val p})"
    then have a: "a \<notin> ?OB" "p \<noteq> NULL \<Longrightarrow> a \<noteq> ptr_val p" by (auto split: if_splits)
    then show "hrs_htd (t_hrs_' ?g') a = hrs_htd (t_hrs_' g) a"
      using r(1) by (simp add: release_def)
    show "fst (hrs_htd (t_hrs_' g) a) \<Longrightarrow> hrs_mem (t_hrs_' ?g') a = hrs_mem (t_hrs_' g) a"
      using r(3) a by (simp add: mem_agree_def release_def)
    show "ghost'state_' ?g' a = ghost'state_' g a"
      using r(2) a by (simp add: fun_upd_apply)
  qed simp
  show ?thesis
    unfolding free_post_def Let_def
    using frame r by (simp add: lift_global_heap_def release_def)
qed

lemma free_ints_lifted:
  assumes pre: "free_pre (ghost'state_'' s) p"
  assumes post: "\<And>t. free_post p s t \<Longrightarrow> Q (Result ()) t"
  shows "exec_concrete lift_global_heap (ms_free_ints' p) \<bullet> s \<lbrace>Q\<rbrace>"
  unfolding ms_free_ints'_def
  apply (rule runs_to_exec_concrete)
  apply runs_to_vcg
  subgoal using pre by (simp add: lift_global_heap_def)
  subgoal using post free_rel_post by blast
  done

text \<open>Opaque names for the lifted allocator calls, so that \<open>runs_to_vcg\<close>
  uses the lifted specifications above instead of unfolding the contract.\<close>
definition realloc_ints_L :: "32 signed word ptr \<Rightarrow> 64 word \<Rightarrow> (unit, 32 signed word ptr, lifted_globals) spec_monad" where
  "realloc_ints_L p n \<equiv> exec_concrete lift_global_heap (ms_realloc_ints' p n)"
definition free_ints_L :: "32 signed word ptr \<Rightarrow> (unit, unit, lifted_globals) spec_monad" where
  "free_ints_L p \<equiv> exec_concrete lift_global_heap (ms_free_ints' p)"

lemmas fold_alloc_L = realloc_ints_L_def[symmetric] free_ints_L_def[symmetric]

lemma realloc_ints_L_vcg[runs_to_vcg]:
  "realloc_pre (ghost'state_'' s) p \<Longrightarrow> Q (Result NULL) s \<Longrightarrow>
   (\<And>q t. q \<noteq> NULL \<Longrightarrow> realloc_post p (unat n) s q t \<Longrightarrow> Q (Result q) t) \<Longrightarrow>
   realloc_ints_L p n \<bullet> s \<lbrace>Q\<rbrace>"
  unfolding realloc_ints_L_def
  by (rule realloc_ints_lifted) (auto simp: realloc_post_def)

lemma free_ints_L_vcg[runs_to_vcg]:
  "free_pre (ghost'state_'' s) p \<Longrightarrow> (\<And>t. free_post p s t \<Longrightarrow> Q (Result ()) t) \<Longrightarrow>
   free_ints_L p \<bullet> s \<lbrace>Q\<rbrace>"
  unfolding free_ints_L_def by (rule free_ints_lifted)

section \<open>Representation predicate for \<open>MsIntVec\<close>\<close>

abbreviation vdata :: "lifted_globals \<Rightarrow> MsIntVec_C ptr \<Rightarrow> 32 signed word ptr" where
  "vdata s v \<equiv> data_C (heap_MsIntVec_C s v)"
abbreviation vcap :: "lifted_globals \<Rightarrow> MsIntVec_C ptr \<Rightarrow> nat" where
  "vcap s v \<equiv> unat (capacity_C (heap_MsIntVec_C s v))"
abbreviation vsize :: "lifted_globals \<Rightarrow> MsIntVec_C ptr \<Rightarrow> nat" where
  "vsize s v \<equiv> unat (size_C (heap_MsIntVec_C s v))"

text \<open>The storage block owned by the vector and its whole footprint.\<close>
definition vec_blk :: "lifted_globals \<Rightarrow> MsIntVec_C ptr \<Rightarrow> addr set" where
  "vec_blk s v \<equiv> {ptr_val (vdata s v) ..+ vcap s v * 4}"

definition vec_fp :: "lifted_globals \<Rightarrow> MsIntVec_C ptr \<Rightarrow> addr set" where
  "vec_fp s v \<equiv> ptr_span v \<union> vec_blk s v"

text \<open>\<open>vec_rep s v xs\<close>: the struct at \<open>v\<close> is a valid \<open>MsIntVec\<close>; its \<open>data\<close>
  is NULL with capacity 0, or the base of a live allocator block of exactly
  \<open>capacity\<close> ints (ghost table), all of which are valid int objects; the
  first \<open>size = length xs\<close> cells hold \<open>xs\<close>; the struct does not overlap
  its block.\<close>
definition vec_rep :: "lifted_globals \<Rightarrow> MsIntVec_C ptr \<Rightarrow> 32 signed word list \<Rightarrow> bool" where
  "vec_rep s v xs \<equiv>
     IS_VALID(MsIntVec_C) s v \<and>
     length xs = vsize s v \<and> length xs \<le> vcap s v \<and> vcap s v * 4 \<le> addr_card \<and>
     (if vdata s v = NULL then vcap s v = 0
      else 0 < vcap s v \<and> ghost'state_'' s (ptr_val (vdata s v)) = Some (vcap s v * 4) \<and>
           (\<forall>i < vcap s v. IS_VALID(32 word) s (icell (vdata s v) i))) \<and>
     (\<forall>i < length xs. heap_w32 s (icell (vdata s v) i) = UCAST(32 signed \<rightarrow> 32) (xs ! i)) \<and>
     ptr_span v \<inter> vec_blk s v = {}"

text \<open>Every byte of \<open>B\<close> lies in \<open>F\<close> or was untyped (unowned) in \<open>s\<close>:
  used to state that newly acquired memory cannot overlap any object that
  some other part of the program could reach.\<close>
definition fresh_in :: "lifted_globals \<Rightarrow> addr set \<Rightarrow> addr set \<Rightarrow> bool" where
  "fresh_in s F B \<equiv> \<forall>x \<in> B. x \<in> F \<or> \<not> fst (heap_typing s x)"

subsection \<open>Basic lemmas\<close>

lemma ptr_span_self: "ptr_val (p::'a::mem_type ptr) \<in> ptr_span p"
  by (simp add: intvl_self)

lemma ptr_span_disj_neq: "ptr_span (p::'a::mem_type ptr) \<inter> ptr_span q = {} \<Longrightarrow> p \<noteq> q"
  by (metis Int_absorb empty_iff ptr_span_self)

lemma icell_span_sub:
  assumes "i < cap"
  shows "ptr_span (icell d i) \<subseteq> {ptr_val d ..+ cap * 4}"
proof
  fix x assume "x \<in> ptr_span (icell d i)"
  then obtain k where k: "k < 4" "x = ptr_val d + 4 * of_nat i + of_nat k"
    by (auto simp: intvl_def ptr_val_sw_add)
  then have "x = ptr_val d + of_nat (4 * i + k)" "4 * i + k < cap * 4" using assms by auto
  then show "x \<in> {ptr_val d ..+ cap * 4}" by (auto simp: intvl_def intro!: exI[of _ "4 * i + k"])
qed

lemma blk_in_icell:
  assumes "x \<in> {ptr_val d ..+ cap * 4}"
  shows "\<exists>i < cap. x \<in> ptr_span (icell d i)"
proof -
  from assms obtain k where k: "k < cap * 4" "x = ptr_val d + of_nat k" by (auto simp: intvl_def)
  have "k = 4 * (k div 4) + k mod 4" by simp
  then have "x = ptr_val d + 4 * of_nat (k div 4) + of_nat (k mod 4)"
    using k(2) by (metis (no_types, lifting) add.assoc of_nat_add of_nat_mult of_nat_numeral)
  moreover have "k mod 4 < 4" "k div 4 < cap" using k(1) by auto
  ultimately show ?thesis
    unfolding intvl_def
    by (intro exI[of _ "k div 4"] conjI) (auto simp: ptr_val_sw_add intro!: exI[of _ "k mod 4"])
qed

lemma vec_rep_typed:
  assumes "vec_rep s v xs" "x \<in> vec_fp s v"
  shows "fst (heap_typing s x)"
proof (cases "x \<in> ptr_span v")
  case True then show ?thesis
    using assms(1) root_ptr_valid_typed[of "heap_typing s" v x] by (simp add: vec_rep_def ptr_valid_root)
next
  case False
  then have x: "x \<in> {ptr_val (vdata s v) ..+ vcap s v * 4}"
    using assms(2) by (simp add: vec_fp_def vec_blk_def)
  then obtain i where i: "i < vcap s v" "x \<in> ptr_span (icell (vdata s v) i)"
    using blk_in_icell by blast
  then have "vdata s v \<noteq> NULL" using assms(1) by (auto simp: vec_rep_def)
  then have "root_ptr_valid (heap_typing s) (icell (vdata s v) i)"
    using assms(1) i by (auto simp: vec_rep_def ptr_valid_root)
  then show ?thesis using i root_ptr_valid_typed by blast
qed

lemma vec_rep_frame:
  assumes rep: "vec_rep s w ys" and fr: "lframe A s t" and dis: "A \<inter> vec_fp s w = {}"
  shows "vec_rep t w ys \<and> vec_fp t w = vec_fp s w \<and> heap_MsIntVec_C t w = heap_MsIntVec_C s w"
proof -
  have sv: "ptr_span w \<inter> A = {}" using dis by (auto simp: vec_fp_def)
  have st: "heap_MsIntVec_C t w = heap_MsIntVec_C s w" using fr sv by (simp add: lframe_def)
  have blk: "vec_blk t w = vec_blk s w" by (simp add: vec_blk_def st)
  have cells: "\<And>i. i < vcap s w \<Longrightarrow> ptr_span (icell (vdata s w) i) \<inter> A = {}"
    using dis icell_span_sub by (fastforce simp: vec_fp_def vec_blk_def)
  have gh: "vdata s w \<noteq> NULL \<Longrightarrow> 0 < vcap s w \<Longrightarrow> ghost'state_'' t (ptr_val (vdata s w)) = ghost'state_'' s (ptr_val (vdata s w))"
  proof -
    assume "vdata s w \<noteq> NULL" "0 < vcap s w"
    then have "ptr_val (vdata s w) \<in> vec_blk s w"
      by (auto simp: vec_blk_def intvl_def intro!: exI[of _ 0])
    then show ?thesis using fr dis by (auto simp: lframe_def vec_fp_def)
  qed
  have "vec_rep t w ys"
    unfolding vec_rep_def
    using rep st blk gh cells fr sv
    by (auto simp: vec_rep_def lframe_def lframe_valid[OF fr] Let_def split: if_splits)
  then show ?thesis using st blk by (simp add: vec_fp_def)
qed

lemma lframe_MsIntVec_upd: "lframe (ptr_span v) s (heap_MsIntVec_C_update (\<lambda>h. h(v := x)) s)"
  unfolding lframe_def using ptr_span_disj_neq[of _ v] by (auto simp: fun_upd_apply)

lemma lframe_w32_upd: "lframe (ptr_span c) s (heap_w32_update (\<lambda>h. h(c := x)) s)"
  unfolding lframe_def using ptr_span_disj_neq[of _ c] by (auto simp: fun_upd_apply)

subsection \<open>Accessors\<close>

lemma uint_unat_conv: "uint (w::'a::len word) = int (unat w)"
  by simp

lemma vec_rep_valid: "vec_rep s v xs \<Longrightarrow> IS_VALID(MsIntVec_C) s v"
  by (simp add: vec_rep_def)

lemma vec_rep_len: "vec_rep s v xs \<Longrightarrow> length xs = vsize s v"
  by (simp add: vec_rep_def)

lemma vec_rep_cap: "vec_rep s v xs \<Longrightarrow> length xs \<le> vcap s v"
  by (simp add: vec_rep_def)

lemma vec_rep_cell_valid: "vec_rep s v xs \<Longrightarrow> i < vcap s v \<Longrightarrow> IS_VALID(32 word) s (icell (vdata s v) i)"
  by (auto simp: vec_rep_def split: if_splits)

lemma vec_rep_cell_val: "vec_rep s v xs \<Longrightarrow> i < length xs \<Longrightarrow> heap_w32 s (icell (vdata s v) i) = UCAST(32 signed \<rightarrow> 32) (xs ! i)"
  by (simp add: vec_rep_def)

lemma vec_rep_cell_valid_w:
  "vec_rep s v xs \<Longrightarrow> unat w < vcap s v \<Longrightarrow>
   IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s v +\<^sub>p uint w))"
  using vec_rep_cell_valid[of s v xs "unat w"] by simp

lemma vec_rep_cell_val_w:
  "vec_rep s v xs \<Longrightarrow> unat w < length xs \<Longrightarrow>
   heap_w32 s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s v +\<^sub>p uint w)) = UCAST(32 signed \<rightarrow> 32) (xs ! unat w)"
  using vec_rep_cell_val[of s v xs "unat w"] by simp

lemma vec_rep_nonempty: "vec_rep s v xs \<Longrightarrow> (xs \<noteq> []) = (size_C (heap_MsIntVec_C s v) \<noteq> 0)"
  by (metis vec_rep_len length_0_conv unat_eq_zero)

lemma icell_inj:
  assumes "j < c" "k < c" "c * 4 \<le> addr_card" "icell d j = icell d k"
  shows "j = k"
proof -
  have "ptr_val (icell d j) = ptr_val (icell d k)" using assms(4) by simp
  then have "(of_nat (4 * j) :: addr) = of_nat (4 * k)" by (simp add: ptr_val_sw_add)
  moreover have "4 * j < 2 ^ LENGTH(addr_bitsize)" "4 * k < 2 ^ LENGTH(addr_bitsize)"
    using assms(1-3) by (auto simp: addr_card)
  ultimately have "4 * j = 4 * k" by (metis of_nat_inverse)
  then show ?thesis by simp
qed

lemma vec_rep_cell_span:
  "vec_rep s v xs \<Longrightarrow> i < vcap s v \<Longrightarrow> ptr_span (icell (vdata s v) i) \<subseteq> vec_fp s v"
  using icell_span_sub by (fastforce simp: vec_fp_def vec_blk_def)

text \<open>Writing one cell of the vector's own block.\<close>
lemma vec_rep_set_cell:
  assumes rep: "vec_rep s v xs" and k: "k < length xs"
  shows "vec_rep (heap_w32_update (\<lambda>h. h(icell (vdata s v) k := UCAST(32 signed \<rightarrow> 32) x)) s) v (xs[k := x])"
  using rep k
  unfolding vec_rep_def vec_blk_def
  apply (clarsimp simp: fun_upd_apply nth_list_update split: if_splits)
  subgoal for i
    using icell_inj[of i "vcap s v" k "vdata s v"] by simp
  done

text \<open>Updating the size field (and keeping data/capacity) truncates the list.\<close>
lemma vec_rep_struct_upd:
  assumes rep: "vec_rep s v xs"
  assumes f: "f (heap_MsIntVec_C s) = (heap_MsIntVec_C s)(v := r)"
  assumes r: "data_C r = vdata s v" "capacity_C r = capacity_C (heap_MsIntVec_C s v)"
             "unat (size_C r) = k" "k \<le> length xs"
  shows "vec_rep (heap_MsIntVec_C_update f s) v (take k xs)"
  using rep r unfolding vec_rep_def vec_blk_def by (simp add: f)

lemma vec_blk_struct_upd:
  "f (heap_MsIntVec_C s) = (heap_MsIntVec_C s)(v := r) \<Longrightarrow> data_C r = vdata s v \<Longrightarrow>
   capacity_C r = capacity_C (heap_MsIntVec_C s v) \<Longrightarrow> vec_blk (heap_MsIntVec_C_update f s) v = vec_blk s v"
  by (simp add: vec_blk_def)

section \<open>Function specifications\<close>

text \<open>Each specification is a total-correctness \<open>runs_to\<close> statement: the
  abstracted function never fails (every C-level guard -- pointer validity,
  alignment, arithmetic, and the allocator preconditions -- holds), and every
  outcome satisfies the postcondition.  \<open>lframe A s t\<close> is the frame.\<close>

lemma lframe_MsIntVec_upd_gen:
  "(\<And>p. p \<noteq> v \<Longrightarrow> f (heap_MsIntVec_C s) p = heap_MsIntVec_C s p) \<Longrightarrow>
   lframe (ptr_span v) s (heap_MsIntVec_C_update f s)"
  unfolding lframe_def using ptr_span_disj_neq[of _ v] by auto

lemma lframe_w32_upd_gen:
  "(\<And>p. p \<noteq> c \<Longrightarrow> f (heap_w32 s) p = heap_w32 s p) \<Longrightarrow>
   lframe (ptr_span c) s (heap_w32_update f s)"
  unfolding lframe_def using ptr_span_disj_neq[of _ c] by auto

lemma ms_vec_init'_spec:
  "IS_VALID(MsIntVec_C) s v \<Longrightarrow>
   ms_vec_init' v \<bullet> s \<lbrace>\<lambda>r t. vec_rep t v [] \<and> vec_blk t v = {} \<and> lframe (ptr_span v) s t\<rbrace>"
  unfolding ms_vec_init'_def
  apply runs_to_vcg
    apply (simp add: vec_rep_def vec_blk_def)
   apply (simp add: vec_blk_def)
  apply (rule lframe_MsIntVec_upd_gen[simplified])
  apply (simp add: fun_upd_apply)
  done

lemma ms_vec_get'_spec:
  assumes rep: "vec_rep s v xs"
  assumes out: "unat i < length xs \<Longrightarrow> IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) out) \<and>
             ptr_span out \<inter> vec_fp s v = {}"
  shows "ms_vec_get' v i out \<bullet> s
   \<lbrace>\<lambda>r t. if unat i < length xs
          then r = Result 1 \<and> heap_w32 t (PTR_COERCE(32 signed word \<rightarrow> 32 word) out) = UCAST(32 signed \<rightarrow> 32) (xs ! unat i) \<and>
               vec_rep t v xs \<and> lframe (ptr_span out) s t
          else r = Result 0 \<and> t = s\<rbrace>"
proof -
  have len: "length xs = vsize s v" by (rule vec_rep_len[OF rep])
  show ?thesis
  unfolding ms_vec_get'_def
  apply runs_to_vcg
  subgoal by (rule vec_rep_valid[OF rep])
  subgoal using len by (simp add: word_le_nat_alt)
  subgoal using out len by (simp add: word_le_nat_alt)
  subgoal using vec_rep_cell_valid[OF rep, of "unat i"] vec_rep_cap[OF rep] len
    by (simp add: word_le_nat_alt)
  subgoal using vec_rep_cell_val[OF rep, of "unat i"] by simp
  subgoal
    apply (rule vec_rep_frame[OF rep, THEN conjunct1])
     apply (rule lframe_w32_upd_gen[where c="PTR_COERCE(32 signed word \<rightarrow> 32 word) out", simplified])
     apply (simp add: fun_upd_apply)
    using out by (auto simp: Int_commute)
  subgoal
    by (rule lframe_w32_upd_gen[where c="PTR_COERCE(32 signed word \<rightarrow> 32 word) out", simplified])
       (simp add: fun_upd_apply)
  subgoal using len by (simp add: word_le_nat_alt)
  done
qed

lemma ms_vec_set'_spec:
  assumes rep: "vec_rep s v xs"
  shows "ms_vec_set' v i x \<bullet> s
   \<lbrace>\<lambda>r t. if unat i < length xs
          then r = Result 1 \<and> vec_rep t v (xs[unat i := word_of_int x]) \<and> lframe (vec_blk s v) s t
          else r = Result 0 \<and> t = s\<rbrace>"
proof -
  have len: "length xs = vsize s v" by (rule vec_rep_len[OF rep])
  show ?thesis
  unfolding ms_vec_set'_def
  apply runs_to_vcg
  subgoal by (rule vec_rep_valid[OF rep])
  subgoal using len by (simp add: word_le_nat_alt)
  subgoal using vec_rep_cell_valid[OF rep, of "unat i"] vec_rep_cap[OF rep] len
    by (simp add: word_le_nat_alt)
  subgoal using vec_rep_set_cell[OF rep, of "unat i" "word_of_int x"] by simp
  subgoal
    apply (rule lframe_mono[OF lframe_w32_upd_gen[where c="icell (vdata s v) (unat i)"]])
     apply (simp add: fun_upd_apply)
    using icell_span_sub[of "unat i" "vcap s v" "vdata s v"] vec_rep_cap[OF rep]
    by (simp add: vec_blk_def)
  subgoal using len by (simp add: word_le_nat_alt)
  done
qed

lemma ms_vec_pop'_spec:
  assumes rep: "vec_rep s v xs"
  assumes out: "xs \<noteq> [] \<Longrightarrow> IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) out) \<and>
             ptr_span out \<inter> vec_fp s v = {}"
  shows "ms_vec_pop' v out \<bullet> s
   \<lbrace>\<lambda>r t. if xs \<noteq> []
          then r = Result 1 \<and> heap_w32 t (PTR_COERCE(32 signed word \<rightarrow> 32 word) out) = UCAST(32 signed \<rightarrow> 32) (last xs) \<and>
               vec_rep t v (butlast xs) \<and> lframe (ptr_span out \<union> ptr_span v) s t
          else r = Result 0 \<and> t = s\<rbrace>"
proof -
  have len: "length xs = vsize s v" by (rule vec_rep_len[OF rep])
  have cap: "length xs \<le> vcap s v" by (rule vec_rep_cap[OF rep])
  show ?thesis
  unfolding ms_vec_pop'_def
  apply runs_to_vcg
  subgoal by (rule vec_rep_valid[OF rep])
  subgoal using len by (simp add: unat_eq_zero[symmetric])
  subgoal using out vec_rep_nonempty[OF rep] by auto
  subgoal premises p
    using vec_rep_cell_valid_w[OF rep, of "size_C (heap_MsIntVec_C s v) - 1"] cap len p
          unat_gt_0[of "size_C (heap_MsIntVec_C s v)"]
    by (simp add: unat_minus_one)
  subgoal premises p
    using vec_rep_cell_val_w[OF rep, of "size_C (heap_MsIntVec_C s v) - 1"] len p
          unat_gt_0[of "size_C (heap_MsIntVec_C s v)"]
    by (simp add: unat_minus_one last_conv_nth)
  subgoal
  proof -
    let ?c = "PTR_COERCE(32 signed word \<rightarrow> 32 word) out"
    let ?s1 = "heap_w32_update (\<lambda>a. a(?c := a (PTR_COERCE(32 signed word \<rightarrow> 32 word)
                      (vdata s v +\<^sub>p uint (size_C (heap_MsIntVec_C s v) - 1))))) s"
    assume nz: "size_C (heap_MsIntVec_C s v) \<noteq> 0" "xs \<noteq> []"
    have rep1: "vec_rep ?s1 v xs"
      apply (rule vec_rep_frame[OF rep, THEN conjunct1])
       apply (rule lframe_w32_upd_gen[where c="?c", simplified])
       apply (simp add: fun_upd_apply)
      using out nz by (auto simp: Int_commute)
    show ?thesis
      using vec_rep_struct_upd[OF rep1, where k="length xs - 1"
              and f="\<lambda>a. a(v := size_C_update (\<lambda>a. a - 1) (a v))"
              and r="size_C_update (\<lambda>a. a - 1) (heap_MsIntVec_C s v)"] nz len
      by (simp add: butlast_conv_take unat_minus_one)
  qed
  subgoal
    apply (rule lframe_trans[OF lframe_w32_upd_gen[where c="PTR_COERCE(32 signed word \<rightarrow> 32 word) out", simplified]
                                lframe_MsIntVec_upd_gen[simplified], simplified])
     apply (simp add: fun_upd_apply)+
    done
  subgoal using vec_rep_nonempty[OF rep] by simp
  done
qed

lemma ms_vec_shrink'_spec:
  assumes rep: "vec_rep s v xs"
  shows "ms_vec_shrink' v n \<bullet> s
   \<lbrace>\<lambda>r t. if unat n \<le> length xs
          then r = Result 1 \<and> vec_rep t v (take (length xs - unat n) xs) \<and>
               vec_blk t v = vec_blk s v \<and> lframe (ptr_span v) s t
          else r = Result 0 \<and> t = s\<rbrace>"
proof -
  have len: "length xs = vsize s v" by (rule vec_rep_len[OF rep])
  show ?thesis
  unfolding ms_vec_shrink'_def
  apply runs_to_vcg
  subgoal by (rule vec_rep_valid[OF rep])
  subgoal using len by (simp add: word_less_nat_alt)
  subgoal using vec_rep_struct_upd[OF rep, where k="length xs - unat n"
              and f="\<lambda>a. a(v := size_C_update (\<lambda>a. a - n) (a v))"
              and r="size_C_update (\<lambda>a. a - n) (heap_MsIntVec_C s v)"] len
    by (simp add: word_less_nat_alt unat_sub word_le_nat_alt)
  subgoal by (simp add: vec_blk_def)
  subgoal by (rule lframe_MsIntVec_upd_gen[simplified]) (simp add: fun_upd_apply)
  subgoal using len by (simp add: word_less_nat_alt)
  done
qed

lemma vec_rep_data_in_blk:
  "vec_rep s v xs \<Longrightarrow> vdata s v \<noteq> NULL \<Longrightarrow> ptr_val (vdata s v) \<in> vec_blk s v"
  by (auto simp: vec_rep_def vec_blk_def intvl_def intro!: exI[of _ 0])

lemma vec_rep_free_pre: "vec_rep s v xs \<Longrightarrow> free_pre (ghost'state_'' s) (vdata s v)"
  by (auto simp: vec_rep_def free_pre_def split: if_splits)

lemma vec_rep_realloc_pre: "vec_rep s v xs \<Longrightarrow> realloc_pre (ghost'state_'' s) (vdata s v)"
  by (auto simp: vec_rep_def realloc_pre_def split: if_splits)

lemma vec_rep_old_size: "vec_rep s v xs \<Longrightarrow> old_size (ghost'state_'' s) (vdata s v) = vcap s v * 4"
  by (auto simp: vec_rep_def old_size_def split: if_splits)

lemma vec_rep_free_post:
  assumes rep: "vec_rep s v xs" and fp: "free_post (vdata s v) s t"
  shows "lframe (vec_blk s v) s t \<and> heap_MsIntVec_C t v = heap_MsIntVec_C s v \<and>
         IS_VALID(MsIntVec_C) t v \<and> (\<forall>x\<in>vec_blk s v. \<not> fst (heap_typing t x)) \<and>
         ghost'state_'' t = (if vdata s v = NULL then ghost'state_'' s else (ghost'state_'' s)(ptr_val (vdata s v) := None))"
proof -
  have ob: "{ptr_val (vdata s v) ..+ old_size (ghost'state_'' s) (vdata s v)} = vec_blk s v"
    using vec_rep_old_size[OF rep] by (simp add: vec_blk_def)
  have fr: "lframe (vec_blk s v) s t"
    using fp vec_rep_data_in_blk[OF rep]
    unfolding free_post_def Let_def ob
    by (auto elim!: lframe_mono split: if_splits)
  have sv: "ptr_span v \<inter> vec_blk s v = {}" using rep by (simp add: vec_rep_def)
  have "heap_MsIntVec_C t v = heap_MsIntVec_C s v"
    using fr sv by (simp add: lframe_def Int_commute)
  moreover have "IS_VALID(MsIntVec_C) t v"
    using lframe_valid[OF fr, of v] sv vec_rep_valid[OF rep] by (simp add: Int_commute)
  ultimately show ?thesis
    using fr fp unfolding free_post_def Let_def ob by simp
qed

lemma ms_vec_clear'_spec:
  assumes rep: "vec_rep s v xs"
  shows "ms_vec_clear' v d \<bullet> s \<lbrace>\<lambda>r t.
     if d = 0 then vec_rep t v [] \<and> vec_blk t v = vec_blk s v \<and> lframe (ptr_span v) s t
     else vec_rep t v [] \<and> vec_blk t v = {} \<and> lframe (vec_fp s v) s t \<and>
          (\<forall>x \<in> vec_blk s v. \<not> fst (heap_typing t x)) \<and>
          (vdata s v \<noteq> NULL \<longrightarrow> ghost'state_'' t (ptr_val (vdata s v)) = None)\<rbrace>"
proof -
  let ?s1 = "heap_MsIntVec_C_update (\<lambda>h. h(v := size_C_update (\<lambda>_. 0) (h v))) s"
  have rep1: "vec_rep ?s1 v []"
    using vec_rep_struct_upd[OF rep, where k=0 and f="\<lambda>h. h(v := size_C_update (\<lambda>_. 0) (h v))"
            and r="size_C_update (\<lambda>_. 0) (heap_MsIntVec_C s v)"] by simp
  have blk1: "vec_blk ?s1 v = vec_blk s v" by (simp add: vec_blk_def)
  have fr1: "lframe (ptr_span v) s ?s1"
    by (rule lframe_MsIntVec_upd_gen) (simp add: fun_upd_apply)
  show ?thesis
  unfolding ms_vec_clear'_def fold_alloc_L
  apply runs_to_vcg
  subgoal by (rule vec_rep_valid[OF rep])
  subgoal using vec_rep_free_pre[OF rep] .
  subgoal for t using vec_rep_free_post[OF rep1, of t] by simp
  subgoal by simp
  subgoal by simp
  subgoal by simp
  subgoal for t using vec_rep_free_post[OF rep1, of t]
    by (simp add: vec_rep_def vec_blk_def fun_upd_apply)
  subgoal by (simp add: vec_blk_def)
  subgoal for t
  proof -
    assume fp: "free_post (vdata s v) ?s1 t"
    have fr2: "lframe (vec_blk s v) ?s1 t" using vec_rep_free_post[OF rep1, of t] fp blk1 by simp
    have fr3: "lframe (ptr_span v) t (heap_MsIntVec_C_update
           ((\<lambda>h. h(v := capacity_C_update (\<lambda>_. 0) (h v))) \<circ> (\<lambda>h. h(v := data_C_update (\<lambda>_. NULL) (h v)))) t)"
      by (rule lframe_MsIntVec_upd_gen) (simp add: fun_upd_apply)
    show ?thesis
      by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr1 fr2] fr3]]) (auto simp: vec_fp_def)
  qed
  subgoal for t x using vec_rep_free_post[OF rep1, of t] blk1 by simp
  subgoal for t using vec_rep_free_post[OF rep1, of t] by simp
  subgoal using rep1 .
  subgoal using blk1 .
  subgoal using fr1 by simp
  done
qed

lemma and_not_one_unat: "unat ((y::64 word) AND 0xFFFFFFFFFFFFFFFE) = unat y - unat y mod 2"
proof -
  have e: "(0xFFFFFFFFFFFFFFFE :: 64 word) = NOT (mask 1)" by (simp add: mask_def)
  have a: "y AND 0xFFFFFFFFFFFFFFFE = (y >> 1) << 1" unfolding e by (rule and_not_mask)
  have b: "unat (y >> 1) = unat y div 2" by (simp add: shiftr_div_2n')
  have c: "unat y div 2 * 2 < 2 ^ 64" using unat_lt2p[of y] by simp
  have "unat ((y >> 1) << 1) = unat y div 2 * 2"
    using b c by (simp add: shiftl_t2n unat_mult_lem[THEN iffD1] mult.commute)
  then show ?thesis using a by (simp add: minus_mod_eq_div_mult)
qed

lemma even_round_up_ge:
  fixes x :: "64 word"
  assumes "unat x < 2 ^ 63"
  shows "unat x \<le> unat ((x + 1) AND 0xFFFFFFFFFFFFFFFE)"
proof -
  have "unat (x + 1) = unat x + 1" using assms by (simp add: unatSuc2 unat_add_lem')
  then show ?thesis by (simp add: and_not_one_unat)
qed

lemma realloc_post_NULL: "realloc_post p n s NULL t \<Longrightarrow> t = s"
  by (simp add: realloc_post_def)

text \<open>The heart of \<open>reserve\<close>: after a successful \<open>ms_realloc_ints\<close> of the
  vector's block to \<open>c \<ge> length xs\<close> cells and storing the new pointer and
  capacity, the vector represents the same list.\<close>
lemma vec_realloc_step:
  assumes rep: "vec_rep s v xs"
  assumes post: "realloc_post (vdata s v) (unat c) s q t" and q: "q \<noteq> NULL"
  assumes c: "length xs \<le> unat c" "0 < unat c"
  assumes f: "f (heap_MsIntVec_C t) = (heap_MsIntVec_C t)(v := r)"
  assumes r: "data_C r = q" "capacity_C r = c" "size_C r = size_C (heap_MsIntVec_C t v)"
  shows "IS_VALID(MsIntVec_C) t v \<and> vec_rep (heap_MsIntVec_C_update f t) v xs \<and>
         vec_blk (heap_MsIntVec_C_update f t) v = {ptr_val q ..+ unat c * 4} \<and>
         lframe (vec_fp s v \<union> {ptr_val q ..+ unat c * 4}) s (heap_MsIntVec_C_update f t) \<and>
         fresh_in s (vec_fp s v) {ptr_val q ..+ unat c * 4}"
proof -
  let ?p = "vdata s v" let ?n = "unat c" let ?OB = "vec_blk s v" let ?NB = "{ptr_val q ..+ ?n * 4}"
  let ?t' = "heap_MsIntVec_C_update f t"
  have osz: "old_size (ghost'state_'' s) ?p = vcap s v * 4" by (rule vec_rep_old_size[OF rep])
  have ob: "{ptr_val ?p ..+ old_size (ghost'state_'' s) ?p} = ?OB" by (simp add: osz vec_blk_def)
  have P: "lframe (?OB \<union> ?NB \<union> (if ?p = NULL then {} else {ptr_val ?p}) \<union> {ptr_val q}) s t"
          "ghost'state_'' t = (if ?p = NULL then ghost'state_'' s else (ghost'state_'' s)(ptr_val ?p := None))(ptr_val q \<mapsto> ?n * 4)"
          "\<forall>x \<in> ?NB. x \<in> ?OB \<or> \<not> fst (heap_typing s x)"
          "\<forall>i < ?n. PTR_VALID(32 word) (heap_typing t) (icell q i)"
          "?n * 4 \<le> addr_card"
          "\<forall>i < ?n. 4 * i + 4 \<le> vcap s v * 4 \<longrightarrow> PTR_VALID(32 word) (heap_typing s) (icell ?p i) \<longrightarrow>
              heap_w32 t (icell q i) = heap_w32 s (icell ?p i)"
    using post q unfolding realloc_post_def Let_def ob osz by (auto simp: vec_blk_def)
  have q_in: "ptr_val q \<in> ?NB" using c(2) by (auto simp: intvl_def intro!: exI[of _ 0])
  have p_in: "?p \<noteq> NULL \<Longrightarrow> ptr_val ?p \<in> ?OB" by (rule vec_rep_data_in_blk[OF rep])
  have fr: "lframe (?OB \<union> ?NB) s t"
    using P(1) by (rule lframe_mono) (use q_in p_in in auto)
  have sv_ob: "ptr_span v \<inter> ?OB = {}" using rep by (simp add: vec_rep_def)
  have sv_nb: "ptr_span v \<inter> ?NB = {}"
  proof -
    { fix x assume x: "x \<in> ptr_span v" "x \<in> ?NB"
      have "fst (heap_typing s x)" using vec_rep_typed[OF rep] x by (auto simp: vec_fp_def)
      then have False using P(3) x sv_ob by blast }
    then show ?thesis by blast
  qed
  have sv: "ptr_span v \<inter> (?OB \<union> ?NB) = {}" using sv_ob sv_nb by blast
  have hv: "heap_MsIntVec_C t v = heap_MsIntVec_C s v" using fr sv by (simp add: lframe_def)
  have valid: "IS_VALID(MsIntVec_C) t v"
    using lframe_valid[OF fr, of v] sv vec_rep_valid[OF rep] by simp
  have ht': "heap_MsIntVec_C ?t' v = r" by (simp add: f)
  have len: "length xs = vsize s v" "length xs \<le> vcap s v" using rep by (auto simp: vec_rep_def)
  have vals: "\<forall>i < length xs. heap_w32 t (icell q i) = UCAST(32 signed \<rightarrow> 32) (xs ! i)"
  proof (intro allI impI)
    fix i assume i: "i < length xs"
    then have pnn: "?p \<noteq> NULL" using rep len by (auto simp: vec_rep_def)
    have "PTR_VALID(32 word) (heap_typing s) (icell ?p i)"
      using vec_rep_cell_valid[OF rep, of i] i len by simp
    then show "heap_w32 t (icell q i) = UCAST(32 signed \<rightarrow> 32) (xs ! i)"
      using P(6) i c(1) len vec_rep_cell_val[OF rep, of i] by auto
  qed
  have rep': "vec_rep ?t' v xs"
    unfolding vec_rep_def vec_blk_def
    using valid r P(2) P(4) P(5) c q len vals sv_nb hv
    by (simp add: f fun_upd_apply)
  have blk': "vec_blk ?t' v = ?NB" by (simp add: vec_blk_def f r)
  have fr2: "lframe (ptr_span v) t ?t'"
    by (rule lframe_MsIntVec_upd_gen) (simp add: f fun_upd_apply)
  have frame: "lframe (vec_fp s v \<union> ?NB) s ?t'"
    by (rule lframe_mono[OF lframe_trans[OF fr fr2]]) (auto simp: vec_fp_def)
  have fresh: "fresh_in s (vec_fp s v) ?NB"
    using P(3) by (auto simp: fresh_in_def vec_fp_def)
  show ?thesis using valid rep' blk' frame fresh by simp
qed

lemma if_less_max: "(if (a::'a::linorder) < b then b else a) = max a b"
  by (auto simp add: max_def)

lemma reserve_arith:
  fixes mc cap add :: "64 word"
  assumes "\<not> mc \<le> cap" "\<not> 0x7FFFFFFE < mc" "\<not> 0x7FFFFFFE < cap"
     "(mc - cap + 1 AND 0xFFFFFFFFFFFFFFFE) \<le> add" "\<not> 0x7FFFFFFE - cap < add"
  shows "unat (cap + add) = unat cap + unat add" "unat mc \<le> unat (cap + add)" "unat cap < unat mc"
proof -
  have cm: "unat cap < unat mc" using assms(1) by (simp add: word_le_nat_alt)
  have mL: "unat mc \<le> 0x7FFFFFFE" using assms(2) by (simp add: word_less_nat_alt)
  have cL: "unat cap \<le> 0x7FFFFFFE" using assms(3) by (simp add: word_less_nat_alt)
  have "cap \<le> mc" using assms(1) by simp
  then have d: "unat (mc - cap) = unat mc - unat cap" by (rule unat_sub)
  have "unat (mc - cap) \<le> unat (mc - cap + 1 AND 0xFFFFFFFFFFFFFFFE)"
    by (rule even_round_up_ge) (use d mL in simp)
  also have "\<dots> \<le> unat add" using assms(4) by (simp add: word_le_nat_alt)
  finally have na: "unat mc - unat cap \<le> unat add" using d by simp
  have "unat (0x7FFFFFFE - cap) = 0x7FFFFFFE - unat cap" using cL by (simp add: unat_sub word_le_nat_alt)
  then have aL: "unat add \<le> 0x7FFFFFFE - unat cap" using assms(5) by (simp add: word_less_nat_alt)
  show s: "unat (cap + add) = unat cap + unat add"
    using aL cL by (intro unat_add_lem[THEN iffD1]) simp
  show "unat mc \<le> unat (cap + add)" using s na cm by simp
  show "unat cap < unat mc" by (rule cm)
qed

lemma reserve_success:
  assumes rep: "vec_rep s v xs"
  assumes a: "\<not> mc \<le> capacity_C (heap_MsIntVec_C s v)" "\<not> 0x7FFFFFFE < mc"
             "\<not> 0x7FFFFFFE < capacity_C (heap_MsIntVec_C s v)"
             "\<not> 0x7FFFFFFE - capacity_C (heap_MsIntVec_C s v) < max geo (mc - capacity_C (heap_MsIntVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)"
  assumes q: "q \<noteq> NULL"
  assumes post: "realloc_post (vdata s v) (unat (capacity_C (heap_MsIntVec_C s v) + max geo (mc - capacity_C (heap_MsIntVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE))) s q t"
  defines "c \<equiv> capacity_C (heap_MsIntVec_C s v) + max geo (mc - capacity_C (heap_MsIntVec_C s v) + 1 AND 0xFFFFFFFFFFFFFFFE)"
  defines "t' \<equiv> heap_MsIntVec_C_update ((\<lambda>h. h(v := capacity_C_update (\<lambda>_. c) (h v))) \<circ> (\<lambda>h. h(v := data_C_update (\<lambda>_. q) (h v)))) t"
  shows "IS_VALID(MsIntVec_C) t v \<and> vec_rep t' v xs \<and> unat mc \<le> unat c \<and>
         lframe (vec_fp s v \<union> vec_blk t' v) s t' \<and> fresh_in s (vec_fp s v) (vec_blk t' v) \<and> \<not> unat mc \<le> vcap s v"
proof -
  note ar = reserve_arith[OF a(1-3) max.cobounded2 a(4)]
  have c: "length xs \<le> unat c" "0 < unat c" "unat mc \<le> unat c" "\<not> unat mc \<le> vcap s v"
    using ar vec_rep_cap[OF rep] unfolding c_def by auto
  note step = vec_realloc_step[OF rep post[folded c_def] q c(1,2),
     where f="(\<lambda>h. h(v := capacity_C_update (\<lambda>_. c) (h v))) \<circ> (\<lambda>h. h(v := data_C_update (\<lambda>_. q) (h v)))"
       and r="capacity_C_update (\<lambda>_. c) (data_C_update (\<lambda>_. q) (heap_MsIntVec_C t v))"]
  have st: "IS_VALID(MsIntVec_C) t v \<and> vec_rep t' v xs \<and> vec_blk t' v = {ptr_val q ..+ unat c * 4} \<and>
         lframe (vec_fp s v \<union> {ptr_val q ..+ unat c * 4}) s t' \<and> fresh_in s (vec_fp s v) {ptr_val q ..+ unat c * 4}"
    unfolding t'_def by (rule step) (simp_all add: fun_eq_iff fun_upd_apply)
  then show ?thesis using c by simp
qed

lemma ms_vec_reserve'_spec:
  assumes rep: "vec_rep s v xs"
  shows "ms_vec_reserve' v mc \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 1 \<and> vec_rep t v xs \<and> unat mc \<le> vcap t v \<and>
       lframe (vec_fp s v \<union> vec_blk t v) s t \<and> fresh_in s (vec_fp s v) (vec_blk t v) \<and>
       (unat mc \<le> vcap s v \<longrightarrow> t = s)) \<or>
    (r = Result 0 \<and> t = s)\<rbrace>"
  unfolding ms_vec_reserve'_def fold_alloc_L if_less_max
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule vec_rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal by (simp add: word_le_nat_alt)
  subgoal by (auto simp: fresh_in_def vec_fp_def)
  subgoal by (rule vec_rep_realloc_pre[OF rep])
  subgoal premises p for _ _ _ _ _ _ _ _ q t
    using reserve_success[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p for _ _ _ _ _ _ _ _ q t
    using reserve_success[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p for _ _ _ _ _ _ _ _ q t
    using reserve_success[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p for _ _ _ _ _ _ _ _ q t
    using reserve_success[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p for _ _ _ _ _ _ _ _ q t
    using reserve_success[OF rep p(1-3,8) p(13,14)] by simp
  subgoal premises p for _ _ _ _ _ _ _ _ q t
    using reserve_success[OF rep p(1-3,8) p(13,14)] p(15) by simp
  done

text \<open>\<open>runs_to_vcg\<close>-style form of the reserve specification, for callers.\<close>
lemma ms_vec_reserve'_vcg:
  assumes rep: "vec_rep s v xs"
  assumes ok: "\<And>t. vec_rep t v xs \<Longrightarrow> unat mc \<le> vcap t v \<Longrightarrow>
                  lframe (vec_fp s v \<union> vec_blk t v) s t \<Longrightarrow> fresh_in s (vec_fp s v) (vec_blk t v) \<Longrightarrow>
                  (unat mc \<le> vcap s v \<longrightarrow> t = s) \<Longrightarrow> Q (Result 1) t"
  assumes fail: "Q (Result 0) s"
  shows "ms_vec_reserve' v mc \<bullet> s \<lbrace>Q\<rbrace>"
  by (rule runs_to_weaken[OF ms_vec_reserve'_spec[OF rep]]) (use ok fail in auto)

lemma vec_rep_append:
  assumes rep: "vec_rep t v xs" and lt: "length xs < vcap t v"
  shows "vec_rep (heap_MsIntVec_C_update (\<lambda>a. a(v := size_C_update (\<lambda>a. a + 1) (a v)))
            (heap_w32_update (\<lambda>h. h(icell (vdata t v) (length xs) := UCAST(32 signed \<rightarrow> 32) y)) t)) v (xs @ [y])"
proof -
  have len: "length xs = vsize t v" using rep by (simp add: vec_rep_def)
  have "vsize t v + unat (1::64 word) < 2 ^ LENGTH(64)"
    using lt len unat_lt2p[of "capacity_C (heap_MsIntVec_C t v)"] by simp
  then have su: "unat (size_C (heap_MsIntVec_C t v) + 1) = Suc (vsize t v)"
    by (subst unat_add_lem[THEN iffD1]) simp_all
  show ?thesis
    using rep lt su len
    unfolding vec_rep_def vec_blk_def
    apply (clarsimp simp: fun_upd_apply nth_append split: if_splits)
    subgoal for i
      apply (intro conjI impI)
       subgoal using icell_inj[of i "vcap t v" "vsize t v" "vdata t v"]
           order.strict_trans[of i "vsize t v" "vcap t v"] by simp
      subgoal by (subgoal_tac "i = vsize t v") simp_all
      done
    done
qed

lemma unat_plus1_small: "unat (x::64 word) < 2147483646 \<Longrightarrow> unat (x + 1) = Suc (unat x)"
  by (subst unat_add_lem[THEN iffD1]) simp_all

lemma ms_vec_push'_spec:
  assumes rep: "vec_rep s v xs"
  shows "ms_vec_push' v x \<bullet> s \<lbrace>\<lambda>r t.
     (r = Result 1 \<and> vec_rep t v (xs @ [word_of_int x]) \<and> lframe (vec_fp s v \<union> vec_blk t v) s t \<and>
        fresh_in s (vec_fp s v) (vec_blk t v)) \<or>
     (r = Result 0 \<and> t = s)\<rbrace>"
  unfolding ms_vec_push'_def
  supply ms_vec_reserve'_vcg[where xs=xs, runs_to_vcg]
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule vec_rep_valid[OF rep])
  subgoal by (rule rep)
  subgoal for _ _ ta by (rule vec_rep_valid)
  subgoal premises p for _ _ ta
  proof -
    have "unat (size_C (heap_MsIntVec_C s v) + 1) = Suc (length xs)"
      using p(1) vec_rep_len[OF rep] unat_plus1_small[of "size_C (heap_MsIntVec_C s v)"]
      by (simp add: word_le_nat_alt)
    then show ?thesis
      using vec_rep_cell_valid_w[OF p(4), of "size_C (heap_MsIntVec_C ta v)"] p(5) vec_rep_len[OF p(4)]
      by simp
  qed
  subgoal premises p for _ _ ta
  proof -
    have "unat (size_C (heap_MsIntVec_C s v) + 1) = Suc (length xs)"
      using p(1) vec_rep_len[OF rep] unat_plus1_small[of "size_C (heap_MsIntVec_C s v)"]
      by (simp add: word_le_nat_alt)
    then show ?thesis
      using vec_rep_append[OF p(4), of "word_of_int x"] p(5) vec_rep_len[OF p(4)] by simp
  qed
  subgoal premises p for _ _ ta
  proof -
    have su: "unat (size_C (heap_MsIntVec_C s v) + 1) = Suc (length xs)"
      using p(1) vec_rep_len[OF rep] unat_plus1_small[of "size_C (heap_MsIntVec_C s v)"]
      by (simp add: word_le_nat_alt)
    let ?c = "icell (vdata ta v) (vsize ta v)"
    let ?t2 = "heap_w32_update (\<lambda>a. a(?c := UCAST(32 signed \<rightarrow> 32) (word_of_int x))) ta"
    have f2: "lframe (vec_blk ta v) ta ?t2"
      apply (rule lframe_mono[OF lframe_w32_upd_gen[where c="?c"]])
       apply (simp add: fun_upd_apply)
      using icell_span_sub[of "vsize ta v" "vcap ta v" "vdata ta v"] su p(5) vec_rep_len[OF p(4)]
      by (simp add: vec_blk_def)
    have f3: "lframe (ptr_span v) ?t2 (heap_MsIntVec_C_update (\<lambda>a. a(v := size_C_update (\<lambda>a. a + 1) (a v))) ?t2)"
      by (rule lframe_MsIntVec_upd_gen) (simp add: fun_upd_apply)
    show ?thesis
      apply (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF p(6) f2] f3], simplified])
      apply (auto simp: vec_fp_def vec_blk_def)
      done
  qed
  subgoal premises p for _ _ ta
    using p(7) by (simp add: vec_blk_def)
  done

text \<open>Loop invariant of \<open>grow_to\<close>: cells \<open>[0, i)\<close> hold the old list padded with
  \<open>y\<close>; only the int heap changed, and only inside the vector's block.\<close>
definition grow_inv ::
  "lifted_globals \<Rightarrow> MsIntVec_C ptr \<Rightarrow> 32 signed word list \<Rightarrow> 32 word \<Rightarrow> 64 word \<Rightarrow> 64 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "grow_inv t v xs y n i u \<equiv>
     length xs \<le> unat i \<and> unat i \<le> unat n \<and> (\<exists>h. u = heap_w32_update (\<lambda>_. h) t) \<and>
     (\<forall>j < unat i. heap_w32 u (icell (vdata t v) j) = (if j < length xs then UCAST(32 signed \<rightarrow> 32) (xs ! j) else y)) \<and>
     lframe (vec_blk t v) t u"

lemma grow_loop:
  assumes rep: "vec_rep t v xs" and cap: "unat n \<le> vcap t v" and lt: "length xs < unat n"
  shows "(whileLoop (\<lambda>i s. i < n)
          (\<lambda>i. do {
                guard (\<lambda>s. IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s v +\<^sub>p uint i)));
                modify (\<lambda>s. heap_w32_update
                      (\<lambda>h. h(PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s v +\<^sub>p uint i) := y)) s);
                return (i + 1)
              }) (size_C (heap_MsIntVec_C t v)) :: (unit, 64 word, lifted_globals) spec_monad) \<bullet> t
         \<lbrace>\<lambda>r u. \<exists>i. r = Result i \<and> grow_inv t v xs y n n u\<rbrace>"
proof (rule runs_to_whileLoop_res'[where I="grow_inv t v xs y n" and R="measure (\<lambda>(i, s). unat n - unat i)"])
  show "wf (measure (\<lambda>(i, s). unat n - unat i))" by simp
next
  show "grow_inv t v xs y n (size_C (heap_MsIntVec_C t v)) t"
    using rep lt by (auto simp: grow_inv_def vec_rep_def intro!: exI[of _ "heap_w32 t"])
next
  fix i u assume "\<not> i < n" "grow_inv t v xs y n i u"
  then have "i = n" by (auto simp: grow_inv_def word_less_nat_alt)
  then show "\<exists>j. Result i = Result j \<and> grow_inv t v xs y n n u" using \<open>grow_inv t v xs y n i u\<close> by simp
next
  fix i u assume c: "i < n" and inv: "grow_inv t v xs y n i u"
  obtain h where u: "u = heap_w32_update (\<lambda>_. h) t" using inv by (auto simp: grow_inv_def)
  have iu: "unat i < unat n" using c by (simp add: word_less_nat_alt)
  have ic: "unat i < vcap t v" using iu cap by simp
  have valid: "IS_VALID(32 word) u (icell (vdata t v) (unat i))"
    using vec_rep_cell_valid[OF rep ic] u by simp
  have i1: "unat (i + 1) = Suc (unat i)"
    using iu unat_lt2p[of n] by (subst unat_add_lem[THEN iffD1]) simp_all
  have bound: "vcap t v * 4 \<le> addr_card" using rep by (simp add: vec_rep_def)
  let ?c = "icell (vdata t v) (unat i)"
  let ?u' = "heap_w32_update (\<lambda>h. h(?c := y)) u"
  have fr: "lframe (vec_blk t v) u ?u'"
    apply (rule lframe_mono[OF lframe_w32_upd_gen[where c="?c"]])
     apply (simp add: fun_upd_apply)
    using icell_span_sub[OF ic, of "vdata t v"] by (simp add: vec_blk_def)
  have inv': "grow_inv t v xs y n (i + 1) ?u'"
    unfolding grow_inv_def
  proof (intro conjI)
    show "length xs \<le> unat (i + 1)" using inv i1 by (simp add: grow_inv_def)
    show "unat (i + 1) \<le> unat n" using i1 iu by simp
    show "\<exists>h. ?u' = heap_w32_update (\<lambda>_. h) t"
      by (rule exI[of _ "(heap_w32 u)(?c := y)"]) (simp add: u)
    have "lframe (vec_blk t v) t u" using inv by (simp add: grow_inv_def)
    from lframe_trans[OF this fr] show "lframe (vec_blk t v) t ?u'" by simp
    show "\<forall>j < unat (i + 1). heap_w32 ?u' (icell (vdata t v) j) =
             (if j < length xs then UCAST(32 signed \<rightarrow> 32) (xs ! j) else y)"
    proof (intro allI impI)
      fix j assume j: "j < unat (i + 1)"
      show "heap_w32 ?u' (icell (vdata t v) j) = (if j < length xs then UCAST(32 signed \<rightarrow> 32) (xs ! j) else y)"
      proof (cases "j = unat i")
        case True then show ?thesis using inv by (simp add: grow_inv_def)
      next
        case False
        then have "icell (vdata t v) j \<noteq> ?c"
          using icell_inj[of j "vcap t v" "unat i" "vdata t v"] j i1 ic bound by auto
        then show ?thesis using inv j i1 False by (auto simp: grow_inv_def fun_upd_apply u)
      qed
    qed
  qed
  show "(do {
          guard (\<lambda>s. IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s v +\<^sub>p uint i)));
          modify (\<lambda>s. heap_w32_update
                (\<lambda>h. h(PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s v +\<^sub>p uint i) := y)) s);
          return (i + 1)
        }) \<bullet> u \<lbrace>\<lambda>r s'. \<forall>b. r = Result b \<longrightarrow> grow_inv t v xs y n b s' \<and>
                ((b, s'), (i, u)) \<in> measure (\<lambda>(i, s). unat n - unat i)\<rbrace>"
    apply runs_to_vcg
    subgoal using valid u by simp
    subgoal using inv' u by simp
    subgoal using i1 iu by simp
    done
qed

lemma grow_final:
  assumes rep: "vec_rep t v xs" and inv: "grow_inv t v xs (UCAST(32 signed \<rightarrow> 32) y) n n u"
  assumes cap: "unat n \<le> vcap t v"
  defines "u' \<equiv> heap_MsIntVec_C_update (\<lambda>h. h(v := size_C_update (\<lambda>_. n) (h v))) u"
  shows "vec_rep u' v (xs @ replicate (unat n - length xs) y) \<and> vec_blk u' v = vec_blk t v \<and>
         lframe (vec_blk t v \<union> ptr_span v) t u'"
proof -
  obtain h where u: "u = heap_w32_update (\<lambda>_. h) t" using inv by (auto simp: grow_inv_def)
  have le: "length xs \<le> unat n" using inv by (simp add: grow_inv_def)
  have cells: "\<forall>j < unat n. h (icell (vdata t v) j) =
       UCAST(32 signed \<rightarrow> 32) ((xs @ replicate (unat n - length xs) y) ! j)"
    using inv u by (auto simp: grow_inv_def nth_append)
  have "vec_rep u' v (xs @ replicate (unat n - length xs) y)"
    using rep cap le cells unfolding vec_rep_def vec_blk_def u'_def u by (simp add: fun_upd_apply)
  moreover have "vec_blk u' v = vec_blk t v" by (simp add: vec_blk_def u'_def u)
  moreover have "lframe (vec_blk t v \<union> ptr_span v) t u'"
  proof -
    have f1: "lframe (vec_blk t v) t u" using inv by (simp add: grow_inv_def)
    have f2: "lframe (ptr_span v) u u'"
      unfolding u'_def by (rule lframe_MsIntVec_upd_gen) (simp add: fun_upd_apply)
    show ?thesis by (rule lframe_trans[OF f1 f2])
  qed
  ultimately show ?thesis by simp
qed

lemma grow_done:
  assumes rep: "vec_rep t v xs" and inv: "grow_inv t v xs (UCAST(32 signed \<rightarrow> 32) y) n n u"
  assumes cap: "unat n \<le> vcap t v"
  assumes fr0: "lframe (vec_fp s v \<union> vec_blk t v) s t" and fresh0: "fresh_in s (vec_fp s v) (vec_blk t v)"
  defines "u' \<equiv> heap_MsIntVec_C_update (\<lambda>h. h(v := size_C_update (\<lambda>_. n) (h v))) u"
  shows "vec_rep u' v (xs @ replicate (unat n - length xs) y) \<and>
         lframe (vec_fp s v \<union> vec_blk u' v) s u' \<and> fresh_in s (vec_fp s v) (vec_blk u' v)"
proof -
  note g = grow_final[OF rep inv cap, folded u'_def]
  have "lframe (vec_fp s v \<union> vec_blk t v) s u'"
    by (rule lframe_mono[OF lframe_trans[OF fr0 g[THEN conjunct2, THEN conjunct2]]]) (auto simp: vec_fp_def)
  then show ?thesis using g fresh0 by simp
qed

lemma ms_vec_grow_to'_spec:
  assumes rep: "vec_rep s v xs"
  shows "ms_vec_grow_to' v n pad \<bullet> s \<lbrace>\<lambda>r t.
     if unat n \<le> length xs then r = Result 1 \<and> t = s
     else (r = Result 1 \<and> vec_rep t v (xs @ replicate (unat n - length xs) (word_of_int pad)) \<and>
             lframe (vec_fp s v \<union> vec_blk t v) s t \<and> fresh_in s (vec_fp s v) (vec_blk t v)) \<or>
          (r = Result 0 \<and> t = s)\<rbrace>"
  unfolding ms_vec_grow_to'_def
  supply ms_vec_reserve'_vcg[where xs=xs, runs_to_vcg]
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule vec_rep_valid[OF rep])
  subgoal using vec_rep_len[OF rep] by (simp add: word_le_nat_alt)
  subgoal using vec_rep_len[OF rep] by (simp add: word_le_nat_alt)
  subgoal by (rule rep)
  subgoal for t by (rule vec_rep_valid)
  subgoal premises p for t va ta
  proof -
    have lt: "length xs < unat n" using p(1) vec_rep_len[OF rep] by (simp add: word_le_nat_alt)
    show ?thesis
      apply (rule runs_to_weaken[OF grow_loop[OF p(2) p(3) lt, where y="UCAST(32 signed \<rightarrow> 32) (word_of_int pad)"]])
      apply clarsimp
      apply runs_to_vcg
      apply (all \<open>(drule grow_done[OF p(2) _ p(3) p(4) p(5)])\<close>)
      using lt by auto
  qed
  subgoal using vec_rep_len[OF rep] by (simp add: word_le_nat_alt)
  done

lemma heap_w32_upd_read:
  "heap_w32_update (\<lambda>a. a(x := a y)) s = heap_w32_update (\<lambda>a. a(x := heap_w32 s y)) s"
  by simp

lemma copy_after_reserve:
  assumes rs: "vec_rep s src xs" and dis: "vec_fp s src \<inter> vec_fp s dst = {}"
  assumes fr: "lframe (vec_fp s dst \<union> vec_blk ta dst) s ta" and fresh: "fresh_in s (vec_fp s dst) (vec_blk ta dst)"
  shows "vec_rep ta src xs \<and> vec_fp ta src = vec_fp s src \<and> vec_blk ta dst \<inter> vec_fp ta src = {} \<and>
         ptr_span dst \<inter> vec_fp ta src = {}"
proof -
  have A: "(vec_fp s dst \<union> vec_blk ta dst) \<inter> vec_fp s src = {}"
    using dis fresh vec_rep_typed[OF rs] by (auto simp: fresh_in_def)
  note f = vec_rep_frame[OF rs fr A]
  then show ?thesis using A by (auto simp: vec_fp_def)
qed

definition copy_inv ::
  "lifted_globals \<Rightarrow> MsIntVec_C ptr \<Rightarrow> MsIntVec_C ptr \<Rightarrow> 32 signed word list \<Rightarrow> 64 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "copy_inv ta src dst xs i u \<equiv>
     unat i \<le> length xs \<and> (\<exists>h. u = heap_w32_update (\<lambda>_. h) ta) \<and> vec_rep u src xs \<and>
     (\<forall>j < unat i. heap_w32 u (icell (vdata ta dst) j) = UCAST(32 signed \<rightarrow> 32) (xs ! j)) \<and>
     lframe (vec_blk ta dst) ta u"

lemma copy_loop:
  assumes rd: "vec_rep ta dst ys" and rs: "vec_rep ta src xs" and cap: "length xs \<le> vcap ta dst"
  assumes D: "vec_blk ta dst \<inter> vec_fp ta src = {}"
  shows "(whileLoop (\<lambda>i s. i < size_C (heap_MsIntVec_C s src))
          (\<lambda>i. do {
                guard (\<lambda>s. IS_VALID(MsIntVec_C) s dst);
                guard (\<lambda>s. IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s dst +\<^sub>p uint i)));
                guard (\<lambda>s. IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s src +\<^sub>p uint i)));
                modify (\<lambda>s. heap_w32_update
                      (\<lambda>a. a(PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s dst +\<^sub>p uint i) :=
                              a (PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s src +\<^sub>p uint i)))) s);
                return (i + 1)
              }) 0 :: (unit, 64 word, lifted_globals) spec_monad) \<bullet> ta
         \<lbrace>\<lambda>r u. \<exists>i. r = Result i \<and> unat i = length xs \<and> copy_inv ta src dst xs i u\<rbrace>"
proof (rule runs_to_whileLoop_res'[where I="copy_inv ta src dst xs" and R="measure (\<lambda>(i, s). length xs - unat i)"])
  show "wf (measure (\<lambda>(i, s). length xs - unat i))" by simp
next
  show "copy_inv ta src dst xs 0 ta"
    using rs by (auto simp: copy_inv_def intro!: exI[of _ "heap_w32 ta"])
next
  fix i u assume c: "\<not> i < size_C (heap_MsIntVec_C u src)" and inv: "copy_inv ta src dst xs i u"
  have "length xs = vsize u src" using inv by (auto simp: copy_inv_def vec_rep_def)
  then have "unat i = length xs" using c inv by (simp add: copy_inv_def word_less_nat_alt)
  then show "\<exists>j. Result i = Result j \<and> unat j = length xs \<and> copy_inv ta src dst xs j u" using inv by simp
next
  fix i u assume c: "i < size_C (heap_MsIntVec_C u src)" and inv: "copy_inv ta src dst xs i u"
  obtain h where u: "u = heap_w32_update (\<lambda>_. h) ta" using inv by (auto simp: copy_inv_def)
  have rsu: "vec_rep u src xs" using inv by (simp add: copy_inv_def)
  have il: "unat i < length xs"
    using c vec_rep_len[OF rsu] by (simp add: word_less_nat_alt)
  have ic: "unat i < vcap ta dst" using il cap by simp
  have bound: "vcap ta dst * 4 \<le> addr_card" using rd by (simp add: vec_rep_def)
  have vd: "IS_VALID(32 word) u (icell (vdata ta dst) (unat i))"
    using vec_rep_cell_valid[OF rd ic] u by simp
  have vs: "IS_VALID(32 word) u (icell (vdata u src) (unat i))"
    using vec_rep_cell_valid[OF rsu, of "unat i"] il vec_rep_cap[OF rsu] by simp
  have val: "heap_w32 u (icell (vdata u src) (unat i)) = UCAST(32 signed \<rightarrow> 32) (xs ! unat i)"
    using vec_rep_cell_val[OF rsu il] .
  have i1: "unat (i + 1) = Suc (unat i)"
    using il unat_lt2p[of "size_C (heap_MsIntVec_C u src)"] vec_rep_len[OF rsu]
    by (subst unat_add_lem[THEN iffD1]) simp_all
  let ?c = "icell (vdata ta dst) (unat i)"
  let ?u' = "heap_w32_update (\<lambda>h. h(?c := UCAST(32 signed \<rightarrow> 32) (xs ! unat i))) u"
  have csub: "ptr_span ?c \<subseteq> vec_blk ta dst"
    using icell_span_sub[OF ic, of "vdata ta dst"] by (simp add: vec_blk_def)
  have fr: "lframe (ptr_span ?c) u ?u'"
    by (rule lframe_w32_upd_gen) (simp add: fun_upd_apply)
  have fpu: "vec_fp u src = vec_fp ta src" by (simp add: u vec_fp_def vec_blk_def)
  have inv': "copy_inv ta src dst xs (i + 1) ?u'"
    unfolding copy_inv_def
  proof (intro conjI)
    show "unat (i + 1) \<le> length xs" using i1 il by simp
    show "\<exists>h. ?u' = heap_w32_update (\<lambda>_. h) ta"
      by (rule exI[of _ "(heap_w32 u)(?c := UCAST(32 signed \<rightarrow> 32) (xs ! unat i))"]) (simp add: u)
    show "vec_rep ?u' src xs"
      using vec_rep_frame[OF rsu fr] D csub fpu by blast
    have "lframe (vec_blk ta dst) ta u" using inv by (simp add: copy_inv_def)
    from lframe_trans[OF this lframe_mono[OF fr csub]] show "lframe (vec_blk ta dst) ta ?u'" by simp
    show "\<forall>j < unat (i + 1). heap_w32 ?u' (icell (vdata ta dst) j) = UCAST(32 signed \<rightarrow> 32) (xs ! j)"
    proof (intro allI impI)
      fix j assume j: "j < unat (i + 1)"
      show "heap_w32 ?u' (icell (vdata ta dst) j) = UCAST(32 signed \<rightarrow> 32) (xs ! j)"
      proof (cases "j = unat i")
        case True then show ?thesis by simp
      next
        case False
        then have "icell (vdata ta dst) j \<noteq> ?c"
          using icell_inj[of j "vcap ta dst" "unat i" "vdata ta dst"] j i1 ic bound by auto
        then show ?thesis using inv j i1 False by (auto simp: copy_inv_def fun_upd_apply u)
      qed
    qed
  qed
  show "(do {
          guard (\<lambda>s. IS_VALID(MsIntVec_C) s dst);
          guard (\<lambda>s. IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s dst +\<^sub>p uint i)));
          guard (\<lambda>s. IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s src +\<^sub>p uint i)));
          modify (\<lambda>s. heap_w32_update
                (\<lambda>a. a(PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s dst +\<^sub>p uint i) :=
                        a (PTR_COERCE(32 signed word \<rightarrow> 32 word) (vdata s src +\<^sub>p uint i)))) s);
          return (i + 1)
        }) \<bullet> u \<lbrace>\<lambda>r s'. \<forall>b. r = Result b \<longrightarrow> copy_inv ta src dst xs b s' \<and>
                ((b, s'), (i, u)) \<in> measure (\<lambda>(i, s). length xs - unat i)\<rbrace>"
    apply runs_to_vcg
    subgoal using rd u by (simp add: vec_rep_def)
    subgoal using vd u by simp
    subgoal using vs by simp
    subgoal
    proof -
      have vdu: "vdata u dst = vdata ta dst" by (simp add: u)
      show ?thesis
        apply (simp only: heap_w32_upd_read)
        using inv' val by (simp add: vdu)
    qed
    subgoal using i1 il by simp
    done
qed

lemma copy_done:
  assumes rd: "vec_rep ta dst ys" and inv: "copy_inv ta src dst xs i u" and len: "unat i = length xs"
  assumes cap: "length xs \<le> vcap ta dst" and ne: "src \<noteq> dst"
  assumes sd: "ptr_span dst \<inter> vec_fp ta src = {}"
  assumes fr0: "lframe (vec_fp s dst \<union> vec_blk ta dst) s ta" and fresh0: "fresh_in s (vec_fp s dst) (vec_blk ta dst)"
  defines "u' \<equiv> heap_MsIntVec_C_update (\<lambda>a. a(dst := size_C_update (\<lambda>b. size_C (a src)) (a dst))) u"
  shows "IS_VALID(MsIntVec_C) u dst \<and> vec_rep u' dst xs \<and> vec_rep u' src xs \<and>
         lframe (vec_fp s dst \<union> vec_blk u' dst) s u' \<and> fresh_in s (vec_fp s dst) (vec_blk u' dst)"
proof -
  obtain h where u: "u = heap_w32_update (\<lambda>_. h) ta" using inv by (auto simp: copy_inv_def)
  have rsu: "vec_rep u src xs" using inv by (simp add: copy_inv_def)
  have szs: "unat (size_C (heap_MsIntVec_C u src)) = length xs" using vec_rep_len[OF rsu] by simp
  have cells: "\<forall>j < length xs. h (icell (vdata ta dst) j) = UCAST(32 signed \<rightarrow> 32) (xs ! j)"
    using inv len u by (auto simp: copy_inv_def)
  have valid: "IS_VALID(MsIntVec_C) u dst" using rd u by (simp add: vec_rep_def)
  have rdu: "vec_rep u' dst xs"
    using rd cap cells szs ne unfolding vec_rep_def vec_blk_def u'_def u by (simp add: fun_upd_apply)
  have f3: "lframe (ptr_span dst) u u'"
    unfolding u'_def by (rule lframe_MsIntVec_upd_gen) (simp add: fun_upd_apply)
  have fpu: "vec_fp u src = vec_fp ta src" by (simp add: u vec_fp_def vec_blk_def)
  have rsu': "vec_rep u' src xs"
    using vec_rep_frame[OF rsu f3] sd fpu by (auto simp: Int_commute)
  have blk: "vec_blk u' dst = vec_blk ta dst" by (simp add: u'_def u vec_blk_def fun_upd_apply)
  have f2: "lframe (vec_blk ta dst) ta u" using inv by (simp add: copy_inv_def)
  have "lframe (vec_fp s dst \<union> vec_blk ta dst) s u'"
    by (rule lframe_mono[OF lframe_trans[OF lframe_trans[OF fr0 f2] f3]]) (auto simp: vec_fp_def)
  then show ?thesis using valid rdu rsu' blk fresh0 by simp
qed

lemma ms_vec_copy'_spec:
  assumes rs: "vec_rep s src xs" and rd: "vec_rep s dst ys"
  assumes dis: "src \<noteq> dst \<Longrightarrow> vec_fp s src \<inter> vec_fp s dst = {}"
  shows "ms_vec_copy' src dst \<bullet> s \<lbrace>\<lambda>r t.
     if src = dst then r = Result 1 \<and> t = s
     else (r = Result 1 \<and> vec_rep t dst xs \<and> vec_rep t src xs \<and>
             lframe (vec_fp s dst \<union> vec_blk t dst) s t \<and> fresh_in s (vec_fp s dst) (vec_blk t dst)) \<or>
          (r = Result 0 \<and> t = s)\<rbrace>"
  unfolding ms_vec_copy'_def
  supply ms_vec_reserve'_vcg[where xs=ys, runs_to_vcg]
  apply (runs_to_vcg (no_unsafe_hyp_subst))
  subgoal by (rule vec_rep_valid[OF rs])
  subgoal by (rule rd)
  subgoal premises p for _ _ ta
    using copy_after_reserve[OF rs dis[OF p(1)] p(6) p(7)] by (simp add: vec_rep_def)
  subgoal premises p for _ _ ta
  proof -
    note ar = copy_after_reserve[OF rs dis[OF p(1)] p(6) p(7)]
    have cap: "length xs \<le> vcap ta dst" using p(5) vec_rep_len[OF rs] by simp
    show ?thesis
      apply (rule runs_to_weaken[OF copy_loop[OF p(4) ar[THEN conjunct1] cap ar[THEN conjunct2, THEN conjunct2, THEN conjunct1]]])
      apply clarsimp
      apply runs_to_vcg
      apply (all \<open>(drule (1) copy_done[OF p(4) _ _ cap p(1) ar[THEN conjunct2, THEN conjunct2, THEN conjunct2] p(6) p(7)])\<close>)
      apply auto
      done
  qed
  done

section \<open>Several vectors: frame reasoning for callers\<close>

text \<open>Any operation whose effect is \<open>lframe (F \<union> B)\<close> with \<open>B\<close> fresh relative to
  \<open>F\<close> preserves every vector whose footprint is disjoint from \<open>F\<close>, and the
  newly acquired block \<open>B\<close> stays disjoint from it.\<close>
lemma vec_rep_frame_fresh:
  assumes rep: "vec_rep s w ys" and fr: "lframe (F \<union> B) s t" and fresh: "fresh_in s F B"
  assumes dis: "F \<inter> vec_fp s w = {}"
  shows "vec_rep t w ys \<and> vec_fp t w = vec_fp s w \<and> B \<inter> vec_fp t w = {}"
proof -
  have A: "(F \<union> B) \<inter> vec_fp s w = {}"
    using dis fresh vec_rep_typed[OF rep] by (auto simp: fresh_in_def)
  show ?thesis using vec_rep_frame[OF rep fr A] A by auto
qed

lemma ms_vec_push'_other:
  assumes rv: "vec_rep s v xs" and rw: "vec_rep s w ys" and dis: "vec_fp s v \<inter> vec_fp s w = {}"
  shows "ms_vec_push' v x \<bullet> s \<lbrace>\<lambda>r t. vec_rep t w ys \<and> vec_fp t w = vec_fp s w \<and>
                                     vec_fp t v \<inter> vec_fp t w = {}\<rbrace>"
proof -
  have sv: "ptr_span v \<subseteq> vec_fp s v" by (simp add: vec_fp_def)
  show ?thesis
    apply (rule runs_to_weaken[OF ms_vec_push'_spec[OF rv, of x]])
    apply (elim disjE conjE)
     apply (frule (1) vec_rep_frame_fresh[OF rw _ _ dis])
     using sv rw dis by (auto simp: vec_fp_def)
qed

section \<open>Link to the C parser semantics\<close>

text \<open>The specifications above are about the abstracted functions.  AutoCorres2
  proves (kernel-checked) that each abstraction is refined by the C parser's
  Simpl body, including the prototype bodies defined above:\<close>
context vec_global_addresses
begin
lemmas vec_ac_corres =
  ms_vec_init'_ac_corres ms_vec_reserve'_ac_corres ms_vec_push'_ac_corres
  ms_vec_get'_ac_corres ms_vec_set'_ac_corres ms_vec_pop'_ac_corres
  ms_vec_shrink'_ac_corres ms_vec_grow_to'_ac_corres ms_vec_copy'_ac_corres
  ms_vec_clear'_ac_corres ms_realloc_ints'_ac_corres ms_free_ints'_ac_corres
end

end
