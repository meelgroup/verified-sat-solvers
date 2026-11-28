(* Heap-free concrete-abstract view of the MiniSAT C solver state
   (isabelle/INVARIANTS.md, sections 1.8, 2.1-2.3).

   The record cst holds the logical contents of every field of MsSolver
   (c/minisat_solver.h) at HOL types. The heap-level representation predicate
   solver_rep (later theories) maps the C struct to cst; every function
   contract is stated over cst and solver_wf. The definitions of this theory
   are FROZEN: change them only together with INVARIANTS.md.

   Naming (deviations from INVARIANTS.md, recorded there):
     cval fields c_*, aslot fields s_*, arena_abs fields a_*;
     refs/idx/clause/live -> arefs/aidx/aclause/alive;
     L r -> clits cs r; pos v -> tpos cs v; abstraction -> clause_abstraction;
     INT_MAX -> ms_int_max; UNDEF -> cref_undef.
   The state variable is written cs (Sigma is HOL syntax). *)
theory Solver_State
  imports Solver_Invariants "HOL-Library.Word"
begin

unbundle bit_operations_syntax

section \<open>Constants of the C port\<close>

definition ms_int_max :: nat where
  "ms_int_max = 2147483647"

text \<open>\<open>MS_CREF_UNDEF\<close> (\<open>minisat_arena.h:10\<close>).\<close>
definition cref_undef :: "32 word" where
  "cref_undef = 0xFFFFFFFF"

text \<open>\<open>MS_CLAUSE_MAX_LITERALS\<close>.\<close>
definition ms_clause_max_lits :: nat where
  "ms_clause_max_lits = 134217727"

section \<open>Literals and lifted Booleans (INVARIANTS.md 1.2)\<close>

definition valid_lit :: "nat \<Rightarrow> lit \<Rightarrow> bool" where
  "valid_lit n l \<longleftrightarrow> 0 \<le> l \<and> lit_var l < n"

text \<open>\<open>ms_lbool_equal\<close>: values with bit 1 set (2 and 3) all mean undef.\<close>
definition lbool_eq :: "8 word \<Rightarrow> 8 word \<Rightarrow> bool" where
  "lbool_eq a b \<longleftrightarrow> (b AND 2 \<noteq> 0 \<and> a AND 2 \<noteq> 0) \<or> (b AND 2 = 0 \<and> a = b)"

text \<open>\<open>ms_solver_value\<close>: \<open>(uint8_t)assigns[var l] XOR sign l\<close>.\<close>
definition lit_value :: "int list \<Rightarrow> lit \<Rightarrow> 8 word" where
  "lit_value A l = word_of_int (A ! lit_var l) XOR (if lit_sign l then 1 else 0)"

section \<open>Clauses and the arena (INVARIANTS.md 1.3, 1.4)\<close>

record cval =
  c_lits   :: "int list"     \<comment> \<open>\<open>MsClause.literals\<close>\<close>
  c_learnt :: bool
  c_xtra   :: bool           \<comment> \<open>\<open>has_extra\<close>\<close>
  c_mark   :: "32 word"      \<comment> \<open>0 live, 1 deleted\<close>
  c_act    :: "32 word"      \<comment> \<open>\<open>extra.activity\<close>, float bits, opaque\<close>
  c_absw   :: "32 word"      \<comment> \<open>\<open>extra.abstraction\<close>\<close>

text \<open>Size of a clause in 32-bit words of the C++ region allocator.\<close>
definition csize :: "cval \<Rightarrow> nat" where
  "csize K = 1 + length (c_lits K) + (if c_xtra K then 1 else 0)"

definition clause_abstraction :: "int list \<Rightarrow> 32 word" where
  "clause_abstraction ls = fold (\<lambda>l a. a OR push_bit (nat l div 2 mod 32) 1) ls 0"

record aslot =
  s_cl      :: cval
  s_ref     :: "32 word"     \<comment> \<open>logical word offset (the CRef)\<close>
  s_aw      :: nat           \<comment> \<open>\<open>allocated_words\<close>\<close>
  s_freed   :: bool
  s_reloced :: bool
  s_reloc   :: "32 word"
  s_owner   :: "64 word"     \<comment> \<open>address of \<open>relocation_owner\<close>\<close>

record arena_abs =
  a_slots  :: "aslot list"
  a_words  :: nat
  a_wasted :: nat
  a_xfield :: bool           \<comment> \<open>\<open>extra_clause_field\<close>\<close>

definition arena_wf :: "arena_abs \<Rightarrow> bool" where
  "arena_wf A \<longleftrightarrow>
     (\<forall>j<length (a_slots A).
        unat (s_ref (a_slots A ! j)) = sum_list (map s_aw (take j (a_slots A))) \<and>
        s_aw (a_slots A ! j) = csize (s_cl (a_slots A ! j))) \<and>
     a_words A = sum_list (map s_aw (a_slots A)) \<and> a_words A \<le> 2^32 - 1 \<and>
     a_wasted A = sum_list (map (csize \<circ> s_cl) (filter s_freed (a_slots A))) \<and>
     a_wasted A \<le> a_words A \<and>
     (\<forall>s\<in>set (a_slots A). c_xtra (s_cl s) = (c_learnt (s_cl s) \<or> a_xfield A)) \<and>
     (\<forall>s\<in>set (a_slots A). length (c_lits (s_cl s)) \<le> ms_clause_max_lits) \<and>
     (\<forall>s\<in>set (a_slots A). c_xtra (s_cl s) \<and> \<not> c_learnt (s_cl s) \<and>
                         (\<forall>l\<in>set (c_lits (s_cl s)). 0 \<le> l) \<longrightarrow>
                         c_absw (s_cl s) = clause_abstraction (c_lits (s_cl s)))"

definition arefs :: "arena_abs \<Rightarrow> 32 word set" where
  "arefs A = s_ref ` set (a_slots A)"

definition aidx :: "arena_abs \<Rightarrow> 32 word \<Rightarrow> nat" where
  "aidx A r = (THE j. j < length (a_slots A) \<and> s_ref (a_slots A ! j) = r)"

definition aclause :: "arena_abs \<Rightarrow> 32 word \<Rightarrow> cval" where
  "aclause A r = s_cl (a_slots A ! aidx A r)"

definition alive :: "arena_abs \<Rightarrow> 32 word \<Rightarrow> bool" where
  "alive A r \<longleftrightarrow> r \<in> arefs A \<and> \<not> s_freed (a_slots A ! aidx A r) \<and>
                  \<not> s_reloced (a_slots A ! aidx A r)"

section \<open>Watchers and the order heap (INVARIANTS.md 1.5, 1.6)\<close>

type_synonym watcher = "32 word \<times> int"   \<comment> \<open>(reference, blocker)\<close>

abbreviation wref :: "watcher \<Rightarrow> 32 word" where "wref \<equiv> fst"
abbreviation wblk :: "watcher \<Rightarrow> int" where "wblk \<equiv> snd"

text \<open>Pure part of \<open>heap_rep\<close>: \<open>HS\<close> is a duplicate-free list of keys and
  \<open>IX\<close> its index map (-1 for absent keys). The heap order is not included.\<close>
definition heap_keys_ok :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "heap_keys_ok HS IX \<longleftrightarrow>
     distinct HS \<and> (\<forall>k\<in>set HS. 0 \<le> k \<and> nat k < length IX) \<and>
     (\<forall>k<length IX.
        (int k \<in> set HS \<longrightarrow> 0 \<le> IX ! k \<and> nat (IX ! k) < length HS \<and> HS ! nat (IX ! k) = int k) \<and>
        (int k \<notin> set HS \<longrightarrow> IX ! k = -1)) \<and>
     length HS \<le> ms_int_max - 1"

section \<open>Scalar parts of the solver (INVARIANTS.md 1.8)\<close>

text \<open>\<open>uint64_t\<close> counters as 64-bit words; \<open>int64_t\<close> and \<open>int\<close> fields as
  their (signed) integer values.\<close>
record counters =
  dec_vars          :: "64 word"
  decisions         :: "64 word"
  rnd_decisions     :: "64 word"
  propagations      :: "64 word"
  clauses_literals  :: "64 word"
  learnts_literals  :: "64 word"
  max_literals      :: "64 word"
  tot_literals      :: "64 word"
  conflicts         :: "64 word"
  starts            :: "64 word"
  solves            :: "64 word"
  simpDB_props      :: int
  conflict_budget   :: int
  propagation_budget :: int
  simpDB_assigns    :: int
  learntsize_adjust_cnt :: int

text \<open>\<open>MsReal\<close> values are their IEEE binary64 bit patterns (opaque).\<close>
record settings =
  var_inc        :: "64 word"
  var_decay      :: "64 word"
  random_seed    :: "64 word"
  random_var_freq :: "64 word"
  cla_inc        :: "64 word"
  clause_decay   :: "64 word"
  garbage_frac   :: "64 word"
  max_learnts    :: "64 word"
  learntsize_factor :: "64 word"
  learntsize_inc :: "64 word"
  learntsize_adjust_confl :: "64 word"
  learntsize_adjust_inc :: "64 word"
  progress_estimate :: "64 word"
  restart_inc    :: "64 word"
  rnd_pol        :: bool
  rnd_init_act   :: bool
  phase_saving   :: int
  ccmin_mode     :: int
  learntsize_adjust_start_confl :: int
  restart_first  :: int
  luby_restart   :: bool
  remove_satisfied :: bool
  verbosity      :: int
  asynch_interrupt :: bool

text \<open>The interrupt hook: NULL, the trusted external hook
  \<open>ms_external_interrupt_hook\<close> (3.13), or any other function address.\<close>
datatype ihook = IH_Null | IH_External | IH_Other "64 word"

record hook_state =
  int_hook  :: ihook
  int_ctx   :: "64 word"
  coll_hook :: "64 word"     \<comment> \<open>function address, 0 = NULL\<close>
  coll_ctx  :: "64 word"

section \<open>The record \<open>cst\<close> (INVARIANTS.md 1.8)\<close>

record cst =
  ok      :: bool
  failed  :: bool
  nv      :: nat                         \<comment> \<open>\<open>assigns.size\<close>\<close>
  ass     :: "int list"                  \<comment> \<open>0 true, 1 false, 2 undef\<close>
  pol     :: "int list"
  dec     :: "int list"
  seen    :: "int list"
  lvl     :: "int list"
  rsn     :: "32 word list"
  act     :: "64 word list"              \<comment> \<open>activity, float bits\<close>
  trail   :: "int list"
  tlim    :: "int list"
  qh      :: nat
  tcap    :: nat                         \<comment> \<open>\<open>trail.capacity\<close>\<close>
  dirties :: "int list"
  wl      :: "(watcher list \<times> bool) list"   \<comment> \<open>(entries, dirty) per literal\<close>
  ar      :: arena_abs
  cls     :: "32 word list"
  lrn     :: "32 word list"
  hp      :: "int list"                  \<comment> \<open>\<open>order_heap.heap\<close>\<close>
  hix     :: "int list"                  \<comment> \<open>\<open>order_heap.indices\<close>\<close>
  stk     :: "int list"                  \<comment> \<open>\<open>analyze_stack\<close>\<close>
  tocl    :: "int list"                  \<comment> \<open>\<open>analyze_toclear\<close>\<close>
  asm     :: "int list"                  \<comment> \<open>\<open>assumptions\<close>\<close>
  confl   :: "int list"                  \<comment> \<open>\<open>conflict\<close>\<close>
  model   :: "int list"
  addtmp  :: "int list"
  ctr     :: counters
  cfg     :: settings
  hooks   :: hook_state

section \<open>Auxiliary notions (INVARIANTS.md 2.1)\<close>

definition dl :: "cst \<Rightarrow> nat" where
  "dl cs = length (tlim cs)"

definition assigned :: "cst \<Rightarrow> var \<Rightarrow> bool" where
  "assigned cs v \<longleftrightarrow> ass cs ! v \<noteq> 2"

definition lv :: "cst \<Rightarrow> var \<Rightarrow> nat" where
  "lv cs v = nat (lvl cs ! v)"

text \<open>Trail position of an assigned variable.\<close>
definition tpos :: "cst \<Rightarrow> var \<Rightarrow> nat" where
  "tpos cs v = (THE i. i < length (trail cs) \<and> lit_var (trail cs ! i) = v)"

definition tlast :: "cst \<Rightarrow> nat" where
  "tlast cs = (if tlim cs = [] then 0 else nat (last (tlim cs)))"

definition level_at :: "cst \<Rightarrow> nat \<Rightarrow> nat" where
  "level_at cs i = card {k. k < dl cs \<and> nat (tlim cs ! k) \<le> i}"

definition cl :: "cst \<Rightarrow> 32 word \<Rightarrow> cval" where
  "cl cs r = aclause (ar cs) r"

definition clits :: "cst \<Rightarrow> 32 word \<Rightarrow> lit list" where
  "clits cs r = c_lits (cl cs r)"

definition db_refs :: "cst \<Rightarrow> 32 word set" where
  "db_refs cs = set (cls cs) \<union> set (lrn cs)"

definition rootlen :: "cst \<Rightarrow> nat" where
  "rootlen cs = (if tlim cs = [] then length (trail cs) else nat (tlim cs ! 0))"

definition true_lit :: "cst \<Rightarrow> lit \<Rightarrow> bool" where
  "true_lit cs l \<longleftrightarrow> l \<in> set (trail cs)"

definition false_lit :: "cst \<Rightarrow> lit \<Rightarrow> bool" where
  "false_lit cs l \<longleftrightarrow> lit_neg l \<in> set (trail cs)"

section \<open>The abstraction (INVARIANTS.md 2.2)\<close>

definition \<alpha> :: "cst \<Rightarrow> astate" where
  "\<alpha> cs = \<lparr>orig = map (clits cs) (cls cs), learnt = map (clits cs) (lrn cs),
           root = take (rootlen cs) (trail cs), trl = trail cs\<rparr>"

definition AINV :: "formula \<Rightarrow> cst \<Rightarrow> bool" where
  "AINV F0 cs \<longleftrightarrow> ainv F0 (ok cs) (\<alpha> cs)"

text \<open>The derivation base of conflict analysis (L-G): database clauses and
  the root trail as unit clauses.\<close>
definition G :: "cst \<Rightarrow> formula" where
  "G cs = base (\<alpha> cs)"

section \<open>The invariant \<open>solver_wf\<close> (INVARIANTS.md 2.3)\<close>

text \<open>W0: sizes and ranges.\<close>
definition W0 :: "cst \<Rightarrow> bool" where
  "W0 cs \<longleftrightarrow>
     \<not> failed cs \<and> nv cs < (ms_int_max - 1) div 2 \<and>
     length (ass cs) = nv cs \<and> length (pol cs) = nv cs \<and> length (dec cs) = nv cs \<and>
     length (seen cs) = nv cs \<and> length (lvl cs) = nv cs \<and> length (rsn cs) = nv cs \<and>
     length (act cs) = nv cs \<and> length (hix cs) = nv cs \<and>
     length (wl cs) = 2 * nv cs \<and> nv cs \<le> tcap cs \<and>
     (\<forall>v<nv cs. ass cs ! v \<in> {0, 1, 2}) \<and> (\<forall>v<nv cs. dec cs ! v \<in> {0, 1}) \<and>
     dl cs \<le> ms_int_max - 1 \<and> (\<forall>x\<in>set (dirties cs). 0 \<le> x \<and> x < 2 * int (nv cs))"

text \<open>W1: trail and assignment agree.\<close>
definition W1 :: "cst \<Rightarrow> bool" where
  "W1 cs \<longleftrightarrow>
     trail_consistent (trail cs) \<and> (\<forall>l\<in>set (trail cs). valid_lit (nv cs) l) \<and>
     (\<forall>l\<in>set (trail cs). ass cs ! lit_var l = (if lit_sign l then 1 else 0)) \<and>
     (\<forall>v<nv cs. ass cs ! v \<noteq> 2 \<longrightarrow> v \<in> lit_var ` set (trail cs))"

text \<open>W2: decision levels. (Stated with the exact \<open>int\<close> value of
  \<open>levels\<close>, see the deviation note in INVARIANTS.md.)\<close>
definition W2 :: "cst \<Rightarrow> bool" where
  "W2 cs \<longleftrightarrow>
     sorted (map nat (tlim cs)) \<and>
     (\<forall>k<dl cs. 0 \<le> tlim cs ! k \<and> nat (tlim cs ! k) \<le> length (trail cs)) \<and>
     (\<forall>i<length (trail cs). lvl cs ! lit_var (trail cs ! i) = int (level_at cs i))"

text \<open>W3: propagation queue.\<close>
definition W3 :: "cst \<Rightarrow> bool" where
  "W3 cs \<longleftrightarrow> tlast cs \<le> qh cs \<and> qh cs \<le> length (trail cs)"

text \<open>W4: reasons (the implication graph).\<close>
definition W4 :: "cst \<Rightarrow> bool" where
  "W4 cs \<longleftrightarrow>
     (\<forall>i<length (trail cs).
        (rsn cs ! lit_var (trail cs ! i) \<noteq> cref_undef \<longrightarrow>
           alive (ar cs) (rsn cs ! lit_var (trail cs ! i)) \<and>
           rsn cs ! lit_var (trail cs ! i) \<in> db_refs cs \<and>
           clits cs (rsn cs ! lit_var (trail cs ! i)) ! 0 = trail cs ! i \<and>
           (\<forall>l'\<in>set (tl (clits cs (rsn cs ! lit_var (trail cs ! i)))).
              lit_neg l' \<in> set (take i (trail cs)))) \<and>
        (rsn cs ! lit_var (trail cs ! i) = cref_undef \<and> 0 < lv cs (lit_var (trail cs ! i)) \<longrightarrow>
           i = nat (tlim cs ! (lv cs (lit_var (trail cs ! i)) - 1))))"

text \<open>W5: clause database.\<close>
definition W5 :: "cst \<Rightarrow> bool" where
  "W5 cs \<longleftrightarrow>
     arena_wf (ar cs) \<and> \<not> a_xfield (ar cs) \<and> (\<forall>s\<in>set (a_slots (ar cs)). \<not> s_reloced s) \<and>
     distinct (cls cs @ lrn cs) \<and> {r. alive (ar cs) r} = db_refs cs \<and>
     (\<forall>r\<in>set (cls cs). \<not> c_learnt (cl cs r)) \<and> (\<forall>r\<in>set (lrn cs). c_learnt (cl cs r)) \<and>
     (\<forall>r\<in>db_refs cs. 2 \<le> length (clits cs r) \<and> distinct (map lit_var (clits cs r)) \<and>
                     (\<forall>l\<in>set (clits cs r). valid_lit (nv cs) l) \<and> c_mark (cl cs r) = 0) \<and>
     (\<forall>s\<in>set (a_slots (ar cs)). s_freed s \<longleftrightarrow> c_mark (s_cl s) = 1)"

text \<open>W6: watch-list structure (lazy deletion state).\<close>
definition W6 :: "cst \<Rightarrow> bool" where
  "W6 cs \<longleftrightarrow>
     (\<forall>x<2 * nv cs. \<forall>w\<in>set (fst (wl cs ! x)).
        wref w \<in> arefs (ar cs) \<and> valid_lit (nv cs) (wblk w) \<and>
        (alive (ar cs) (wref w) \<longrightarrow>
           int x \<in> {lit_neg (clits cs (wref w) ! 0), lit_neg (clits cs (wref w) ! 1)} \<and>
           wblk w \<in> set (clits cs (wref w))) \<and>
        (\<not> alive (ar cs) (wref w) \<longrightarrow> snd (wl cs ! x))) \<and>
     (\<forall>r\<in>db_refs cs. \<forall>k<2.
        count_list (map wref (fst (wl cs ! nat (lit_neg (clits cs r ! k))))) r = 1) \<and>
     (\<forall>x<2 * nv cs. snd (wl cs ! x) \<longrightarrow> int x \<in> set (dirties cs))"

text \<open>W7: two-watched-literal invariant for the propagated prefix \<open>Q\<close>.\<close>
definition wl_inv :: "nat \<Rightarrow> cst \<Rightarrow> bool" where
  "wl_inv Q cs \<longleftrightarrow>
     (\<forall>r\<in>db_refs cs. \<forall>k<2.
        lit_neg (clits cs r ! k) \<in> set (take Q (trail cs)) \<longrightarrow>
        (\<exists>K\<in>set (clits cs r). K \<in> set (trail cs) \<and>
                              lv cs (lit_var K) \<le> lv cs (lit_var (clits cs r ! k))))"

definition W7 :: "cst \<Rightarrow> bool" where
  "W7 cs \<longleftrightarrow> (ok cs \<longrightarrow> wl_inv (qh cs) cs)"

text \<open>W8: heap coverage (lazy).\<close>
definition W8 :: "cst \<Rightarrow> bool" where
  "W8 cs \<longleftrightarrow>
     length (hix cs) = nv cs \<and> heap_keys_ok (hp cs) (hix cs) \<and>
     (\<forall>v<nv cs. ass cs ! v = 2 \<and> dec cs ! v = 1 \<longrightarrow> int v \<in> set (hp cs))"

text \<open>W9: seen marks are clear between analyses.\<close>
definition W9 :: "cst \<Rightarrow> bool" where
  "W9 cs \<longleftrightarrow> seen cs = replicate (nv cs) 0"

text \<open>W10: counters.\<close>
definition W10 :: "cst \<Rightarrow> bool" where
  "W10 cs \<longleftrightarrow>
     dec_vars (ctr cs) = of_nat (card {v. v < nv cs \<and> dec cs ! v = 1}) \<and>
     clauses_literals (ctr cs) = of_nat (\<Sum>r\<in>set (cls cs). length (clits cs r)) \<and>
     learnts_literals (ctr cs) = of_nat (\<Sum>r\<in>set (lrn cs). length (clits cs r))"

text \<open>W11: hooks (core-only configuration). The self-reference of the order
  heap (\<open>less = solver_var_order\<close>, \<open>context = p\<close>) is a heap-level fact and
  belongs to \<open>solver_rep\<close>.\<close>
definition W11 :: "cst \<Rightarrow> bool" where
  "W11 cs \<longleftrightarrow> int_hook (hooks cs) \<in> {IH_Null, IH_External} \<and> coll_hook (hooks cs) = 0"

definition solver_wf :: "cst \<Rightarrow> bool" where
  "solver_wf cs \<longleftrightarrow>
     W0 cs \<and> W1 cs \<and> W2 cs \<and> W3 cs \<and> W4 cs \<and> W5 cs \<and>
     W6 cs \<and> W7 cs \<and> W8 cs \<and> W9 cs \<and> W10 cs \<and> W11 cs"

lemma solver_wfD:
  assumes "solver_wf cs"
  shows "W0 cs" "W1 cs" "W2 cs" "W3 cs" "W4 cs" "W5 cs"
        "W6 cs" "W7 cs" "W8 cs" "W9 cs" "W10 cs" "W11 cs"
  using assms by (simp_all add: solver_wf_def)

section \<open>Variants used by contracts (INVARIANTS.md 2.3)\<close>

text \<open>Assumption tracking in the search loop: decisions of the first
  \<open>|asm|\<close> levels are the assumptions, and the assumptions of the levels
  opened so far are true.\<close>
definition ASM :: "cst \<Rightarrow> bool" where
  "ASM cs \<longleftrightarrow>
     (\<forall>i<length (trail cs).
        rsn cs ! lit_var (trail cs ! i) = cref_undef \<and> 0 < lv cs (lit_var (trail cs ! i)) \<and>
        lv cs (lit_var (trail cs ! i)) \<le> length (asm cs) \<longrightarrow>
        trail cs ! i = asm cs ! (lv cs (lit_var (trail cs ! i)) - 1)) \<and>
     (\<forall>k<min (dl cs) (length (asm cs)).
        asm cs ! k \<in> set (trail cs) \<and> lv cs (lit_var (asm cs ! k)) \<le> k + 1)"

text \<open>Configuration condition for SAT totality (finding A4): every variable
  of every original clause is a decision variable.\<close>
definition DC :: "cst \<Rightarrow> bool" where
  "DC cs \<longleftrightarrow> (\<forall>r\<in>set (cls cs). \<forall>l\<in>set (clits cs r). dec cs ! lit_var l = 1)"

text \<open>\<open>ms_solver_locked\<close>: the clause is the reason of its first literal,
  which is true.\<close>
definition locked :: "cst \<Rightarrow> 32 word \<Rightarrow> bool" where
  "locked cs r \<longleftrightarrow> true_lit cs (clits cs r ! 0) \<and> rsn cs ! lit_var (clits cs r ! 0) = r"

text \<open>A variable is closed w.r.t. a set \<open>S\<close> of marked variables (clause
  minimisation): it has a reason all of whose other literals are at level 0
  or marked.\<close>
definition closed :: "cst \<Rightarrow> var set \<Rightarrow> var \<Rightarrow> bool" where
  "closed cs S v \<longleftrightarrow>
     rsn cs ! v \<noteq> cref_undef \<and>
     (\<forall>l\<in>set (tl (clits cs (rsn cs ! v))). lv cs (lit_var l) = 0 \<or> lit_var l \<in> S)"

end
