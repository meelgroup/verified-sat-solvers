Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Import skylabs.lang.cpp.parser.

#[local] Definition n326 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tchar) :: nil)).
#[local] Definition t20 : type := (Tnamed n326).
#[local] Definition n334 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tint) :: nil)).
#[local] Definition t28 : type := (Tnamed n334).
#[local] Definition n336 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")))) :: nil)).
#[local] Definition t30 : type := (Tnamed n336).
#[local] Definition n338 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tuint) :: nil)).
#[local] Definition t32 : type := (Tnamed n338).
#[local] Definition n340 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause"))))) :: nil)).
#[local] Definition t34 : type := (Tnamed n340).
#[local] Definition n346 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tschar) :: nil)).
#[local] Definition t40 : type := (Tnamed n346).
#[local] Definition n354 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tulonglong) :: nil)).
#[local] Definition t48 : type := (Tnamed n354).
#[local] Definition n362 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tlonglong) :: nil)).
#[local] Definition t56 : type := (Tnamed n362).
#[local] Definition n370 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "External")) (Nid "WitnessEntry")))) :: nil)).
#[local] Definition t64 : type := (Tnamed n370).
#[local] Definition n376 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Tracer"))))) :: nil)).
#[local] Definition t70 : type := (Tnamed n376).
#[local] Definition n378 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "FileTracer"))))) :: nil)).
#[local] Definition t72 : type := (Tnamed n378).
#[local] Definition n388 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: nil)))) :: nil)))) :: nil)).
#[local] Definition t82 : type := (Tnamed n388).
#[local] Definition n390 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tdouble) :: nil)).
#[local] Definition t84 : type := (Tnamed n390).
#[local] Definition n392 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Var")))) :: nil)).
#[local] Definition t86 : type := (Tnamed n392).
#[local] Definition n394 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Flags")))) :: nil)).
#[local] Definition t88 : type := (Tnamed n394).
#[local] Definition n396 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause"))))) :: (Atype t34) :: nil)))) :: nil)).
#[local] Definition t90 : type := (Tnamed n396).
#[local] Definition n398 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")))) :: (Atype t30) :: nil)))) :: nil)).
#[local] Definition t92 : type := (Tnamed n398).
#[local] Definition n400 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")))) :: nil)))) :: nil)).
#[local] Definition t94 : type := (Tnamed n400).
#[local] Definition n402 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Level")))) :: nil)).
#[local] Definition t96 : type := (Tnamed n402).
#[local] Definition n404 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "StatTracer"))))) :: nil)).
#[local] Definition t98 : type := (Tnamed n404).
#[local] Definition n424 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")).
#[local] Definition t118 : type := (Tnamed n424).
#[local] Definition n429 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t124 : type := (Tnamed n429).
#[local] Definition t125 : type := (Tptr t124).
#[local] Definition n441 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tint) :: (Atype t28) :: nil)).
#[local] Definition t139 : type := (Tnamed n441).
#[local] Definition t161 : type := (Tptr Tschar).
#[local] Definition n557 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "External")) (Nid "WitnessEntry")).
#[local] Definition t276 : type := (Tnamed n557).
#[local] Definition n565 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "pair")) ((Atype (Qconst Tulonglong)) :: (Atype t139) :: nil)).
#[local] Definition t285 : type := (Tnamed n565).
#[local] Definition n575 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "hash")) ((Atype Tulonglong) :: nil)).
#[local] Definition t297 : type := (Tnamed n575).
#[local] Definition n578 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "equal_to")) ((Atype Tulonglong) :: nil)).
#[local] Definition t300 : type := (Tnamed n578).
#[local] Definition n611 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Tracer")).
#[local] Definition t336 : type := (Tnamed n611).
#[local] Definition t337 : type := (Tptr t336).
#[local] Definition n621 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "FileTracer")).
#[local] Definition t348 : type := (Tnamed n621).
#[local] Definition t349 : type := (Tptr t348).
#[local] Definition n652 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: nil)).
#[local] Definition t385 : type := (Tnamed n652).
#[local] Definition n655 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: (Atype t385) :: nil)).
#[local] Definition t388 : type := (Tnamed n655).
#[local] Definition n661 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)).
#[local] Definition t395 : type := (Tnamed n661).
#[local] Definition n671 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Var")).
#[local] Definition t407 : type := (Tnamed n671).
#[local] Definition n676 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Flags")).
#[local] Definition t413 : type := (Tnamed n676).
#[local] Definition n681 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t125) :: (Atype t34) :: nil)).
#[local] Definition t419 : type := (Tnamed n681).
#[local] Definition n687 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t118) :: (Atype t30) :: nil)).
#[local] Definition t426 : type := (Tnamed n687).
#[local] Definition n695 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")))) :: nil)).
#[local] Definition t435 : type := (Tnamed n695).
#[local] Definition n701 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Level")).
#[local] Definition t442 : type := (Tnamed n701).
#[local] Definition n706 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "StatTracer")).
#[local] Definition t448 : type := (Tnamed n706).
#[local] Definition t449 : type := (Tptr t448).
#[local] Definition n714 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "pair")) ((Atype (Qconst (Tptr (Qconst t124)))) :: (Atype t125) :: nil)).
#[local] Definition t458 : type := (Tnamed n714).
#[local] Definition n726 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "hash")) ((Atype (Tptr (Qconst t124))) :: nil)).
#[local] Definition t472 : type := (Tnamed n726).
#[local] Definition t474 : type := (Tptr (Qconst t124)).
#[local] Definition n729 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "equal_to")) ((Atype t474) :: nil)).
#[local] Definition t476 : type := (Tnamed n729).
#[local] Definition t973 : type := (Tptr (Tnamed (Nglobal (Nid "__sFILE")))).
#[local] Definition n2380 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tuint) :: (Atype t32) :: nil)).
#[local] Definition t1049 : type := (Tnamed n2380).
#[local] Definition n2387 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tschar) :: (Atype t40) :: nil)).
#[local] Definition t1060 : type := (Tnamed n2387).
#[local] Definition n2416 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t337) :: (Atype t70) :: nil)).
#[local] Definition t1109 : type := (Tnamed n2416).
#[local] Definition n2418 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t349) :: (Atype t72) :: nil)).
#[local] Definition t1112 : type := (Tnamed n2418).
#[local] Definition n2420 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tulonglong) :: (Atype t48) :: nil)).
#[local] Definition t1115 : type := (Tnamed n2420).
#[local] Definition n2422 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tbool) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tbool) :: nil)))) :: nil)).
#[local] Definition t1118 : type := (Tnamed n2422).
#[local] Definition n3701 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "basic_string")) ((Atype Tchar) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "char_traits")) ((Atype Tchar) :: nil)))) :: (Atype t20) :: nil)).
#[local] Definition t2125 : type := (Tarray Tint 2).
#[local] Definition n6496 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t276) :: (Atype t64) :: nil)).
#[local] Definition n7175 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t388) :: (Atype t82) :: nil)).
#[local] Definition n7251 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tdouble) :: (Atype t84) :: nil)).
#[local] Definition n7326 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t407) :: (Atype t86) :: nil)).
#[local] Definition n7401 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t413) :: (Atype t88) :: nil)).
#[local] Definition n7475 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t419) :: (Atype t90) :: nil)).
#[local] Definition n7549 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t426) :: (Atype t92) :: nil)).
#[local] Definition n7624 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t435) :: (Atype t94) :: nil)).
#[local] Definition n7698 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t442) :: (Atype t96) :: nil)).
#[local] Definition n7773 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t449) :: (Atype t98) :: nil)).
#[local] Definition t3001 : type := (Tnamed n3701).
#[local] Definition n9952 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "unordered_map")) ((Atype t474) :: (Atype t125) :: (Atype t472) :: (Atype t476) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype t458) :: nil)))) :: nil)).
#[local] Definition n10083 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "unordered_map")) ((Atype Tulonglong) :: (Atype t139) :: (Atype t297) :: (Atype t300) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype t285) :: nil)))) :: nil)).
#[local] Definition n11287 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition n11301 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Link")).
#[local] Definition t3711 : type := (Tnamed n11301).
#[local] Definition n11303 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype t3711) :: nil)).
#[local] Definition t3729 : type := (Tref Tlonglong).
#[local] Definition n11443 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "score_smaller")).
#[local] Definition t3733 : type := (Tnamed n11443).
#[local] Definition n11923 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition t3896 : type := (Tnamed n11923).
#[local] Definition t3897 : type := (Tptr t3896).
#[local] Definition n11961 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "External")).
#[local] Definition n11968 : name := (Nscoped n11961 (Nfunction function_qualifiers.N "check_solution_on_learned_unit_clause" (Tint :: nil))).
#[local] Definition n12156 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Options")).
#[local] Definition t4009 : type := (Tref (Qconst t395)).
#[local] Definition n12205 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Proof")) (Nfunction function_qualifiers.N "add_derived_unit_clause" (Tlonglong :: Tint :: t4009 :: nil))).
#[local] Definition n12303 : name := (Nglobal (Nid "citten")).
#[local] Definition n12342 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "IncrementalKernel")).
#[local] Definition n12360 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t4053 : type := (Tnamed n12360).
#[local] Definition t4054 : type := (Tptr t4053).
#[local] Definition n12369 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "mark_fixed" (Tint :: nil))).
#[local] Definition n55937 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Arena")).
#[local] Definition t31914 : type := (Tnamed n55937).
#[local] Definition n55958 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Averages")).
#[local] Definition t31946 : type := (Tnamed n55958).
#[local] Definition n56087 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "heap")) ((Atype t3733) :: nil)).
#[local] Definition n56122 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "External")).
#[local] Definition n56442 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "ExtToInt")).
#[local] Definition t32307 : type := (Tnamed n56442).
#[local] Definition n56456 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Range")).
#[local] Definition t32329 : type := (Tnamed n56456).
#[local] Definition n56487 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Sange")).
#[local] Definition t32340 : type := (Tnamed n56487).
#[local] Definition n56505 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Terminator")).
#[local] Definition t32343 : type := (Tnamed n56505).
#[local] Definition t32344 : type := (Tptr t32343).
#[local] Definition n56506 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Learner")).
#[local] Definition t32345 : type := (Tnamed n56506).
#[local] Definition t32346 : type := (Tptr t32345).
#[local] Definition n56507 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "FixedAssignmentListener")).
#[local] Definition t32347 : type := (Tnamed n56507).
#[local] Definition t32348 : type := (Tptr t32347).
#[local] Definition n56508 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "ExternalPropagator")).
#[local] Definition t32349 : type := (Tnamed n56508).
#[local] Definition t32350 : type := (Tptr t32349).
#[local] Definition n56538 : name := (Nscoped n11961 (Nfunction function_qualifiers.N "check_learned_unit_clause" (Tint :: nil))).
#[local] Definition n56660 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Format")).
#[local] Definition t32395 : type := (Tnamed n56660).
#[local] Definition n56725 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Limit")).
#[local] Definition t32467 : type := (Tnamed n56725).
#[local] Definition n56738 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Delay")).
#[local] Definition t32482 : type := (Tnamed n56738).
#[local] Definition n56757 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Last")).
#[local] Definition t32558 : type := (Tnamed n56757).
#[local] Definition n56833 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Inc")).
#[local] Definition t32564 : type := (Tnamed n56833).
#[local] Definition t32612 : type := (Tnamed n12156).
#[local] Definition n56894 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Phases")).
#[local] Definition t32634 : type := (Tnamed n56894).
#[local] Definition n56907 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Proof")).
#[local] Definition t32650 : type := (Tnamed n56907).
#[local] Definition n56916 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Queue")).
#[local] Definition t32658 : type := (Tnamed n56916).
#[local] Definition n56958 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Reap")).
#[local] Definition t32695 : type := (Tnamed n56958).
#[local] Definition n56966 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Reluctant")).
#[local] Definition t32701 : type := (Tnamed n56966).
#[local] Definition n57034 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Stats")).
#[local] Definition t32745 : type := (Tnamed n57034).
#[local] Definition n57152 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition t32847 : type := (Tnamed n12303).
#[local] Definition t32848 : type := (Tptr t32847).
#[local] Definition t32849 : type := (Tnamed n12342).
#[local] Definition t32850 : type := (Tptr t32849).
#[local] Definition t32851 : type := (Tarray t32482 2).
#[local] Definition t32852 : type := (Tptr t32650).
#[local] Definition t32853 : type := (Tnamed n57152).
#[local] Definition t32854 : type := (Tptr t32853).
#[local] Definition n57153 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "External")).
#[local] Definition t32855 : type := (Tnamed n57153).
#[local] Definition t32856 : type := (Tptr t32855).
#[local] Definition n57165 : name := (Nscoped n57152 (Nfunction function_qualifiers.Nc "vlit" (Tint :: nil))).
#[local] Definition n57170 : name := (Nscoped n57152 (Nfunction function_qualifiers.N "unit_clauses" (Tint :: nil))).
#[local] Definition n57238 : name := (Nscoped n57152 (Nfunction function_qualifiers.N "learn_unit_clause" (Tint :: nil))).
#[local] Definition t32906 : type := (Tnamed n11287).
#[local] Definition t32907 : type := (Tptr t32906).
#[local] Open Scope pstring_scope.

cpp.prog source
  abi (abi.mkT int_rank.Ilong Signed Signed Little lang_version.Cpp17)
  defns
    (Dstruct (* CaDiCaL::External *) n11961
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "internal") t3897 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "max_var") Tint false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "vsize") Tulong false None
              (Build_LayoutInfo 128)) ::
            (mkMember (field_name.Id "vals") t1118 false None
              (Build_LayoutInfo 192)) ::
            (mkMember (field_name.Id "e2i") t32307 false None
              (Build_LayoutInfo 384)) ::
            (mkMember (field_name.Id "assumptions") t139 false None
              (Build_LayoutInfo 1024)) ::
            (mkMember (field_name.Id "constraint") t139 false None
              (Build_LayoutInfo 1216)) ::
            (mkMember (field_name.Id "ext_units") t395 false None
              (Build_LayoutInfo 1408)) ::
            (mkMember (field_name.Id "ext_flags") t1118 false None
              (Build_LayoutInfo 1600)) ::
            (mkMember (field_name.Id "eclause") t139 false None
              (Build_LayoutInfo 1792)) ::
            (mkMember (field_name.Id "extended") Tbool false None
              (Build_LayoutInfo 1984)) ::
            (mkMember (field_name.Id "concluded") Tbool false None
              (Build_LayoutInfo 1992)) ::
            (mkMember (field_name.Id "fragmented_clause_data") Tulong false
              (Some
                (Ecast (Cintegral Tulong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2048)) ::
            (mkMember (field_name.Id "clause_data") t139 false None
              (Build_LayoutInfo 2112)) ::
            (mkMember (field_name.Id "witness_data") (Tnamed n6496) false None
              (Build_LayoutInfo 2304)) ::
            (mkMember (field_name.Id "witness") t1118 false None
              (Build_LayoutInfo 2496)) ::
            (mkMember (field_name.Id "tainted") t1118 false None
              (Build_LayoutInfo 2688)) ::
            (mkMember (field_name.Id "ervars") t1118 false None
              (Build_LayoutInfo 2880)) ::
            (mkMember (field_name.Id "frozentab") t1049 false None
              (Build_LayoutInfo 3072)) ::
            (mkMember (field_name.Id "terminator") t32344 false None
              (Build_LayoutInfo 3264)) ::
            (mkMember (field_name.Id "learner") t32346 false None
              (Build_LayoutInfo 3328)) ::
            (mkMember (field_name.Id "fixed_listener") t32348 false None
              (Build_LayoutInfo 3392)) ::
            (mkMember (field_name.Id "propagator") t32350 false None
              (Build_LayoutInfo 3456)) ::
            (mkMember (field_name.Id "trace_api_file") t973 false None
              (Build_LayoutInfo 3520)) ::
            (mkMember (field_name.Id "is_observed") t1118 false None
              (Build_LayoutInfo 3584)) ::
            (mkMember (field_name.Id "forgettable_original") (Tnamed n10083) false None
              (Build_LayoutInfo 3776)) ::
            (mkMember (field_name.Id "solution") t161 false None
              (Build_LayoutInfo 4096)) ::
            (mkMember (field_name.Id "solution_size") Tint false None
              (Build_LayoutInfo 4160)) ::
            (mkMember (field_name.Id "original") t139 false None
              (Build_LayoutInfo 4224)) ::
            (mkMember (field_name.Id "checkfrozen") Tbool false None
              (Build_LayoutInfo 4416)) ::
            (mkMember (field_name.Id "moltentab") t1118 false None
              (Build_LayoutInfo 4480)) ::
            (mkMember (field_name.Id "vars") (Qconst t32329) false None
              (Build_LayoutInfo 4672)) :: nil) (nil) (nil) (Nscoped n11961 Ndtor) false None
          Unspecified 592 8)))
    (Dmethod (* CaDiCaL::External::check_learned_unit_clause(int) *) n56538 false
      (Build_Method Tvoid n11961 QM (("unit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Ecast Cptr2bool
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n56122))) (Field (field_name.Id "solution") false t161))))
                  (Sexpr
                    (Emember_call true
                      (inl (n11968, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis (Tptr (Tnamed n56122))) (
                        (Ecast Cl2r (Evar "unit" Tint)) :: nil))) Sskip) :: nil))))))
    (Dstruct (* CaDiCaL::Internal *) n57152
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "mode") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "tier1") t2125 false
              (Some
                (Einitlist ((Eint 2%Z Tint) :: (Eint 2%Z Tint) :: nil) None t2125))
              (Build_LayoutInfo 32)) ::
            (mkMember (field_name.Id "tier2") t2125 false
              (Some
                (Einitlist ((Eint 6%Z Tint) :: (Eint 6%Z Tint) :: nil) None t2125))
              (Build_LayoutInfo 96)) ::
            (mkMember (field_name.Id "unsat") Tbool false None
              (Build_LayoutInfo 160)) ::
            (mkMember (field_name.Id "iterating") Tbool false None
              (Build_LayoutInfo 168)) ::
            (mkMember (field_name.Id "localsearching") Tbool false None
              (Build_LayoutInfo 176)) ::
            (mkMember (field_name.Id "lookingahead") Tbool false None
              (Build_LayoutInfo 184)) ::
            (mkMember (field_name.Id "preprocessing") Tbool false None
              (Build_LayoutInfo 192)) ::
            (mkMember (field_name.Id "protected_reasons") Tbool false None
              (Build_LayoutInfo 200)) ::
            (mkMember (field_name.Id "force_saved_phase") Tbool false None
              (Build_LayoutInfo 208)) ::
            (mkMember (field_name.Id "searching_lucky_phases") Tbool false None
              (Build_LayoutInfo 216)) ::
            (mkMember (field_name.Id "stable") Tbool false None
              (Build_LayoutInfo 224)) ::
            (mkMember (field_name.Id "reported") Tbool false None
              (Build_LayoutInfo 232)) ::
            (mkMember (field_name.Id "external_prop") Tbool false None
              (Build_LayoutInfo 240)) ::
            (mkMember (field_name.Id "did_external_prop") Tbool false None
              (Build_LayoutInfo 248)) ::
            (mkMember (field_name.Id "external_prop_is_lazy") Tbool false None
              (Build_LayoutInfo 256)) ::
            (mkMember (field_name.Id "forced_backt_allowed") Tbool false None
              (Build_LayoutInfo 264)) ::
            (mkMember (field_name.Id "private_steps") Tbool false None
              (Build_LayoutInfo 272)) ::
            (mkMember (field_name.Id "notification_trail") t139 false None
              (Build_LayoutInfo 320)) ::
            (mkMember (field_name.Id "notify_model_trail") t139 false None
              (Build_LayoutInfo 512)) ::
            (mkMember (field_name.Id "tmp_elits") t139 false None
              (Build_LayoutInfo 704)) ::
            (mkMember (field_name.Id "tmp_eclause") t139 false None
              (Build_LayoutInfo 896)) ::
            (mkMember (field_name.Id "tmp_clause") t139 false None
              (Build_LayoutInfo 1088)) ::
            (mkMember (field_name.Id "tmp_original") t139 false None
              (Build_LayoutInfo 1280)) ::
            (mkMember (field_name.Id "tmp_lrat_chain") t395 false None
              (Build_LayoutInfo 1472)) ::
            (mkMember (field_name.Id "out_of_order_level") Tint false None
              (Build_LayoutInfo 1664)) ::
            (mkMember (field_name.Id "out_of_order_trail") Tint false None
              (Build_LayoutInfo 1696)) ::
            (mkMember (field_name.Id "rephased") Tchar false None
              (Build_LayoutInfo 1728)) ::
            (mkMember (field_name.Id "reluctant") t32701 false None
              (Build_LayoutInfo 1792)) ::
            (mkMember (field_name.Id "vsize") Tulong false None
              (Build_LayoutInfo 2176)) ::
            (mkMember (field_name.Id "max_var") Tint false None
              (Build_LayoutInfo 2240)) ::
            (mkMember (field_name.Id "clause_id") Tlonglong false None
              (Build_LayoutInfo 2304)) ::
            (mkMember (field_name.Id "original_id") Tlonglong false None
              (Build_LayoutInfo 2368)) ::
            (mkMember (field_name.Id "reserved_ids") Tlonglong false None
              (Build_LayoutInfo 2432)) ::
            (mkMember (field_name.Id "conflict_id") Tlonglong false None
              (Build_LayoutInfo 2496)) ::
            (mkMember (field_name.Id "saved_decisions") Tlonglong false None
              (Build_LayoutInfo 2560)) ::
            (mkMember (field_name.Id "concluded") Tbool false None
              (Build_LayoutInfo 2624)) ::
            (mkMember (field_name.Id "conclusion") t395 false None
              (Build_LayoutInfo 2688)) ::
            (mkMember (field_name.Id "unit_clause_idx") t395 false None
              (Build_LayoutInfo 2880)) ::
            (mkMember (field_name.Id "lrat_chain") t395 false None
              (Build_LayoutInfo 3072)) ::
            (mkMember (field_name.Id "mini_chain") t395 false None
              (Build_LayoutInfo 3264)) ::
            (mkMember (field_name.Id "minimize_chain") t395 false None
              (Build_LayoutInfo 3456)) ::
            (mkMember (field_name.Id "unit_chain") t395 false None
              (Build_LayoutInfo 3648)) ::
            (mkMember (field_name.Id "inst_chain") t419 false None
              (Build_LayoutInfo 3840)) ::
            (mkMember (field_name.Id "probehbr_chains") (Tnamed n7175) false None
              (Build_LayoutInfo 4032)) ::
            (mkMember (field_name.Id "lrat") Tbool false None
              (Build_LayoutInfo 4224)) ::
            (mkMember (field_name.Id "frat") Tbool false None
              (Build_LayoutInfo 4232)) ::
            (mkMember (field_name.Id "new_binary_since_dedup") Tbool false None
              (Build_LayoutInfo 4240)) ::
            (mkMember (field_name.Id "level") Tint false None
              (Build_LayoutInfo 4256)) ::
            (mkMember (field_name.Id "phases") t32634 false None
              (Build_LayoutInfo 4288)) ::
            (mkMember (field_name.Id "vals") t161 false None
              (Build_LayoutInfo 5248)) ::
            (mkMember (field_name.Id "marks") t1060 false None
              (Build_LayoutInfo 5312)) ::
            (mkMember (field_name.Id "frozentab") t1049 false None
              (Build_LayoutInfo 5504)) ::
            (mkMember (field_name.Id "i2e") t139 false None
              (Build_LayoutInfo 5696)) ::
            (mkMember (field_name.Id "relevanttab") t1049 false None
              (Build_LayoutInfo 5888)) ::
            (mkMember (field_name.Id "queue") t32658 false None
              (Build_LayoutInfo 6080)) ::
            (mkMember (field_name.Id "links") (Tnamed n11303) false None
              (Build_LayoutInfo 6272)) ::
            (mkMember (field_name.Id "score_inc") Tdouble false None
              (Build_LayoutInfo 6464)) ::
            (mkMember (field_name.Id "scores") (Tnamed n56087) false None
              (Build_LayoutInfo 6528)) ::
            (mkMember (field_name.Id "stab") (Tnamed n7251) false None
              (Build_LayoutInfo 6976)) ::
            (mkMember (field_name.Id "vtab") (Tnamed n7326) false None
              (Build_LayoutInfo 7168)) ::
            (mkMember (field_name.Id "parents") t139 false None
              (Build_LayoutInfo 7360)) ::
            (mkMember (field_name.Id "ftab") (Tnamed n7401) false None
              (Build_LayoutInfo 7552)) ::
            (mkMember (field_name.Id "btab") t395 false None
              (Build_LayoutInfo 7744)) ::
            (mkMember (field_name.Id "gtab") t395 false None
              (Build_LayoutInfo 7936)) ::
            (mkMember (field_name.Id "otab") (Tnamed n7475) false None
              (Build_LayoutInfo 8128)) ::
            (mkMember (field_name.Id "ptab") t139 false None
              (Build_LayoutInfo 8320)) ::
            (mkMember (field_name.Id "ntab") t1115 false None
              (Build_LayoutInfo 8512)) ::
            (mkMember (field_name.Id "big") (Tnamed n7549) false None
              (Build_LayoutInfo 8704)) ::
            (mkMember (field_name.Id "wtab") (Tnamed n7624) false None
              (Build_LayoutInfo 8896)) ::
            (mkMember (field_name.Id "conflict") t4054 false None
              (Build_LayoutInfo 9088)) ::
            (mkMember (field_name.Id "ignore") t4054 false None
              (Build_LayoutInfo 9152)) ::
            (mkMember (field_name.Id "dummy_binary") t4054 false None
              (Build_LayoutInfo 9216)) ::
            (mkMember (field_name.Id "external_reason") t4054 false None
              (Build_LayoutInfo 9280)) ::
            (mkMember (field_name.Id "newest_clause") t4054 false None
              (Build_LayoutInfo 9344)) ::
            (mkMember (field_name.Id "force_no_backtrack") Tbool false None
              (Build_LayoutInfo 9408)) ::
            (mkMember (field_name.Id "from_propagator") Tbool false None
              (Build_LayoutInfo 9416)) ::
            (mkMember (field_name.Id "ext_clause_forgettable") Tbool false None
              (Build_LayoutInfo 9424)) ::
            (mkMember (field_name.Id "unsat_constraint") Tbool false None
              (Build_LayoutInfo 9432)) ::
            (mkMember (field_name.Id "marked_failed") Tbool false None
              (Build_LayoutInfo 9440)) ::
            (mkMember (field_name.Id "sweep_incomplete") Tbool false None
              (Build_LayoutInfo 9448)) ::
            (mkMember (field_name.Id "earliest_changed_val") Tint false None
              (Build_LayoutInfo 9472)) ::
            (mkMember (field_name.Id "notified") Tulong false None
              (Build_LayoutInfo 9536)) ::
            (mkMember (field_name.Id "notified_level") Tint false None
              (Build_LayoutInfo 9600)) ::
            (mkMember (field_name.Id "probe_reason") t4054 false None
              (Build_LayoutInfo 9664)) ::
            (mkMember (field_name.Id "propagated") Tulong false None
              (Build_LayoutInfo 9728)) ::
            (mkMember (field_name.Id "propagated2") Tulong false None
              (Build_LayoutInfo 9792)) ::
            (mkMember (field_name.Id "propergated") Tulong false None
              (Build_LayoutInfo 9856)) ::
            (mkMember (field_name.Id "best_assigned") Tulong false None
              (Build_LayoutInfo 9920)) ::
            (mkMember (field_name.Id "target_assigned") Tulong false None
              (Build_LayoutInfo 9984)) ::
            (mkMember (field_name.Id "no_conflict_until") Tulong false None
              (Build_LayoutInfo 10048)) ::
            (mkMember (field_name.Id "trail") t139 false None
              (Build_LayoutInfo 10112)) ::
            (mkMember (field_name.Id "clause") t139 false None
              (Build_LayoutInfo 10304)) ::
            (mkMember (field_name.Id "assumptions") t139 false None
              (Build_LayoutInfo 10496)) ::
            (mkMember (field_name.Id "constraint") t139 false None
              (Build_LayoutInfo 10688)) ::
            (mkMember (field_name.Id "original") t139 false None
              (Build_LayoutInfo 10880)) ::
            (mkMember (field_name.Id "levels") t139 false None
              (Build_LayoutInfo 11072)) ::
            (mkMember (field_name.Id "analyzed") t139 false None
              (Build_LayoutInfo 11264)) ::
            (mkMember (field_name.Id "unit_analyzed") t139 false None
              (Build_LayoutInfo 11456)) ::
            (mkMember (field_name.Id "sign_marked") t139 false None
              (Build_LayoutInfo 11648)) ::
            (mkMember (field_name.Id "minimized") t139 false None
              (Build_LayoutInfo 11840)) ::
            (mkMember (field_name.Id "shrinkable") t139 false None
              (Build_LayoutInfo 12032)) ::
            (mkMember (field_name.Id "reap") t32695 false None
              (Build_LayoutInfo 12224)) ::
            (mkMember (field_name.Id "sweep_schedule") t139 false None
              (Build_LayoutInfo 18752)) ::
            (mkMember (field_name.Id "randomized_deciding") Tulonglong false None
              (Build_LayoutInfo 18944)) ::
            (mkMember (field_name.Id "imports") t139 false None
              (Build_LayoutInfo 19008)) ::
            (mkMember (field_name.Id "citten") t32848 false None
              (Build_LayoutInfo 19200)) ::
            (mkMember (field_name.Id "verified_inc") t32850 false None
              (Build_LayoutInfo 19264)) ::
            (mkMember (field_name.Id "verified_inc_active") Tbool false None
              (Build_LayoutInfo 19328)) ::
            (mkMember (field_name.Id "verified_inc_cached_sat") Tbool false
              (Some (Ebool false))
              (Build_LayoutInfo 19336)) ::
            (mkMember (field_name.Id "verified_inc_add_signs") t1060 false None
              (Build_LayoutInfo 19392)) ::
            (mkMember (field_name.Id "num_assigned") Tulong false None
              (Build_LayoutInfo 19584)) ::
            (mkMember (field_name.Id "probes") t139 false None
              (Build_LayoutInfo 19648)) ::
            (mkMember (field_name.Id "control") (Tnamed n7698) false None
              (Build_LayoutInfo 19840)) ::
            (mkMember (field_name.Id "clauses") t419 false None
              (Build_LayoutInfo 20032)) ::
            (mkMember (field_name.Id "averages") t31946 false None
              (Build_LayoutInfo 20224)) ::
            (mkMember (field_name.Id "delay") t32851 false None
              (Build_LayoutInfo 25408)) ::
            (mkMember (field_name.Id "congruence_delay") t32482 false None
              (Build_LayoutInfo 25792)) ::
            (mkMember (field_name.Id "lim") t32467 false None
              (Build_LayoutInfo 25984)) ::
            (mkMember (field_name.Id "last") t32558 false None
              (Build_LayoutInfo 27584)) ::
            (mkMember (field_name.Id "inc") t32564 false None
              (Build_LayoutInfo 28928)) ::
            (mkMember (field_name.Id "delaying_vivify_irredundant") t32482 false None
              (Build_LayoutInfo 29376)) ::
            (mkMember (field_name.Id "delaying_sweep") t32482 false None
              (Build_LayoutInfo 29568)) ::
            (mkMember (field_name.Id "proof") t32852 false None
              (Build_LayoutInfo 29760)) ::
            (mkMember (field_name.Id "tracers") t1109 false None
              (Build_LayoutInfo 29824)) ::
            (mkMember (field_name.Id "file_tracers") t1112 false None
              (Build_LayoutInfo 30016)) ::
            (mkMember (field_name.Id "stat_tracers") (Tnamed n7773) false None
              (Build_LayoutInfo 30208)) ::
            (mkMember (field_name.Id "opts") t32612 false None
              (Build_LayoutInfo 30400)) ::
            (mkMember (field_name.Id "stats") t32745 false None
              (Build_LayoutInfo 39680)) ::
            (mkMember (field_name.Id "arena") t31914 false None
              (Build_LayoutInfo 66752)) ::
            (mkMember (field_name.Id "gc_moved") (Tnamed n9952) false None
              (Build_LayoutInfo 67584)) ::
            (mkMember (field_name.Id "error_message") t32395 false None
              (Build_LayoutInfo 67904)) ::
            (mkMember (field_name.Id "prefix") t3001 false None
              (Build_LayoutInfo 68096)) ::
            (mkMember (field_name.Id "internal") t32854 false None
              (Build_LayoutInfo 68288)) ::
            (mkMember (field_name.Id "external") t32856 false None
              (Build_LayoutInfo 68352)) ::
            (mkMember (field_name.Id "termination_forced") (Qvolatile Tbool) false None
              (Build_LayoutInfo 68416)) ::
            (mkMember (field_name.Id "vars") (Qconst t32329) false None
              (Build_LayoutInfo 68480)) ::
            (mkMember (field_name.Id "lits") (Qconst t32340) false None
              (Build_LayoutInfo 68544)) :: nil) (nil) (nil) (Nscoped n57152 Ndtor) false None
          Unspecified 8576 8)))
    (Dmethod (* CaDiCaL::Internal::learn_unit_clause(int) *) n57238 false
      (Build_Method Tvoid n57152 QM (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sexpr
                  (Emember_call true
                    (inl (n56538, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil))))
                    (Ecast Cl2r
                      (Emember true (Ethis t32907) (Field (field_name.Id "external") false t32856))) (
                      (Ecast Cl2r (Evar "lit" Tint)) :: nil))) ::
                (Sdecl (
                    (Dvar "id" Tlonglong
                      (Some
                        (Ecast Cl2r
                          (Epreinc
                            (Emember true (Ethis t32907) (Field (field_name.Id "clause_id") false Tlonglong)) Tlonglong)))) :: nil)) ::
                (Sif None None
                  (Eseqor
                    (Ecast Cl2r
                      (Emember true (Ethis t32907) (Field (field_name.Id "lrat") false Tbool)))
                    (Ecast Cl2r
                      (Emember true (Ethis t32907) (Field (field_name.Id "frat") false Tbool))))
                  (Sseq (
                      (Sdecl (
                          (Dvar "uidx" (Qconst Tuint)
                            (Some
                              (Emember_call true
                                (inl (n57165, Direct,
                                    (Tfunction type CC_C Ar_Definite Tuint (Tint :: nil))))
                                (Ecast (Cnoop (Tptr (Qconst t32906))) (Ethis t32907)) (
                                  (Ecast Cl2r (Evar "lit" Tint)) :: nil)))) :: nil)) ::
                      (Sexpr
                        (Eassign
                          (Emember_call true
                            (inl (n57170, Direct,
                                (Tfunction type CC_C Ar_Definite t3729 (Tint :: nil)))) (Ethis t32907) (
                              (Ecast (Cintegral Tint)
                                (Ecast Cl2r (Evar "uidx" (Qconst Tuint)))) :: nil))
                          (Ecast Cl2r (Evar "id" Tlonglong)) Tlonglong)) :: nil)) Sskip) ::
                (Sif None None
                  (Ecast Cptr2bool
                    (Ecast Cl2r
                      (Emember true (Ethis t32907) (Field (field_name.Id "proof") false t32852))))
                  (Sseq (
                      (Sexpr
                        (Emember_call true
                          (inl (n12205, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid (Tlonglong :: Tint :: t4009 :: nil))))
                          (Ecast Cl2r
                            (Emember true (Ethis t32907) (Field (field_name.Id "proof") false t32852))) (
                            (Ecast Cl2r (Evar "id" Tlonglong)) ::
                            (Ecast Cl2r (Evar "lit" Tint)) ::
                            (Ecast (Cnoop (Tref (Qconst t395)))
                              (Emember true (Ethis t32907) (Field (field_name.Id "lrat_chain") false t395))) :: nil))) :: nil)) Sskip) ::
                (Sexpr
                  (Emember_call true
                    (inl (n12369, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis t32907) (
                      (Ecast Cl2r (Evar "lit" Tint)) :: nil))) :: nil)))))).
