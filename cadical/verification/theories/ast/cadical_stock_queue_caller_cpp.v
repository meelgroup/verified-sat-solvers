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
#[local] Definition t396 : type := (Tptr t395).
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
#[local] Definition t1991 : type := (Tptr Tlonglong).
#[local] Definition n3701 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "basic_string")) ((Atype Tchar) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "char_traits")) ((Atype Tchar) :: nil)))) :: (Atype t20) :: nil)).
#[local] Definition t2125 : type := (Tarray Tint 2).
#[local] Definition n6152 : name := (Nscoped n2420 (Nctor nil)).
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
#[local] Definition n11287 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition n11301 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Link")).
#[local] Definition t3711 : type := (Tnamed n11301).
#[local] Definition n11303 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype t3711) :: nil)).
#[local] Definition t3717 : type := (Tptr t3711).
#[local] Definition t3719 : type := (Tref t3711).
#[local] Definition n11443 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "score_smaller")).
#[local] Definition t3733 : type := (Tnamed n11443).
#[local] Definition n12156 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Options")).
#[local] Definition n12249 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition t4024 : type := (Tnamed n12249).
#[local] Definition t4025 : type := (Tptr t4024).
#[local] Definition n12303 : name := (Nglobal (Nid "citten")).
#[local] Definition n12342 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "IncrementalKernel")).
#[local] Definition n12360 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t4053 : type := (Tnamed n12360).
#[local] Definition t4054 : type := (Tptr t4053).
#[local] Definition n42077 : name := (Nscoped n661 (Nrecord_by_field "__cap_")).
#[local] Definition t22274 : type := (Tnamed n42077).
#[local] Definition n42123 : name := (Nscoped n661 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n55937 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Arena")).
#[local] Definition t31914 : type := (Tnamed n55937).
#[local] Definition n55958 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Averages")).
#[local] Definition t31946 : type := (Tnamed n55958).
#[local] Definition t31971 : type := (Tnamed n11301).
#[local] Definition t31973 : type := (Tref t31971).
#[local] Definition n56031 : name := (Nscoped n11303 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n56087 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "heap")) ((Atype t3733) :: nil)).
#[local] Definition n56456 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Range")).
#[local] Definition t32329 : type := (Tnamed n56456).
#[local] Definition n56487 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Sange")).
#[local] Definition t32340 : type := (Tnamed n56487).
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
#[local] Definition t32657 : type := (Tref (Tnamed n11303)).
#[local] Definition n56918 : name := (Nscoped n56916 (Nfunction function_qualifiers.N "dequeue" (t32657 :: Tint :: nil))).
#[local] Definition n56919 : name := (Nscoped n56916 (Nfunction function_qualifiers.N "enqueue" (t32657 :: Tint :: nil))).
#[local] Definition t32658 : type := (Tnamed n56916).
#[local] Definition t32661 : type := (Tnamed n56916).
#[local] Definition t32662 : type := (Tptr t32661).
#[local] Definition n56958 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Reap")).
#[local] Definition t32695 : type := (Tnamed n56958).
#[local] Definition n56966 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Reluctant")).
#[local] Definition t32701 : type := (Tnamed n56966).
#[local] Definition n57017 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Metric")).
#[local] Definition n57018 : name := (Nscoped n57017 (Nctor (Tlonglong :: nil))).
#[local] Definition t32729 : type := (Tnamed n57017).
#[local] Definition n57034 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Stats")).
#[local] Definition n57035 : name := (Nscoped n57034 (Nby_first_decl "time")).
#[local] Definition t32736 : type := (Tnamed n57035).
#[local] Definition t32737 : type := (Tarray Tulonglong 2).
#[local] Definition t32738 : type := (Tarray t1115 2).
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
#[local] Definition n57164 : name := (Nscoped n57152 (Nfunction function_qualifiers.Nc "vidx" (Tint :: nil))).
#[local] Definition t32858 : type :=
(Tfunction type CC_C Ar_Definite (Tref Tlonglong) (Tulong :: nil)).
#[local] Definition n57172 : name := (Nscoped n57152 (Nfunction function_qualifiers.N "link" (Tint :: nil))).
#[local] Definition t32862 : type :=
(Tfunction type CC_C Ar_Definite t3719 (Tulong :: nil)).
#[local] Definition n57205 : name := (Nscoped n57152 (Nfunction function_qualifiers.N "update_queue_unassigned" (Tint :: nil))).
#[local] Definition n57225 : name := (Nscoped n57152 (Nfunction function_qualifiers.Nc "val" (Tint :: nil))).
#[local] Definition n57239 : name := (Nscoped n57152 (Nfunction function_qualifiers.N "bump_queue" (Tint :: nil))).
#[local] Definition t32906 : type := (Tnamed n11287).
#[local] Definition t32907 : type := (Tptr t32906).
#[local] Open Scope pstring_scope.

cpp.prog source
  abi (abi.mkT int_rank.Ilong Signed Signed Little lang_version.Cpp17)
  defns
    (Dstruct (* std::vector<long long> *) n661
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t1991 false
              (Some
                (Ecast (Cnull2ptr t1991) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t1991 false
              (Some
                (Ecast (Cnull2ptr t1991) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t22274 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n661 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<long long>::operator[](size_type) *) n42123 false
      (Build_Method (Tref Tlonglong) n661 QM (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Esubscript
                    (Ecast Cl2r
                      (Emember true (Ethis t396) (Field (field_name.Id "__begin_") false t1991)))
                    (Ecast Cl2r (Evar "__n" Tulong)) Tlonglong)) :: nil))))))
    (Dstruct (* CaDiCaL::Vec<CaDiCaL::Link> *) n11303
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "buf") t3717 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "len") Tulong false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "cap") Tulong false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n11303 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* CaDiCaL::Vec<CaDiCaL::Link>::operator[](size_t) *) n56031 false
      (Build_Method t3719 n11303 QM (("i", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Esubscript
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n11303))) (Field (field_name.Id "buf") false t3717)))
                    (Ecast Cl2r (Evar "i" Tulong)) t3711)) :: nil))))))
    (Dstruct (* CaDiCaL::Link *) n11301
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "prev") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "next") Tint false None
              (Build_LayoutInfo 32)) :: nil) (nil) (nil) (Nscoped n11301 Ndtor) true None
          POD 8 4)))
    (Dstruct (* CaDiCaL::Queue *) n56916
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "first") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "last") Tint false None
              (Build_LayoutInfo 32)) ::
            (mkMember (field_name.Id "unassigned") Tint false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "bumped") Tlonglong false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n56916 Ndtor) true None
          Standard 24 8)))
    (Dmethod (* CaDiCaL::Queue::dequeue(Links &, int) *) n56918 false
      (Build_Method Tvoid n56916 QM (("links", t32657) :: ("idx", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "l" t31973
                      (Some
                        (Eoperator_member_call OOSubscript n56031 Direct t32862 ((Evar "links" t32657) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) :: nil)) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r
                      (Emember false (Evar "l" t31973) (Field (field_name.Id "prev") false Tint))))
                  (Sexpr
                    (Eassign
                      (Emember false
                        (Eoperator_member_call OOSubscript n56031 Direct t32862 ((Evar "links" t32657) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r
                                (Emember false (Evar "l" t31973) (Field (field_name.Id "prev") false Tint)))) :: nil)) (Field (field_name.Id "next") false Tint))
                      (Ecast Cl2r
                        (Emember false (Evar "l" t31973) (Field (field_name.Id "next") false Tint))) Tint))
                  (Sexpr
                    (Eassign
                      (Emember true (Ethis t32662) (Field (field_name.Id "first") false Tint))
                      (Ecast Cl2r
                        (Emember false (Evar "l" t31973) (Field (field_name.Id "next") false Tint))) Tint))) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r
                      (Emember false (Evar "l" t31973) (Field (field_name.Id "next") false Tint))))
                  (Sexpr
                    (Eassign
                      (Emember false
                        (Eoperator_member_call OOSubscript n56031 Direct t32862 ((Evar "links" t32657) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r
                                (Emember false (Evar "l" t31973) (Field (field_name.Id "next") false Tint)))) :: nil)) (Field (field_name.Id "prev") false Tint))
                      (Ecast Cl2r
                        (Emember false (Evar "l" t31973) (Field (field_name.Id "prev") false Tint))) Tint))
                  (Sexpr
                    (Eassign
                      (Emember true (Ethis t32662) (Field (field_name.Id "last") false Tint))
                      (Ecast Cl2r
                        (Emember false (Evar "l" t31973) (Field (field_name.Id "prev") false Tint))) Tint))) :: nil))))))
    (Dmethod (* CaDiCaL::Queue::enqueue(Links &, int) *) n56919 false
      (Build_Method Tvoid n56916 QM (("links", t32657) :: ("idx", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "l" t31973
                      (Some
                        (Eoperator_member_call OOSubscript n56031 Direct t32862 ((Evar "links" t32657) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) :: nil)) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r
                      (Eassign
                        (Emember false (Evar "l" t31973) (Field (field_name.Id "prev") false Tint))
                        (Ecast Cl2r
                          (Emember true (Ethis t32662) (Field (field_name.Id "last") false Tint))) Tint)))
                  (Sexpr
                    (Eassign
                      (Emember false
                        (Eoperator_member_call OOSubscript n56031 Direct t32862 ((Evar "links" t32657) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r
                                (Emember true (Ethis t32662) (Field (field_name.Id "last") false Tint)))) :: nil)) (Field (field_name.Id "next") false Tint))
                      (Ecast Cl2r (Evar "idx" Tint)) Tint))
                  (Sexpr
                    (Eassign
                      (Emember true (Ethis t32662) (Field (field_name.Id "first") false Tint))
                      (Ecast Cl2r (Evar "idx" Tint)) Tint))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t32662) (Field (field_name.Id "last") false Tint))
                    (Ecast Cl2r (Evar "idx" Tint)) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "l" t31973) (Field (field_name.Id "next") false Tint)) (Eint 0%Z Tint) Tint)) :: nil))))))
    (Dstruct (* CaDiCaL::Stats *) n57034
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "internal") t4025 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "api_init") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "api_reset") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 128)) ::
            (mkMember (field_name.Id "api_vars") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 192)) ::
            (mkMember (field_name.Id "api_val") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 256)) ::
            (mkMember (field_name.Id "api_declare_var") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 320)) ::
            (mkMember (field_name.Id "api_declare_vars") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 384)) ::
            (mkMember (field_name.Id "api_resize") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 448)) ::
            (mkMember (field_name.Id "api_set") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 512)) ::
            (mkMember (field_name.Id "api_set_long_option") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 576)) ::
            (mkMember (field_name.Id "api_optimize") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 640)) ::
            (mkMember (field_name.Id "api_limit") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 704)) ::
            (mkMember (field_name.Id "api_configure") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 768)) ::
            (mkMember (field_name.Id "api_add") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 832)) ::
            (mkMember (field_name.Id "api_constrain") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 896)) ::
            (mkMember (field_name.Id "api_assume") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 960)) ::
            (mkMember (field_name.Id "api_lookahead") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1024)) ::
            (mkMember (field_name.Id "api_generate_cubes") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1088)) ::
            (mkMember (field_name.Id "api_reset_assumptions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1152)) ::
            (mkMember (field_name.Id "api_propagate_assumptions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1216)) ::
            (mkMember (field_name.Id "api_implied") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1280)) ::
            (mkMember (field_name.Id "api_solve") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1344)) ::
            (mkMember (field_name.Id "api_simplify") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1408)) ::
            (mkMember (field_name.Id "api_flip") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1472)) ::
            (mkMember (field_name.Id "api_flippable") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1536)) ::
            (mkMember (field_name.Id "api_failed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1600)) ::
            (mkMember (field_name.Id "api_constraint_failed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1664)) ::
            (mkMember (field_name.Id "api_fixed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1728)) ::
            (mkMember (field_name.Id "api_phase") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1792)) ::
            (mkMember (field_name.Id "api_unphase") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1856)) ::
            (mkMember (field_name.Id "api_active") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1920)) ::
            (mkMember (field_name.Id "api_redundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1984)) ::
            (mkMember (field_name.Id "api_irredundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2048)) ::
            (mkMember (field_name.Id "api_freeze") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2112)) ::
            (mkMember (field_name.Id "api_melt") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2176)) ::
            (mkMember (field_name.Id "api_frozen") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2240)) ::
            (mkMember (field_name.Id "api_trace_proof") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2304)) ::
            (mkMember (field_name.Id "api_flush_proof_trace") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2368)) ::
            (mkMember (field_name.Id "api_close_proof_trace") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2432)) ::
            (mkMember (field_name.Id "api_conclude") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2496)) ::
            (mkMember (field_name.Id "api_stats") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2560)) ::
            (mkMember (field_name.Id "api_resources") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2624)) ::
            (mkMember (field_name.Id "api_dump") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2688)) ::
            (mkMember (field_name.Id "api_observed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2752)) ::
            (mkMember (field_name.Id "api_is_decision") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2816)) ::
            (mkMember (field_name.Id "api_connect_propagator") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2880)) ::
            (mkMember (field_name.Id "api_disconnect_propagator") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2944)) ::
            (mkMember (field_name.Id "api_connect_proof_tracer") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3008)) ::
            (mkMember (field_name.Id "api_disconnect_proof_tracer") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3072)) ::
            (mkMember (field_name.Id "api_connect_fixed_listener") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3136)) ::
            (mkMember (field_name.Id "api_disconnect_fixed_listener") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3200)) ::
            (mkMember (field_name.Id "api_connect_learner") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3264)) ::
            (mkMember (field_name.Id "api_disconnect_learner") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3328)) ::
            (mkMember (field_name.Id "api_connect_terminator") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3392)) ::
            (mkMember (field_name.Id "api_disconnect_terminator") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3456)) ::
            (mkMember (field_name.Id "api_observe") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3520)) ::
            (mkMember (field_name.Id "api_unobserve") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3584)) ::
            (mkMember (field_name.Id "api_reset_observed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3648)) ::
            (mkMember (field_name.Id "api_force_backtrack") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3712)) ::
            (mkMember (field_name.Id "api_is_witness") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3776)) ::
            (mkMember (field_name.Id "api_force_unassign") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3840)) ::
            (mkMember (field_name.Id "api_read_dimacs") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3904)) ::
            (mkMember (field_name.Id "api_read_solution") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3968)) ::
            (mkMember (field_name.Id "api_write_dimacs") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4032)) ::
            (mkMember (field_name.Id "api_write_extension") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4096)) ::
            (mkMember (field_name.Id "api_copy") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4160)) ::
            (mkMember (field_name.Id "api_traverse_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4224)) ::
            (mkMember (field_name.Id "api_traverse_constraint") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4288)) ::
            (mkMember (field_name.Id "api_traverse_witness_forward") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4352)) ::
            (mkMember (field_name.Id "api_traverse_witness_backward") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4416)) ::
            (mkMember (field_name.Id "backbone_phases") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4480)) ::
            (mkMember (field_name.Id "backbone_probes") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4544)) ::
            (mkMember (field_name.Id "backbone_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4608)) ::
            (mkMember (field_name.Id "backbone_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4672)) ::
            (mkMember (field_name.Id "backtracked") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4736)) ::
            (mkMember (field_name.Id "blocked") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4800)) ::
            (mkMember (field_name.Id "blocked_candidates") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4864)) ::
            (mkMember (field_name.Id "blocked_pure_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4928)) ::
            (mkMember (field_name.Id "blocked_pure_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4992)) ::
            (mkMember (field_name.Id "blocked_resolutions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5056)) ::
            (mkMember (field_name.Id "blockings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5120)) ::
            (mkMember (field_name.Id "clause_improved_glue") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5184)) ::
            (mkMember (field_name.Id "clause_promoted_tier1") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 5248)) ::
            (mkMember (field_name.Id "clause_promoted_tier2") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 5312)) ::
            (mkMember (field_name.Id "clause_recompute_glue") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5376)) ::
            (mkMember (field_name.Id "clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5440)) ::
            (mkMember (field_name.Id "clauses_irredundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5504)) ::
            (mkMember (field_name.Id "clauses_now_irr") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5568)) ::
            (mkMember (field_name.Id "clauses_now_red") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5632)) ::
            (mkMember (field_name.Id "clauses_now_total") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5696)) ::
            (mkMember (field_name.Id "clauses_redundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5760)) ::
            (mkMember (field_name.Id "collected") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5824)) ::
            (mkMember (field_name.Id "collections") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5888)) ::
            (mkMember (field_name.Id "compacts") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5952)) ::
            (mkMember (field_name.Id "condition_active") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6016)) ::
            (mkMember (field_name.Id "condition_candidates") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6080)) ::
            (mkMember (field_name.Id "conditioned") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6144)) ::
            (mkMember (field_name.Id "conditioned_assign") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6208)) ::
            (mkMember (field_name.Id "conditioned_autarky") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6272)) ::
            (mkMember (field_name.Id "conditioned_cond") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6336)) ::
            (mkMember (field_name.Id "conditioned_initial") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6400)) ::
            (mkMember (field_name.Id "conditionings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6464)) ::
            (mkMember (field_name.Id "condition_pre_assign") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6528)) ::
            (mkMember (field_name.Id "condition_pre_autarky") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6592)) ::
            (mkMember (field_name.Id "condition_pre_cond") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6656)) ::
            (mkMember (field_name.Id "condition_propagated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6720)) ::
            (mkMember (field_name.Id "conflicts") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6784)) ::
            (mkMember (field_name.Id "conflicts_chrono") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6848)) ::
            (mkMember (field_name.Id "congruence_ands") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6912)) ::
            (mkMember (field_name.Id "congruence_dummy_ands") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6976)) ::
            (mkMember (field_name.Id "congruence_gates") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 7040)) ::
            (mkMember (field_name.Id "congruence_gates_and") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7104)) ::
            (mkMember (field_name.Id "congruence_gates_ite") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7168)) ::
            (mkMember (field_name.Id "congruence_gates_xor") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7232)) ::
            (mkMember (field_name.Id "congruence_ites") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 7296)) ::
            (mkMember (field_name.Id "congruence_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 7360)) ::
            (mkMember (field_name.Id "congruence_rw_ands") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7424)) ::
            (mkMember (field_name.Id "congruence_rw_ites") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7488)) ::
            (mkMember (field_name.Id "congruence_rw_xors") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7552)) ::
            (mkMember (field_name.Id "congruence_simp_ands") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7616)) ::
            (mkMember (field_name.Id "congruence_simp_ites") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7680)) ::
            (mkMember (field_name.Id "congruence_simplified") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7744)) ::
            (mkMember (field_name.Id "congruence_simp_xors") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7808)) ::
            (mkMember (field_name.Id "congruence_subsumed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 7872)) ::
            (mkMember (field_name.Id "congruence_trite") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 7936)) ::
            (mkMember (field_name.Id "congruence_unary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8000)) ::
            (mkMember (field_name.Id "congruence_unary_and") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 8064)) ::
            (mkMember (field_name.Id "congruence_unary_ite") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 8128)) ::
            (mkMember (field_name.Id "congruence_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8192)) ::
            (mkMember (field_name.Id "congruence_xors") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8256)) ::
            (mkMember (field_name.Id "congruent") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8320)) ::
            (mkMember (field_name.Id "cover_asymmetric") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8384)) ::
            (mkMember (field_name.Id "cover_blocked") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8448)) ::
            (mkMember (field_name.Id "coverings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8512)) ::
            (mkMember (field_name.Id "cover_total") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8576)) ::
            (mkMember (field_name.Id "decision_random") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8640)) ::
            (mkMember (field_name.Id "decision_random_phase") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8704)) ::
            (mkMember (field_name.Id "decisions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8768)) ::
            (mkMember (field_name.Id "decision_searched") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8832)) ::
            (mkMember (field_name.Id "decompositions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8896)) ::
            (mkMember (field_name.Id "deduplicated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8960)) ::
            (mkMember (field_name.Id "deduplicate_init") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9024)) ::
            (mkMember (field_name.Id "deduplicate_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9088)) ::
            (mkMember (field_name.Id "deduplicate_unary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9152)) ::
            (mkMember (field_name.Id "deduplications") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9216)) ::
            (mkMember (field_name.Id "eager_subsumed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9280)) ::
            (mkMember (field_name.Id "eager_subsumptions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9344)) ::
            (mkMember (field_name.Id "eliminate_and") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9408)) ::
            (mkMember (field_name.Id "eliminate_complete") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9472)) ::
            (mkMember (field_name.Id "eliminated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9536)) ::
            (mkMember (field_name.Id "eliminated_and") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9600)) ::
            (mkMember (field_name.Id "eliminated_defs") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9664)) ::
            (mkMember (field_name.Id "eliminate_def_check") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9728)) ::
            (mkMember (field_name.Id "eliminate_def_success") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9792)) ::
            (mkMember (field_name.Id "eliminate_def_ticks") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9856)) ::
            (mkMember (field_name.Id "eliminate_def_unit") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9920)) ::
            (mkMember (field_name.Id "eliminated_equivalent") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9984)) ::
            (mkMember (field_name.Id "eliminated_ite") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10048)) ::
            (mkMember (field_name.Id "eliminated_xor") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10112)) ::
            (mkMember (field_name.Id "eliminate_equivalence") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10176)) ::
            (mkMember (field_name.Id "eliminate_fast_phases") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10240)) ::
            (mkMember (field_name.Id "eliminate_fast_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10304)) ::
            (mkMember (field_name.Id "eliminate_gates") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10368)) ::
            (mkMember (field_name.Id "eliminate_ite") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10432)) ::
            (mkMember (field_name.Id "eliminate_otf_str") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10496)) ::
            (mkMember (field_name.Id "eliminate_otf_sub") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10560)) ::
            (mkMember (field_name.Id "eliminate_phases") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10624)) ::
            (mkMember (field_name.Id "eliminate_resolved") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10688)) ::
            (mkMember (field_name.Id "eliminate_strength_bw") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10752)) ::
            (mkMember (field_name.Id "eliminate_substituted") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10816)) ::
            (mkMember (field_name.Id "eliminate_subsumed_bw") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10880)) ::
            (mkMember (field_name.Id "eliminate_tried") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10944)) ::
            (mkMember (field_name.Id "eliminate_tried_res") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11008)) ::
            (mkMember (field_name.Id "eliminate_xor") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11072)) ::
            (mkMember (field_name.Id "eliminations") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11136)) ::
            (mkMember (field_name.Id "extensions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11200)) ::
            (mkMember (field_name.Id "extended") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11264)) ::
            (mkMember (field_name.Id "extend_clause_blocked") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11328)) ::
            (mkMember (field_name.Id "extend_clause_read") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11392)) ::
            (mkMember (field_name.Id "exttointchecked") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11456)) ::
            (mkMember (field_name.Id "exttointswitched") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11520)) ::
            (mkMember (field_name.Id "factor_added_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11584)) ::
            (mkMember (field_name.Id "factor_added_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11648)) ::
            (mkMember (field_name.Id "factored") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11712)) ::
            (mkMember (field_name.Id "factored_and") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11776)) ::
            (mkMember (field_name.Id "factored_eliminated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11840)) ::
            (mkMember (field_name.Id "factored_ite") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11904)) ::
            (mkMember (field_name.Id "factored_xor") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11968)) ::
            (mkMember (field_name.Id "factorings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12032)) ::
            (mkMember (field_name.Id "factor_removed_irr") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12096)) ::
            (mkMember (field_name.Id "factor_removed_lits") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12160)) ::
            (mkMember (field_name.Id "factor_removed_red") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12224)) ::
            (mkMember (field_name.Id "failed_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12288)) ::
            (mkMember (field_name.Id "flush_hyper") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12352)) ::
            (mkMember (field_name.Id "flushings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12416)) ::
            (mkMember (field_name.Id "flush_learned") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12480)) ::
            (mkMember (field_name.Id "garbage_bytes") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12544)) ::
            (mkMember (field_name.Id "garbage_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12608)) ::
            (mkMember (field_name.Id "garbage_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12672)) ::
            (mkMember (field_name.Id "hbr_redundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12736)) ::
            (mkMember (field_name.Id "hbrs") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12800)) ::
            (mkMember (field_name.Id "hbr_sizes") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12864)) ::
            (mkMember (field_name.Id "hbr_subsuming") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12928)) ::
            (mkMember (field_name.Id "ilb_reuse_assumptions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12992)) ::
            (mkMember (field_name.Id "ilb_reuse_levels") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13056)) ::
            (mkMember (field_name.Id "ilb_reuse_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13120)) ::
            (mkMember (field_name.Id "ilb_success") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13184)) ::
            (mkMember (field_name.Id "ilb_triggers") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13248)) ::
            (mkMember (field_name.Id "incremental_decay") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13312)) ::
            (mkMember (field_name.Id "inprobingphases") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13376)) ::
            (mkMember (field_name.Id "inprobingsuccess") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13440)) ::
            (mkMember (field_name.Id "instantiated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13504)) ::
            (mkMember (field_name.Id "instantiate_tried") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13568)) ::
            (mkMember (field_name.Id "instantiations") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13632)) ::
            (mkMember (field_name.Id "irredundant_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13696)) ::
            (mkMember (field_name.Id "learned_binaries") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13760)) ::
            (mkMember (field_name.Id "learned_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13824)) ::
            (mkMember (field_name.Id "learned_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13888)) ::
            (mkMember (field_name.Id "learned_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13952)) ::
            (mkMember (field_name.Id "lucky") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14016)) ::
            (mkMember (field_name.Id "lucky_backward_one") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14080)) ::
            (mkMember (field_name.Id "lucky_backward_zero") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14144)) ::
            (mkMember (field_name.Id "lucky_constant_one") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14208)) ::
            (mkMember (field_name.Id "lucky_constant_zero") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14272)) ::
            (mkMember (field_name.Id "lucky_forward_one") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14336)) ::
            (mkMember (field_name.Id "lucky_forward_zero") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14400)) ::
            (mkMember (field_name.Id "lucky_random") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14464)) ::
            (mkMember (field_name.Id "lucky_tried") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14528)) ::
            (mkMember (field_name.Id "lucky_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14592)) ::
            (mkMember (field_name.Id "mark_block") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14656)) ::
            (mkMember (field_name.Id "mark_elim") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14720)) ::
            (mkMember (field_name.Id "mark_factor") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14784)) ::
            (mkMember (field_name.Id "mark_subsume") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14848)) ::
            (mkMember (field_name.Id "mark_ternary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14912)) ::
            (mkMember (field_name.Id "minimized") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14976)) ::
            (mkMember (field_name.Id "otfs_strengthened") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15040)) ::
            (mkMember (field_name.Id "otfs_subsumed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15104)) ::
            (mkMember (field_name.Id "preprocessings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15168)) ::
            (mkMember (field_name.Id "probed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15232)) ::
            (mkMember (field_name.Id "probe_failed_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15296)) ::
            (mkMember (field_name.Id "probingrounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15360)) ::
            (mkMember (field_name.Id "propagations") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15424)) ::
            (mkMember (field_name.Id "propagations_backbone") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15488)) ::
            (mkMember (field_name.Id "propagations_cover") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15552)) ::
            (mkMember (field_name.Id "propagations_inst") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15616)) ::
            (mkMember (field_name.Id "propagations_probe") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15680)) ::
            (mkMember (field_name.Id "propagations_search") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15744)) ::
            (mkMember (field_name.Id "propagations_transred") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15808)) ::
            (mkMember (field_name.Id "propagations_vivify") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15872)) ::
            (mkMember (field_name.Id "recomputed_tiers") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15936)) ::
            (mkMember (field_name.Id "reduced") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16000)) ::
            (mkMember (field_name.Id "reductions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16064)) ::
            (mkMember (field_name.Id "rephased") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16128)) ::
            (mkMember (field_name.Id "rephased_best") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16192)) ::
            (mkMember (field_name.Id "rephased_flipped") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16256)) ::
            (mkMember (field_name.Id "rephased_inverted") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16320)) ::
            (mkMember (field_name.Id "rephased_original") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16384)) ::
            (mkMember (field_name.Id "rephased_random") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16448)) ::
            (mkMember (field_name.Id "rephased_walk") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16512)) ::
            (mkMember (field_name.Id "restart") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16576)) ::
            (mkMember (field_name.Id "restart_levels") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16640)) ::
            (mkMember (field_name.Id "restart_stable") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16704)) ::
            (mkMember (field_name.Id "restorations") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16768)) ::
            (mkMember (field_name.Id "restored_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16832)) ::
            (mkMember (field_name.Id "restored_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16896)) ::
            (mkMember (field_name.Id "restore_defrags") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16960)) ::
            (mkMember (field_name.Id "reused") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17024)) ::
            (mkMember (field_name.Id "reused_levels") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17088)) ::
            (mkMember (field_name.Id "reused_stable") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17152)) ::
            (mkMember (field_name.Id "scores_rescored") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17216)) ::
            (mkMember (field_name.Id "scores_shuffled") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17280)) ::
            (mkMember (field_name.Id "searches") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17344)) ::
            (mkMember (field_name.Id "sections") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17408)) ::
            (mkMember (field_name.Id "shrunken") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17472)) ::
            (mkMember (field_name.Id "shrunken_minimize") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17536)) ::
            (mkMember (field_name.Id "stable_conflicts") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17600)) ::
            (mkMember (field_name.Id "stable_phases_current") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17664)) ::
            (mkMember (field_name.Id "stable_phases_total") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17728)) ::
            (mkMember (field_name.Id "strengthened") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17792)) ::
            (mkMember (field_name.Id "subsume_checks") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17856)) ::
            (mkMember (field_name.Id "subsume_checks_binary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17920)) ::
            (mkMember (field_name.Id "subsumed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17984)) ::
            (mkMember (field_name.Id "subsumed_irredundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18048)) ::
            (mkMember (field_name.Id "subsumed_redundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18112)) ::
            (mkMember (field_name.Id "subsume_phases") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18176)) ::
            (mkMember (field_name.Id "subsume_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18240)) ::
            (mkMember (field_name.Id "subsume_tried") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18304)) ::
            (mkMember (field_name.Id "sweepings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18368)) ::
            (mkMember (field_name.Id "sweep_bb_fixed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18432)) ::
            (mkMember (field_name.Id "sweep_bb_flip") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18496)) ::
            (mkMember (field_name.Id "sweep_bb_flipped") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18560)) ::
            (mkMember (field_name.Id "sweep_bb_solved") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18624)) ::
            (mkMember (field_name.Id "sweep_bb_solved_sat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18688)) ::
            (mkMember (field_name.Id "sweep_bb_solved_to") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18752)) ::
            (mkMember (field_name.Id "sweep_bb_solved_unsat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18816)) ::
            (mkMember (field_name.Id "sweep_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18880)) ::
            (mkMember (field_name.Id "sweep_completed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18944)) ::
            (mkMember (field_name.Id "sweep_depth") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19008)) ::
            (mkMember (field_name.Id "sweep_environment") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19072)) ::
            (mkMember (field_name.Id "sweep_eq") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19136)) ::
            (mkMember (field_name.Id "sweep_eq_flip") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19200)) ::
            (mkMember (field_name.Id "sweep_eq_flipped") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19264)) ::
            (mkMember (field_name.Id "sweep_eq_solved") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19328)) ::
            (mkMember (field_name.Id "sweep_eq_solved_sat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19392)) ::
            (mkMember (field_name.Id "sweep_eq_solved_to") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19456)) ::
            (mkMember (field_name.Id "sweep_eq_solved_unsat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19520)) ::
            (mkMember (field_name.Id "sweep_solved") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19584)) ::
            (mkMember (field_name.Id "sweep_solved_sat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19648)) ::
            (mkMember (field_name.Id "sweep_solved_to") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19712)) ::
            (mkMember (field_name.Id "sweep_solved_unsat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19776)) ::
            (mkMember (field_name.Id "sweep_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19840)) ::
            (mkMember (field_name.Id "sweep_variables") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19904)) ::
            (mkMember (field_name.Id "ternary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19968)) ::
            (mkMember (field_name.Id "ternary_htrs") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20032)) ::
            (mkMember (field_name.Id "ternary_htrs_binary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20096)) ::
            (mkMember (field_name.Id "ternary_htrs_ternary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20160)) ::
            (mkMember (field_name.Id "ternary_resolutions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20224)) ::
            (mkMember (field_name.Id "ticks") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20288)) ::
            (mkMember (field_name.Id "ticks_backbone") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20352)) ::
            (mkMember (field_name.Id "ticks_elim") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20416)) ::
            (mkMember (field_name.Id "ticks_fastelim") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20480)) ::
            (mkMember (field_name.Id "ticks_factor") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20544)) ::
            (mkMember (field_name.Id "ticks_probe") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20608)) ::
            (mkMember (field_name.Id "ticks_search_stable") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20672)) ::
            (mkMember (field_name.Id "ticks_search_unstable") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20736)) ::
            (mkMember (field_name.Id "ticks_sweep") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20800)) ::
            (mkMember (field_name.Id "ticks_ternary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20864)) ::
            (mkMember (field_name.Id "ticks_vivify") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20928)) ::
            (mkMember (field_name.Id "ticks_walk") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20992)) ::
            (mkMember (field_name.Id "ticks_walk_break") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 21056)) ::
            (mkMember (field_name.Id "ticks_walk_flip") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 21120)) ::
            (mkMember (field_name.Id "ticks_walk_flip_broke") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 21184)) ::
            (mkMember (field_name.Id "ticks_walk_flip_wl") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 21248)) ::
            (mkMember (field_name.Id "ticks_walk_pick") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 21312)) ::
            (mkMember (field_name.Id "transitive_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21376)) ::
            (mkMember (field_name.Id "transitive_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21440)) ::
            (mkMember (field_name.Id "transitive_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21504)) ::
            (mkMember (field_name.Id "up_cb") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21568)) ::
            (mkMember (field_name.Id "up_cb_add") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21632)) ::
            (mkMember (field_name.Id "up_cb_check_model") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21696)) ::
            (mkMember (field_name.Id "up_cb_decide") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21760)) ::
            (mkMember (field_name.Id "up_cb_decided") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21824)) ::
            (mkMember (field_name.Id "up_cb_decide_force_bt") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21888)) ::
            (mkMember (field_name.Id "up_cb_prop") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21952)) ::
            (mkMember (field_name.Id "up_cb_prop_assign") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22016)) ::
            (mkMember (field_name.Id "up_cb_prop_clash") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22080)) ::
            (mkMember (field_name.Id "up_cb_prop_explain") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22144)) ::
            (mkMember (field_name.Id "up_learn") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 22208)) ::
            (mkMember (field_name.Id "up_learn_conflict") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22272)) ::
            (mkMember (field_name.Id "up_learn_elevating") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22336)) ::
            (mkMember (field_name.Id "up_learn_empty") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22400)) ::
            (mkMember (field_name.Id "up_learn_lazy_elevate") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22464)) ::
            (mkMember (field_name.Id "up_learn_out_of_order") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22528)) ::
            (mkMember (field_name.Id "up_learn_propagating") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22592)) ::
            (mkMember (field_name.Id "up_learn_satisfied") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22656)) ::
            (mkMember (field_name.Id "up_learn_unit") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 22720)) ::
            (mkMember (field_name.Id "variables_extension") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 22784)) ::
            (mkMember (field_name.Id "variables_original") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 22848)) ::
            (mkMember (field_name.Id "vars") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 22912)) ::
            (mkMember (field_name.Id "vars_active") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 22976)) ::
            (mkMember (field_name.Id "vars_all_elim") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23040)) ::
            (mkMember (field_name.Id "vars_all_elim_fast") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23104)) ::
            (mkMember (field_name.Id "vars_all_fixed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23168)) ::
            (mkMember (field_name.Id "vars_all_pure") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23232)) ::
            (mkMember (field_name.Id "vars_all_substituted") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23296)) ::
            (mkMember (field_name.Id "vars_bumped") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23360)) ::
            (mkMember (field_name.Id "vars_declared") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23424)) ::
            (mkMember (field_name.Id "vars_inactive") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23488)) ::
            (mkMember (field_name.Id "vars_now_eliminated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23552)) ::
            (mkMember (field_name.Id "vars_now_fixed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23616)) ::
            (mkMember (field_name.Id "vars_now_pure") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23680)) ::
            (mkMember (field_name.Id "vars_now_substituted") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23744)) ::
            (mkMember (field_name.Id "vars_reactivated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23808)) ::
            (mkMember (field_name.Id "vars_unused") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23872)) ::
            (mkMember (field_name.Id "vivifications") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23936)) ::
            (mkMember (field_name.Id "vivified") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 24000)) ::
            (mkMember (field_name.Id "vivified_irr") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24064)) ::
            (mkMember (field_name.Id "vivified_tier1") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24128)) ::
            (mkMember (field_name.Id "vivified_tier2") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24192)) ::
            (mkMember (field_name.Id "vivified_tier3") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24256)) ::
            (mkMember (field_name.Id "vivify_checks") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 24320)) ::
            (mkMember (field_name.Id "vivify_decisions") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24384)) ::
            (mkMember (field_name.Id "vivify_demote") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24448)) ::
            (mkMember (field_name.Id "vivify_flushed") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24512)) ::
            (mkMember (field_name.Id "vivify_implied") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24576)) ::
            (mkMember (field_name.Id "vivify_instantiated") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24640)) ::
            (mkMember (field_name.Id "vivify_reused") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24704)) ::
            (mkMember (field_name.Id "vivify_scheduled") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 24768)) ::
            (mkMember (field_name.Id "vivify_strength") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 24832)) ::
            (mkMember (field_name.Id "vivify_strength_irr") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 24896)) ::
            (mkMember (field_name.Id "vivify_strength_tier1") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 24960)) ::
            (mkMember (field_name.Id "vivify_strength_tier2") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 25024)) ::
            (mkMember (field_name.Id "vivify_strength_tier3") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 25088)) ::
            (mkMember (field_name.Id "vivify_subsumed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25152)) ::
            (mkMember (field_name.Id "vivify_subsumed_irr") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 25216)) ::
            (mkMember (field_name.Id "vivify_subsumed_red") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 25280)) ::
            (mkMember (field_name.Id "vivify_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25344)) ::
            (mkMember (field_name.Id "walk") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25408)) ::
            (mkMember (field_name.Id "walk_broken") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 25472)) ::
            (mkMember (field_name.Id "walk_flips") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25536)) ::
            (mkMember (field_name.Id "walk_flips_reducing") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 25600)) ::
            (mkMember (field_name.Id "walk_flips_sideways") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 25664)) ::
            (mkMember (field_name.Id "walk_flips_transfer") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 25728)) ::
            (mkMember (field_name.Id "walk_improved") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25792)) ::
            (mkMember (field_name.Id "walk_warmup") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25856)) ::
            (mkMember (field_name.Id "walk_warmup_conflicts") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 25920)) ::
            (mkMember (field_name.Id "walk_warmup_decision") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 25984)) ::
            (mkMember (field_name.Id "walk_warmup_dummy") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 26048)) ::
            (mkMember (field_name.Id "walk_warmup_propagate") t32729 false
              (Some
                (Ecast (Cctor t32729)
                  (Econstructor n57018 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32729)))
              (Build_LayoutInfo 26112)) ::
            (mkMember (field_name.Id "weakened") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 26176)) ::
            (mkMember (field_name.Id "weakened_cube_cls") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 26240)) ::
            (mkMember (field_name.Id "weakened_lengths") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 26304)) ::
            (mkMember (field_name.Id "time") t32736 false None
              (Build_LayoutInfo 26368)) ::
            (mkMember (field_name.Id "bump_used") t32737 false
              (Some
                (Einitlist (
                    (Ecast (Cintegral Tulonglong) (Eint 0%Z Tint)) ::
                    (Ecast (Cintegral Tulonglong) (Eint 0%Z Tint)) :: nil) None t32737))
              (Build_LayoutInfo 26496)) ::
            (mkMember (field_name.Id "used") t32738 false
              (Some
                (Einitlist (
                    (Econstructor n6152 nil t1115) ::
                    (Econstructor n6152 nil t1115) :: nil) None t32738))
              (Build_LayoutInfo 26624)) ::
            (mkMember (field_name.Id "walk_minimum") Tlonglong false None
              (Build_LayoutInfo 27008)) :: nil) (nil) (nil) (Nscoped n57034 Ndtor) false None
          Standard 3384 8)))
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
    (Dmethod (* CaDiCaL::Internal::vidx(int) const *) n57164 false
      (Build_Method Tint n57152 QC (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "idx" Tint
                      (Some
                        (Eif
                          (Ebinop Blt
                            (Ecast Cl2r (Evar "lit" Tint)) (Eint 0%Z Tint) Tbool)
                          (Eunop Uminus
                            (Ecast Cl2r (Evar "lit" Tint)) Tint)
                          (Ecast Cl2r (Evar "lit" Tint))Tint))) :: nil)) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "idx" Tint))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::link(int) *) n57172 false
      (Build_Method t31973 n57152 QM (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Eoperator_member_call OOSubscript n56031 Direct t32862 (
                      (Emember true (Ethis t32907) (Field (field_name.Id "links") false (Tnamed n11303))) ::
                      (Ecast (Cintegral Tulong)
                        (Emember_call true
                          (inl (n57164, Direct,
                              (Tfunction type CC_C Ar_Definite Tint (Tint :: nil))))
                          (Ecast (Cnoop (Tptr (Qconst t32906))) (Ethis t32907)) (
                            (Ecast Cl2r (Evar "lit" Tint)) :: nil))) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::update_queue_unassigned(int) *) n57205 false
      (Build_Method Tvoid n57152 QM (("idx", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Eassign
                    (Emember false
                      (Emember true (Ethis t32907) (Field (field_name.Id "queue") false t32658)) (Field (field_name.Id "unassigned") false Tint))
                    (Ecast Cl2r (Evar "idx" Tint)) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember false
                      (Emember true (Ethis t32907) (Field (field_name.Id "queue") false t32658)) (Field (field_name.Id "bumped") false Tlonglong))
                    (Ecast Cl2r
                      (Eoperator_member_call OOSubscript n42123 Direct t32858 (
                          (Emember true (Ethis t32907) (Field (field_name.Id "btab") false t395)) ::
                          (Ecast (Cintegral Tulong)
                            (Ecast Cl2r (Evar "idx" Tint))) :: nil))) Tlonglong)) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::val(int) const *) n57225 false
      (Build_Method Tschar n57152 QC (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r
                    (Esubscript
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Qconst t32906))) (Field (field_name.Id "vals") false t161)))
                      (Ecast Cl2r (Evar "lit" Tint)) Tschar))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::bump_queue(int) *) n57239 false
      (Build_Method Tvoid n57152 QM (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "idx" (Qconst Tint)
                      (Some
                        (Emember_call true
                          (inl (n57164, Direct,
                              (Tfunction type CC_C Ar_Definite Tint (Tint :: nil))))
                          (Ecast (Cnoop (Tptr (Qconst t32906))) (Ethis t32907)) (
                            (Ecast Cl2r (Evar "lit" Tint)) :: nil)))) :: nil)) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r
                        (Emember false
                          (Eoperator_member_call OOSubscript n56031 Direct t32862 (
                              (Emember true (Ethis t32907) (Field (field_name.Id "links") false (Tnamed n11303))) ::
                              (Ecast (Cintegral Tulong)
                                (Ecast Cl2r (Evar "idx" (Qconst Tint)))) :: nil)) (Field (field_name.Id "next") false Tint)))) Tbool) Sreturn_void Sskip) ::
                (Sexpr
                  (Emember_call false
                    (inl (n56918, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t32657 :: Tint :: nil))))
                    (Emember true (Ethis t32907) (Field (field_name.Id "queue") false t32658)) (
                      (Emember true (Ethis t32907) (Field (field_name.Id "links") false (Tnamed n11303))) ::
                      (Ecast Cl2r (Evar "idx" (Qconst Tint))) :: nil))) ::
                (Sexpr
                  (Emember_call false
                    (inl (n56919, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t32657 :: Tint :: nil))))
                    (Emember true (Ethis t32907) (Field (field_name.Id "queue") false t32658)) (
                      (Emember true (Ethis t32907) (Field (field_name.Id "links") false (Tnamed n11303))) ::
                      (Ecast Cl2r (Evar "idx" (Qconst Tint))) :: nil))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Eassign
                    (Eoperator_member_call OOSubscript n42123 Direct t32858 (
                        (Emember true (Ethis t32907) (Field (field_name.Id "btab") false t395)) ::
                        (Ecast (Cintegral Tulong)
                          (Ecast Cl2r (Evar "idx" (Qconst Tint)))) :: nil))
                    (Ecast Cl2r
                      (Epreinc
                        (Emember false
                          (Emember true (Ethis t32907) (Field (field_name.Id "stats") false t32745)) (Field (field_name.Id "vars_bumped") false Tlonglong)) Tlonglong)) Tlonglong)) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r
                        (Esubscript
                          (Ecast Cl2r
                            (Emember true (Ethis t32907) (Field (field_name.Id "vals") false t161)))
                          (Ecast Cl2r (Evar "idx" (Qconst Tint))) Tschar))) Tbool)
                  (Sexpr
                    (Emember_call true
                      (inl (n57205, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis t32907) (
                        (Ecast Cl2r (Evar "idx" (Qconst Tint))) :: nil))) Sskip) :: nil)))))).

Module Decision.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Import skylabs.lang.cpp.parser.

#[local] Definition t1 : type := (Tptr Tvoid).
#[local] Definition t2 : type := (Tptr (Qconst Tvoid)).
#[local] Definition n1 : name := (Nglobal (Nid "__builtin_memcpy")).
#[local] Definition t3 : type := (Tptr (Qconst Tchar)).
#[local] Definition n316 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tchar) :: nil)).
#[local] Definition t20 : type := (Tnamed n316).
#[local] Definition n324 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tint) :: nil)).
#[local] Definition t28 : type := (Tnamed n324).
#[local] Definition n326 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")))) :: nil)).
#[local] Definition t30 : type := (Tnamed n326).
#[local] Definition n328 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tuint) :: nil)).
#[local] Definition t32 : type := (Tnamed n328).
#[local] Definition n330 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause"))))) :: nil)).
#[local] Definition t34 : type := (Tnamed n330).
#[local] Definition n336 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tschar) :: nil)).
#[local] Definition t40 : type := (Tnamed n336).
#[local] Definition n344 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tulonglong) :: nil)).
#[local] Definition t48 : type := (Tnamed n344).
#[local] Definition n352 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tlonglong) :: nil)).
#[local] Definition t56 : type := (Tnamed n352).
#[local] Definition n366 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Tracer"))))) :: nil)).
#[local] Definition t70 : type := (Tnamed n366).
#[local] Definition n368 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "FileTracer"))))) :: nil)).
#[local] Definition t72 : type := (Tnamed n368).
#[local] Definition n378 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: nil)))) :: nil)))) :: nil)).
#[local] Definition t82 : type := (Tnamed n378).
#[local] Definition n380 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tdouble) :: nil)).
#[local] Definition t84 : type := (Tnamed n380).
#[local] Definition n382 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Var")))) :: nil)).
#[local] Definition t86 : type := (Tnamed n382).
#[local] Definition n384 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Flags")))) :: nil)).
#[local] Definition t88 : type := (Tnamed n384).
#[local] Definition n386 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause"))))) :: (Atype t34) :: nil)))) :: nil)).
#[local] Definition t90 : type := (Tnamed n386).
#[local] Definition n388 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")))) :: (Atype t30) :: nil)))) :: nil)).
#[local] Definition t92 : type := (Tnamed n388).
#[local] Definition n390 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")))) :: nil)))) :: nil)).
#[local] Definition t94 : type := (Tnamed n390).
#[local] Definition n392 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Level")))) :: nil)).
#[local] Definition t96 : type := (Tnamed n392).
#[local] Definition n394 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "StatTracer"))))) :: nil)).
#[local] Definition t98 : type := (Tnamed n394).
#[local] Definition n414 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")).
#[local] Definition t118 : type := (Tnamed n414).
#[local] Definition n419 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t124 : type := (Tnamed n419).
#[local] Definition t125 : type := (Tptr t124).
#[local] Definition t129 : type := (Tptr Tuint).
#[local] Definition n431 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tint) :: (Atype t28) :: nil)).
#[local] Definition t139 : type := (Tnamed n431).
#[local] Definition t161 : type := (Tptr Tschar).
#[local] Definition n601 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Tracer")).
#[local] Definition t336 : type := (Tnamed n601).
#[local] Definition t337 : type := (Tptr t336).
#[local] Definition n611 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "FileTracer")).
#[local] Definition t348 : type := (Tnamed n611).
#[local] Definition t349 : type := (Tptr t348).
#[local] Definition n642 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: nil)).
#[local] Definition t385 : type := (Tnamed n642).
#[local] Definition n645 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: (Atype t385) :: nil)).
#[local] Definition t388 : type := (Tnamed n645).
#[local] Definition n651 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)).
#[local] Definition t395 : type := (Tnamed n651).
#[local] Definition n661 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Var")).
#[local] Definition t407 : type := (Tnamed n661).
#[local] Definition n666 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Flags")).
#[local] Definition t413 : type := (Tnamed n666).
#[local] Definition n671 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t125) :: (Atype t34) :: nil)).
#[local] Definition t419 : type := (Tnamed n671).
#[local] Definition n677 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t118) :: (Atype t30) :: nil)).
#[local] Definition t426 : type := (Tnamed n677).
#[local] Definition n685 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")))) :: nil)).
#[local] Definition t435 : type := (Tnamed n685).
#[local] Definition n691 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Level")).
#[local] Definition t442 : type := (Tnamed n691).
#[local] Definition t443 : type := (Tptr t442).
#[local] Definition n696 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "StatTracer")).
#[local] Definition t448 : type := (Tnamed n696).
#[local] Definition t449 : type := (Tptr t448).
#[local] Definition n704 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "pair")) ((Atype (Qconst (Tptr (Qconst t124)))) :: (Atype t125) :: nil)).
#[local] Definition t458 : type := (Tnamed n704).
#[local] Definition n716 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "hash")) ((Atype (Tptr (Qconst t124))) :: nil)).
#[local] Definition t472 : type := (Tnamed n716).
#[local] Definition t474 : type := (Tptr (Qconst t124)).
#[local] Definition n719 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "equal_to")) ((Atype t474) :: nil)).
#[local] Definition t476 : type := (Tnamed n719).
#[local] Definition t522 : type := (Tref t96).
#[local] Definition t536 : type := (Tref Tuint).
#[local] Definition t629 : type := (Tref t442).
#[local] Definition t936 : type := (Tref (@Tunary_xform "remove_reference_t"%bs t442 t442)).
#[local] Definition t937 : type := (Trv_ref t442).
#[local] Definition n1541 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "forward" (t936 :: nil))) ((Atype t442) :: nil)).
#[local] Definition n1646 : name := (Nglobal (Nid "__builtin_is_constant_evaluated")).
#[local] Definition n1923 : name := (Nglobal (Nid "__builtin_log")).
#[local] Definition n2352 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tuint) :: (Atype t32) :: nil)).
#[local] Definition t1039 : type := (Tnamed n2352).
#[local] Definition n2359 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tschar) :: (Atype t40) :: nil)).
#[local] Definition t1050 : type := (Tnamed n2359).
#[local] Definition n2388 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t337) :: (Atype t70) :: nil)).
#[local] Definition t1099 : type := (Tnamed n2388).
#[local] Definition n2390 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t349) :: (Atype t72) :: nil)).
#[local] Definition t1102 : type := (Tnamed n2390).
#[local] Definition n2392 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tulonglong) :: (Atype t48) :: nil)).
#[local] Definition t1105 : type := (Tnamed n2392).
#[local] Definition t1806 : type := (Tref Tuint).
#[local] Definition t1807 : type := (Trv_ref (@Tunary_xform "remove_reference_t"%bs t536 Tuint)).
#[local] Definition n3057 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "move" (t1806 :: nil))) ((Atype t536) :: nil)).
#[local] Definition t1869 : type := (Tref t443).
#[local] Definition t1870 : type := (Trv_ref (@Tunary_xform "remove_reference_t"%bs (Tref t443) t443)).
#[local] Definition n3096 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "move" (t1869 :: nil))) ((Atype (Tref t443)) :: nil)).
#[local] Definition t1883 : type := (Tref t442).
#[local] Definition t1884 : type := (Trv_ref (@Tunary_xform "remove_reference_t"%bs t629 t442)).
#[local] Definition n3104 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "move" (t1883 :: nil))) ((Atype t629) :: nil)).
#[local] Definition n3105 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "_AllocatorDestroyRangeReverse")) ((Atype t96) :: (Atype t443) :: nil)).
#[local] Definition t1885 : type := (Tnamed n3105).
#[local] Definition n3111 : name := (Nscoped (Nglobal (Nid "std")) (Nid "align_val_t")).
#[local] Definition t1947 : type := (Tenum n3111).
#[local] Definition n3404 : name := (Nglobal (Nid "__builtin_operator_new")).
#[local] Definition n3405 : name := (Nglobal (Nid "__builtin_operator_delete")).
#[local] Definition t1964 : type := (Tptr Tint).
#[local] Definition t1966 : type := (Tptr Tuint).
#[local] Definition t1972 : type := (Tptr Tschar).
#[local] Definition t2010 : type := (Tptr Tdouble).
#[local] Definition t2012 : type := (Tptr t413).
#[local] Definition t2016 : type := (Tptr t442).
#[local] Definition n3665 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "basic_string")) ((Atype Tchar) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "char_traits")) ((Atype Tchar) :: nil)))) :: (Atype t20) :: nil)).
#[local] Definition t2103 : type := (Tarray Tint 2).
#[local] Definition t2212 : type := (Tref (Qconst Tuint)).
#[local] Definition n6104 : name := (Nscoped n2392 (Nctor nil)).
#[local] Definition n7127 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t388) :: (Atype t82) :: nil)).
#[local] Definition n7203 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tdouble) :: (Atype t84) :: nil)).
#[local] Definition n7278 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t407) :: (Atype t86) :: nil)).
#[local] Definition n7353 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t413) :: (Atype t88) :: nil)).
#[local] Definition n7427 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t419) :: (Atype t90) :: nil)).
#[local] Definition n7501 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t426) :: (Atype t92) :: nil)).
#[local] Definition n7576 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t435) :: (Atype t94) :: nil)).
#[local] Definition n7650 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t442) :: (Atype t96) :: nil)).
#[local] Definition t2636 : type := (Tnamed n7650).
#[local] Definition t2639 : type := (Tref t2636).
#[local] Definition t2643 : type := (Trv_ref t442).
#[local] Definition n7723 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t449) :: (Atype t98) :: nil)).
#[local] Definition n7896 : name := (Nglobal (Nid "__builtin_unreachable")).
#[local] Definition t2780 : type := (Tref t32).
#[local] Definition t2820 : type := (Tref t96).
#[local] Definition t2960 : type := (Tnamed n3665).
#[local] Definition n9041 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__exception_guard_noexceptions")) ((Atype t1885) :: nil)).
#[local] Definition t3268 : type := (Tref (@Tunary_xform "remove_reference_t"%bs t522 t96)).
#[local] Definition n9668 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__split_buffer")) ((Atype t442) :: (Atype t522) :: nil)).
#[local] Definition n9894 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "unordered_map")) ((Atype t474) :: (Atype t125) :: (Atype t472) :: (Atype t476) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype t458) :: nil)))) :: nil)).
#[local] Definition n11229 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition n11243 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Link")).
#[local] Definition t3664 : type := (Tnamed n11243).
#[local] Definition n11245 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype t3664) :: nil)).
#[local] Definition t3672 : type := (Tref t3664).
#[local] Definition n11388 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "score_smaller")).
#[local] Definition t3686 : type := (Tnamed n11388).
#[local] Definition n12091 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition t3940 : type := (Tnamed n12091).
#[local] Definition t3941 : type := (Tptr t3940).
#[local] Definition n12101 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Options")).
#[local] Definition n12194 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition t3977 : type := (Tnamed n12194).
#[local] Definition t3978 : type := (Tptr t3977).
#[local] Definition n12248 : name := (Nglobal (Nid "citten")).
#[local] Definition n12287 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "IncrementalKernel")).
#[local] Definition n12291 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "activating_all_new_imported_literals" nil)).
#[local] Definition n12295 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "check_queue" nil)).
#[local] Definition n12308 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t4006 : type := (Tnamed n12308).
#[local] Definition t4007 : type := (Tptr t4006).
#[local] Definition n12353 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "search_assume_decision" (Tint :: nil))).
#[local] Definition n12401 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "notify_decision" nil)).
#[local] Definition n12404 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "ask_decision" nil)).
#[local] Definition n12471 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "check_var_stats" nil)).
#[local] Definition t4108 : type :=
(Tfunction type CC_C Ar_Definite t1 (t1 :: t2 :: Tulong :: nil)).
#[local] Definition n13049 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "integral_constant")) ((Atype Tbool) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n13056 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "integral_constant")) ((Atype Tbool) :: (Avalue (Eint 0%Z Tbool)) :: nil)).
#[local] Definition n13057 : name := (Nscoped n13056 (Nctor nil)).
#[local] Definition t4253 : type := (Tnamed n13056).
#[local] Definition n13062 : name := (Nscoped n13056 Ndtor).
#[local] Definition t4474 : type :=
(Tfunction type CC_C Ar_Definite Tdouble (Tdouble :: nil)).
#[local] Definition n15029 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__libcpp_numeric_limits")) ((Atype Tlong) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n15030 : name := (Nscoped n15029 (Nfunction function_qualifiers.N "max" nil)).
#[local] Definition n15031 : name := (Nscoped n15029 (Nid "__max")).
#[local] Definition n15134 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "numeric_limits")) ((Atype Tlong) :: nil)).
#[local] Definition n15135 : name := (Nscoped n15134 (Nfunction function_qualifiers.N "max" nil)).
#[local] Definition t5469 : type :=
(Tfunction type CC_C Ar_Definite Tlong nil).
#[local] Definition t14138 : type := (Tref Tuint).
#[local] Definition n30246 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "swap" (t14138 :: t14138 :: nil))) ((Atype Tuint) :: nil)).
#[local] Definition t14139 : type :=
(Tfunction type CC_C Ar_Definite t1807 (t1806 :: nil)).
#[local] Definition t14177 : type := (Tref t443).
#[local] Definition n30259 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "swap" (t14177 :: t14177 :: nil))) ((Atype t443) :: nil)).
#[local] Definition t14178 : type :=
(Tfunction type CC_C Ar_Definite t1870 (t1869 :: nil)).
#[local] Definition n30289 : name := (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__libcpp_is_constant_evaluated" nil)).
#[local] Definition t14198 : type :=
(Tfunction type CC_C Ar_Definite Tbool nil).
#[local] Definition n30398 : name := (Ninst (Nscoped (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__math")) (Nfunction function_qualifiers.N "log" (Tulonglong :: nil))) ((Atype Tulonglong) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition n30399 : name := (Ninst (Nscoped (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__math")) (Nfunction function_qualifiers.N "log" (Tlonglong :: nil))) ((Atype Tlonglong) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition n34048 : name := (Nscoped n13049 (Nid "value")).
#[local] Definition n35209 : name := (Nglobal (Nop function_qualifiers.N (OONew false) (Tulong :: t1 :: nil))).
#[local] Definition n35900 : name := (Nscoped (Nglobal (Nid "std")) (Nfunction function_qualifiers.N "__throw_bad_array_new_length" nil)).
#[local] Definition n35907 : name := (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__is_overaligned_for_new" (Tulong :: nil))).
#[local] Definition n35908 : name := (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__element_count")).
#[local] Definition t18159 : type := (Tenum n35908).
#[local] Definition t18161 : type :=
(Tfunction type CC_C Ar_Definite Tbool (Tulong :: nil)).
#[local] Definition t18164 : type :=
(Tfunction type CC_C Ar_Definite t1 (Tulong :: t1947 :: nil)).
#[local] Definition t18165 : type := (Tenum n3111).
#[local] Definition t18166 : type :=
(Tfunction type CC_C Ar_Definite t1 (Tulong :: nil)).
#[local] Definition t18257 : type := (Tptr t442).
#[local] Definition n35955 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__libcpp_allocate" (t18159 :: Tulong :: nil))) ((Atype t442) :: nil)).
#[local] Definition t18258 : type := (Tptr t442).
#[local] Definition t18266 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t1 :: t1947 :: nil)).
#[local] Definition t18267 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t1 :: nil)).
#[local] Definition t18315 : type := (Tptr t442).
#[local] Definition n36007 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__libcpp_deallocate" (t18315 :: t18159 :: Tulong :: nil))) ((Atype t442) :: nil)).
#[local] Definition t18364 : type :=
(Tfunction type CC_C Ar_Definite Tvoid nil).
#[local] Definition n36062 : name := (Nglobal (Nop function_qualifiers.N (OONew false) (Tulong :: nil))).
#[local] Definition n36064 : name := (Nglobal (Nop function_qualifiers.N (OODelete false) (t1 :: nil))).
#[local] Definition n36246 : name := (Nscoped n328 (Nfunction function_qualifiers.N "destroy" (t1966 :: nil))).
#[local] Definition n36253 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__non_trivial_if")) ((Avalue (Eint 1%Z Tbool)) :: (Atype t32) :: nil)).
#[local] Definition n37168 : name := (Nscoped n392 (Nfunction function_qualifiers.N "allocate" (Tulong :: nil))).
#[local] Definition t19272 : type := (Tref (Qconst t96)).
#[local] Definition t19273 : type :=
(Tfunction type CC_C Ar_Definite Tulong (t19272 :: nil)).
#[local] Definition n37169 : name := (Ninst (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t96) :: nil)) (Nfunction function_qualifiers.N "max_size" (t19272 :: nil))) ((Atype t96) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition t19275 : type := (Tptr t96).
#[local] Definition t19276 : type :=
(Tfunction type CC_C Ar_Definite t18257 (t18159 :: Tulong :: nil)).
#[local] Definition n37170 : name := (Nscoped n392 (Nfunction function_qualifiers.N "deallocate" (t2016 :: Tulong :: nil))).
#[local] Definition t19278 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t18315 :: t18159 :: Tulong :: nil)).
#[local] Definition n37178 : name := (Nscoped n392 (Nfunction function_qualifiers.Nc "max_size" nil)).
#[local] Definition t19284 : type := (Tptr t442).
#[local] Definition t19285 : type := (Trv_ref t442).
#[local] Definition n37179 : name := (Ninst (Nscoped n392 (Nfunction function_qualifiers.N "construct" (t19284 :: t19285 :: nil))) ((Atype t442) :: (Apack ((Atype t442) :: nil)) :: nil)).
#[local] Definition n37181 : name := (Nscoped n691 Ndtor).
#[local] Definition t19472 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t3 :: nil)).
#[local] Definition n37434 : name := (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__throw_length_error" (t3 :: nil))).
#[local] Definition n37711 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__less")) ((Atype Tvoid) :: (Atype Tvoid) :: nil)).
#[local] Definition t19674 : type := (Tref (Qconst Tulong)).
#[local] Definition t19675 : type := (Tref (Qconst Tulong)).
#[local] Definition n37712 : name := (Ninst (Nscoped n37711 (Nop function_qualifiers.Nc OOCall (t19674 :: t19675 :: nil))) ((Atype Tulong) :: (Atype Tulong) :: nil)).
#[local] Definition n37714 : name := (Nscoped n37711 (Nctor nil)).
#[local] Definition t19681 : type := (Tnamed n37711).
#[local] Definition n37719 : name := (Nscoped n37711 Ndtor).
#[local] Definition n41470 : name := (Nscoped n431 (Nrecord_by_field "__cap_")).
#[local] Definition t21849 : type := (Tnamed n41470).
#[local] Definition n41485 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition t21858 : type := (Tptr (Qconst t139)).
#[local] Definition n41503 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "empty" nil)).
#[local] Definition n41505 : name := (Nscoped n431 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition t21899 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: t2 :: t2 :: nil)).
#[local] Definition n41598 : name := (Nscoped n2352 (Nrecord_by_field "__cap_")).
#[local] Definition t21941 : type := (Tnamed n41598).
#[local] Definition n41607 : name := (Nscoped n2352 (Nfunction function_qualifiers.Nc "capacity" nil)).
#[local] Definition n41615 : name := (Nscoped n2352 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition t21949 : type := (Tptr (Qconst t1039)).
#[local] Definition t21950 : type := (Tptr t1039).
#[local] Definition n41625 : name := (Nscoped n2352 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n41626 : name := (Nscoped n2352 (Nop function_qualifiers.Nc OOSubscript (Tulong :: nil))).
#[local] Definition n41627 : name := (Nscoped n2352 (Nfunction function_qualifiers.N "back" nil)).
#[local] Definition t21957 : type := (Tptr (Qconst Tuint)).
#[local] Definition n41628 : name := (Nscoped n2352 (Nfunction function_qualifiers.Nc "data" nil)).
#[local] Definition t21958 : type := (Tptr Tuint).
#[local] Definition t21959 : type :=
(Tfunction type CC_C Ar_Definite t21958 (t21958 :: nil)).
#[local] Definition n41629 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__to_address" (t21958 :: nil))) ((Atype Tuint) :: nil)).
#[local] Definition n41630 : name := (Nscoped n2352 (Nfunction function_qualifiers.N "pop_back" nil)).
#[local] Definition n41631 : name := (Nscoped n2352 (Nfunction function_qualifiers.N "__destruct_at_end" (t1966 :: nil))).
#[local] Definition n41632 : name := (Nscoped n2352 (Nfunction function_qualifiers.N "__base_destruct_at_end" (t1966 :: nil))).
#[local] Definition n41633 : name := (Nscoped n2352 (Nfunction function_qualifiers.Nc "__annotate_shrink" (Tulong :: nil))).
#[local] Definition n41636 : name := (Nscoped n2352 (Nfunction function_qualifiers.N "resize" (Tulong :: t2212 :: nil))).
#[local] Definition n41663 : name := (Nscoped n2352 (Nfunction function_qualifiers.Nc "__annotate_contiguous_container" (t2 :: t2 :: nil))).
#[local] Definition n41664 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__annotate_contiguous_container" (t2 :: t2 :: t2 :: t2 :: nil))) ((Atype t32) :: nil)).
#[local] Definition t21986 : type := (Tptr Tuint).
#[local] Definition t21987 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t2780 :: t21986 :: nil)).
#[local] Definition n41669 : name := (Ninst (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t32) :: nil)) (Nfunction function_qualifiers.N "destroy" (t2780 :: t21986 :: nil))) ((Atype Tuint) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition n41957 : name := (Nscoped n2359 (Nrecord_by_field "__cap_")).
#[local] Definition t22177 : type := (Tnamed n41957).
#[local] Definition t22186 : type := (Tptr t1050).
#[local] Definition n41984 : name := (Nscoped n2359 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n43121 : name := (Nscoped n7203 (Nrecord_by_field "__cap_")).
#[local] Definition t22919 : type := (Tnamed n43121).
#[local] Definition n43139 : name := (Nscoped n7203 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n43205 : name := (Nscoped n7353 (Nrecord_by_field "__cap_")).
#[local] Definition t22969 : type := (Tnamed n43205).
#[local] Definition n43223 : name := (Nscoped n7353 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n43376 : name := (Nscoped n7650 (Nrecord_by_field "__cap_")).
#[local] Definition t23069 : type := (Tnamed n43376).
#[local] Definition n43380 : name := (Nscoped n7650 (Nfunction function_qualifiers.Nc "__annotate_delete" nil)).
#[local] Definition t23070 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t2820 :: t2016 :: Tulong :: nil)).
#[local] Definition n43381 : name := (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t96) :: nil)) (Nfunction function_qualifiers.N "deallocate" (t2820 :: t2016 :: Tulong :: nil))).
#[local] Definition n43382 : name := (Nscoped n7650 (Nfunction function_qualifiers.Nc "capacity" nil)).
#[local] Definition n43387 : name := (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t443) :: (Avalue (Eint 1%Z Tbool)) :: nil)) (Nctor nil)).
#[local] Definition n43392 : name := (Nscoped n7650 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition n43393 : name := (Nscoped n7650 (Nfunction function_qualifiers.Nc "max_size" nil)).
#[local] Definition t23077 : type := (Tptr (Qconst t442)).
#[local] Definition n43394 : name := (Nscoped n7650 (Nfunction function_qualifiers.Nc "data" nil)).
#[local] Definition t23078 : type := (Tptr t442).
#[local] Definition t23079 : type :=
(Tfunction type CC_C Ar_Definite t23078 (t23078 :: nil)).
#[local] Definition n43395 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__to_address" (t23078 :: nil))) ((Atype t442) :: nil)).
#[local] Definition n43396 : name := (Nscoped n7650 (Nfunction function_qualifiers.N "push_back" (t2643 :: nil))).
#[local] Definition n43397 : name := (Ninst (Nscoped n7650 (Nfunction function_qualifiers.N "emplace_back" ((Trv_ref t442) :: nil))) ((Apack ((Atype t442) :: nil)) :: nil)).
#[local] Definition t23081 : type :=
(Tfunction type CC_C Ar_Definite t1884 (t1883 :: nil)).
#[local] Definition t23083 : type := (Trv_ref t442).
#[local] Definition n43398 : name := (Ninst (Nscoped n7650 (Nfunction function_qualifiers.N "__emplace_back_assume_capacity" ((Trv_ref t442) :: nil))) ((Apack ((Atype t442) :: nil)) :: nil)).
#[local] Definition t23084 : type :=
(Tfunction type CC_C Ar_Definite t937 (t936 :: nil)).
#[local] Definition n43399 : name := (Ninst (Nscoped n7650 (Nfunction function_qualifiers.N "__emplace_back_slow_path" ((Trv_ref t442) :: nil))) ((Apack ((Atype t442) :: nil)) :: nil)).
#[local] Definition t23086 : type := (Trv_ref t442).
#[local] Definition t23087 : type := (Tptr t442).
#[local] Definition t23088 : type := (Trv_ref t442).
#[local] Definition t23089 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t2820 :: t23087 :: t23088 :: nil)).
#[local] Definition n43400 : name := (Ninst (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t96) :: nil)) (Nfunction function_qualifiers.N "construct" (t2820 :: t23087 :: t23088 :: nil))) ((Atype t442) :: (Apack ((Atype t442) :: nil)) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition n43402 : name := (Nscoped n7650 (Nfunction function_qualifiers.Nc "__annotate_shrink" (Tulong :: nil))).
#[local] Definition n43410 : name := (Nscoped n7650 (Nfunction function_qualifiers.Nc "__annotate_new" (Tulong :: nil))).
#[local] Definition n43411 : name := (Nscoped n7650 (Nfunction function_qualifiers.Nc "__recommend" (Tulong :: nil))).
#[local] Definition t23098 : type := (Tref (Tnamed n9668)).
#[local] Definition n43415 : name := (Nscoped n7650 (Nfunction function_qualifiers.N "__swap_out_circular_buffer" (t23098 :: nil))).
#[local] Definition t23099 : type := (Tref t96).
#[local] Definition t23100 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t23099 :: t443 :: t443 :: t443 :: nil)).
#[local] Definition n43416 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__uninitialized_allocator_relocate" (t23099 :: t443 :: t443 :: t443 :: nil))) ((Atype t96) :: (Atype t443) :: nil)).
#[local] Definition t23102 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t14177 :: t14177 :: nil)).
#[local] Definition t23104 : type := (Trv_ref t442).
#[local] Definition n43417 : name := (Nscoped n7650 (Nfunction function_qualifiers.Nc "__annotate_contiguous_container" (t2 :: t2 :: nil))).
#[local] Definition n43418 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__annotate_contiguous_container" (t2 :: t2 :: t2 :: t2 :: nil))) ((Atype t96) :: nil)).
#[local] Definition n43419 : name := (Nscoped n7650 (Nfunction function_qualifiers.Nc "__annotate_increase" (Tulong :: nil))).
#[local] Definition n43420 : name := (Nscoped n7650 (Nid "_ConstructTransaction")).
#[local] Definition n43421 : name := (Nscoped n43420 (Nctor (t2639 :: Tulong :: nil))).
#[local] Definition n43422 : name := (Nscoped n43420 Ndtor).
#[local] Definition t23105 : type := (Tptr (Qconst t442)).
#[local] Definition t23106 : type := (Tptr t442).
#[local] Definition t23107 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t2820 :: t23106 :: nil)).
#[local] Definition n43423 : name := (Ninst (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t96) :: nil)) (Nfunction function_qualifiers.N "destroy" (t2820 :: t23106 :: nil))) ((Atype t442) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition n43424 : name := (Nscoped n7650 (Nfunction function_qualifiers.N "__throw_length_error" nil)).
#[local] Definition t23429 : type :=
(Tfunction type CC_C Ar_Definite Tvoid nil).
#[local] Definition t25561 : type := (Tref (Qconst Tulong)).
#[local] Definition n47014 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "min" (t25561 :: t25561 :: t19681 :: nil))) ((Atype Tulong) :: (Atype t19681) :: nil)).
#[local] Definition t25563 : type := (Tref (Qconst Tulong)).
#[local] Definition n47016 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "min" (t25563 :: t25563 :: nil))) ((Atype Tulong) :: nil)).
#[local] Definition t25564 : type :=
(Tfunction type CC_C Ar_Definite t25561 (t25561 :: t25561 :: t19681 :: nil)).
#[local] Definition t25843 : type :=
(Tfunction type CC_C Ar_Definite Tuint (Tuint :: nil)).
#[local] Definition n49362 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t32) :: nil)).
#[local] Definition n49718 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t96) :: nil)).
#[local] Definition n50120 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t129) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n50170 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t32) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n50680 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t443) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n50685 : name := (Nscoped n50680 Ndtor).
#[local] Definition n50686 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t96) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n50875 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t522) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n50876 : name := (Nscoped n50875 (Nctor nil)).
#[local] Definition n50881 : name := (Nscoped n50875 Ndtor).
#[local] Definition n51394 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__allocation_result")) ((Atype t443) :: nil)).
#[local] Definition n51400 : name := (Nscoped n51394 Ndtor).
#[local] Definition t28517 : type := (Tref t96).
#[local] Definition n51450 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__allocate_at_least" (t28517 :: Tulong :: nil))) ((Atype t96) :: nil)).
#[local] Definition t28794 : type := (Tref (Qconst Tulong)).
#[local] Definition n51741 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "max" (t28794 :: t28794 :: t19681 :: nil))) ((Atype Tulong) :: (Atype t19681) :: nil)).
#[local] Definition t28798 : type := (Tref (Qconst Tulong)).
#[local] Definition n51743 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "max" (t28798 :: t28798 :: nil))) ((Atype Tulong) :: nil)).
#[local] Definition t28799 : type :=
(Tfunction type CC_C Ar_Definite t28794 (t28794 :: t28794 :: t19681 :: nil)).
#[local] Definition t29247 : type :=
(Tfunction type CC_C Ar_Definite Tint nil).
#[local] Definition t29330 : type := (Tref t96).
#[local] Definition n52418 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__allocator_destroy" (t29330 :: t443 :: t443 :: nil))) ((Atype t96) :: (Atype t443) :: (Atype t443) :: nil)).
#[local] Definition n52567 : name := (Nscoped n9041 (Nfunction function_qualifiers.N "__complete" nil)).
#[local] Definition n52627 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__make_exception_guard" (t1885 :: nil))) ((Atype t1885) :: nil)).
#[local] Definition t29445 : type := (Tref t96).
#[local] Definition t29446 : type := (Tref t443).
#[local] Definition n52711 : name := (Nscoped n3105 (Nctor (t29445 :: t29446 :: t29446 :: nil))).
#[local] Definition n52766 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__allocator_has_trivial_move_construct_v")) ((Atype t96) :: (Atype t442) :: nil)).
#[local] Definition n52767 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__allocator_has_trivial_destroy_v")) ((Atype t96) :: (Atype t442) :: nil)).
#[local] Definition t29685 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t29330 :: t443 :: t443 :: nil)).
#[local] Definition t29900 : type :=
(Tfunction type CC_C Ar_Definite t25563 (t25563 :: t25563 :: nil)).
#[local] Definition n53298 : name := (Nscoped n9668 (Nrecord_by_field "__cap_")).
#[local] Definition t30042 : type := (Tnamed n53298).
#[local] Definition n53301 : name := (Nscoped n53298 Ndtor).
#[local] Definition n53302 : name := (Nscoped n9668 (Nctor (Tulong :: Tulong :: t3268 :: nil))).
#[local] Definition n53303 : name := (Nscoped n9668 Ndtor).
#[local] Definition n53304 : name := (Nscoped n9668 (Nfunction function_qualifiers.N "clear" nil)).
#[local] Definition n53305 : name := (Nscoped n9668 (Nfunction function_qualifiers.Nc "capacity" nil)).
#[local] Definition n53306 : name := (Nscoped n9668 (Nfunction function_qualifiers.N "__destruct_at_end" (t2016 :: nil))).
#[local] Definition n53307 : name := (Nscoped n9668 (Nfunction function_qualifiers.N "__destruct_at_end" (t2016 :: t4253 :: nil))).
#[local] Definition n55461 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Arena")).
#[local] Definition t31465 : type := (Tnamed n55461).
#[local] Definition n55482 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Averages")).
#[local] Definition t31497 : type := (Tnamed n55482).
#[local] Definition t31512 : type :=
(Tfunction type CC_C Ar_Definite (Tref Tint) (Tulong :: nil)).
#[local] Definition t31522 : type := (Tnamed n11243).
#[local] Definition t31524 : type := (Tref t31522).
#[local] Definition n55555 : name := (Nscoped n11245 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n55611 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "heap")) ((Atype t3686) :: nil)).
#[local] Definition n55612 : name := (Nscoped n55611 (Nfunction function_qualifiers.N "index" (Tuint :: nil))).
#[local] Definition n55613 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "invalid_heap_position")).
#[local] Definition n55614 : name := (Nscoped n55611 (Nfunction function_qualifiers.N "has_left" (Tuint :: nil))).
#[local] Definition n55615 : name := (Nscoped n55611 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition n55616 : name := (Nscoped n55611 (Nfunction function_qualifiers.N "has_right" (Tuint :: nil))).
#[local] Definition n55617 : name := (Nscoped n55611 (Nfunction function_qualifiers.N "left" (Tuint :: nil))).
#[local] Definition t31574 : type :=
(Tfunction type CC_C Ar_Definite (Tref Tuint) (Tulong :: nil)).
#[local] Definition n55618 : name := (Nscoped n55611 (Nfunction function_qualifiers.N "right" (Tuint :: nil))).
#[local] Definition n55619 : name := (Nscoped n55611 (Nfunction function_qualifiers.N "exchange" (Tuint :: Tuint :: nil))).
#[local] Definition t31576 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t14138 :: t14138 :: nil)).
#[local] Definition n55620 : name := (Nscoped n55611 (Nfunction function_qualifiers.N "down" (Tuint :: nil))).
#[local] Definition t31578 : type :=
(Tfunction type CC_C Ar_Definite Tbool (Tuint :: Tuint :: nil)).
#[local] Definition n55621 : name := (Nscoped n11388 (Nop function_qualifiers.N OOCall (Tuint :: Tuint :: nil))).
#[local] Definition n55622 : name := (Nscoped n55611 (Nfunction function_qualifiers.N "check" nil)).
#[local] Definition n55623 : name := (Nscoped n55611 (Nfunction function_qualifiers.Nc "front" nil)).
#[local] Definition t31580 : type :=
(Tfunction type CC_C Ar_Definite t2212 (Tulong :: nil)).
#[local] Definition n55624 : name := (Nscoped n55611 (Nfunction function_qualifiers.N "pop_front" nil)).
#[local] Definition n55977 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Range")).
#[local] Definition t31882 : type := (Tnamed n55977).
#[local] Definition n56008 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Sange")).
#[local] Definition t31893 : type := (Tnamed n56008).
#[local] Definition n56083 : name := (Nscoped n666 (Nfunction function_qualifiers.Nc "get_field" (Tuint :: Tuint :: nil))).
#[local] Definition n56157 : name := (Nscoped n666 (Nfunction function_qualifiers.Nc "status" nil)).
#[local] Definition n56158 : name := (Nscoped n666 (Nid "STATUS_SHIFT")).
#[local] Definition n56159 : name := (Nscoped n666 (Nid "MASK3")).
#[local] Definition n56162 : name := (Nscoped n666 (Nenum_by_enumerator "UNUSED")).
#[local] Definition n56164 : name := (Nscoped n666 (Nfunction function_qualifiers.Nc "unused" nil)).
#[local] Definition n56165 : name := (Nscoped n56162 (Nid "UNUSED")).
#[local] Definition t31944 : type := (Tnamed n666).
#[local] Definition t31946 : type := (Tref t31944).
#[local] Definition n56181 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Format")).
#[local] Definition t31948 : type := (Tnamed n56181).
#[local] Definition n56219 : name := (Nscoped n691 (Nby_first_decl "seen")).
#[local] Definition t31986 : type := (Tnamed n56219).
#[local] Definition n56220 : name := (Nscoped n56219 (Nctor nil)).
#[local] Definition t31987 : type := (Tnamed n56219).
#[local] Definition t31992 : type := (Trv_ref t31987).
#[local] Definition n56223 : name := (Nscoped n56219 (Nctor (t31992 :: nil))).
#[local] Definition n56225 : name := (Nscoped n56219 Ndtor).
#[local] Definition n56226 : name := (Nscoped n691 (Nfunction function_qualifiers.N "reset" nil)).
#[local] Definition n56227 : name := (Nscoped n691 (Nctor (Tint :: Tint :: nil))).
#[local] Definition t31993 : type := (Tnamed n691).
#[local] Definition t31996 : type := (Trv_ref t31993).
#[local] Definition n56231 : name := (Nscoped n691 (Nctor (t31996 :: nil))).
#[local] Definition n56246 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Limit")).
#[local] Definition t32020 : type := (Tnamed n56246).
#[local] Definition n56259 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Delay")).
#[local] Definition t32035 : type := (Tnamed n56259).
#[local] Definition n56278 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Last")).
#[local] Definition t32111 : type := (Tnamed n56278).
#[local] Definition n56354 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Inc")).
#[local] Definition t32117 : type := (Tnamed n56354).
#[local] Definition t32165 : type := (Tnamed n12101).
#[local] Definition n56415 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Phases")).
#[local] Definition t32187 : type := (Tnamed n56415).
#[local] Definition n56428 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Proof")).
#[local] Definition t32203 : type := (Tnamed n56428).
#[local] Definition n56437 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Queue")).
#[local] Definition t32211 : type := (Tnamed n56437).
#[local] Definition n56457 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Random")).
#[local] Definition n56458 : name := (Nscoped n56457 (Nfunction function_qualifiers.N "add" (Tulonglong :: nil))).
#[local] Definition n56459 : name := (Nscoped n56457 (Nfunction function_qualifiers.N "next" nil)).
#[local] Definition n56460 : name := (Nscoped n56457 (Nctor (Tulonglong :: nil))).
#[local] Definition n56464 : name := (Nscoped n56457 (Nop function_qualifiers.N OOPlusEqual (Tulonglong :: nil))).
#[local] Definition n56473 : name := (Nscoped n56457 Ndtor).
#[local] Definition t32227 : type := (Tnamed n56457).
#[local] Definition t32230 : type := (Tnamed n56457).
#[local] Definition t32231 : type := (Tptr t32230).
#[local] Definition n56475 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Reap")).
#[local] Definition t32233 : type := (Tnamed n56475).
#[local] Definition n56483 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Reluctant")).
#[local] Definition t32239 : type := (Tnamed n56483).
#[local] Definition n56494 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition t32245 : type := (Tnamed n56494).
#[local] Definition t32246 : type := (Tptr t32245).
#[local] Definition t32250 : type := (Tptr t3686).
#[local] Definition n56534 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Metric")).
#[local] Definition n56535 : name := (Nscoped n56534 (Nctor (Tlonglong :: nil))).
#[local] Definition t32267 : type := (Tnamed n56534).
#[local] Definition n56551 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Stats")).
#[local] Definition n56552 : name := (Nscoped n56551 (Nby_first_decl "time")).
#[local] Definition t32274 : type := (Tnamed n56552).
#[local] Definition t32275 : type := (Tarray Tulonglong 2).
#[local] Definition t32276 : type := (Tarray t1105 2).
#[local] Definition t32283 : type := (Tnamed n56551).
#[local] Definition n56669 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition t32385 : type := (Tnamed n12248).
#[local] Definition t32386 : type := (Tptr t32385).
#[local] Definition t32387 : type := (Tnamed n12287).
#[local] Definition t32388 : type := (Tptr t32387).
#[local] Definition t32389 : type := (Tarray t32035 2).
#[local] Definition t32390 : type := (Tptr t32203).
#[local] Definition t32391 : type := (Tnamed n56669).
#[local] Definition t32392 : type := (Tptr t32391).
#[local] Definition n56670 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "External")).
#[local] Definition t32393 : type := (Tnamed n56670).
#[local] Definition t32394 : type := (Tptr t32393).
#[local] Definition n56681 : name := (Nscoped n56669 (Nfunction function_qualifiers.Nc "vidx" (Tint :: nil))).
#[local] Definition n56689 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "link" (Tint :: nil))).
#[local] Definition t32400 : type :=
(Tfunction type CC_C Ar_Definite t3672 (Tulong :: nil)).
#[local] Definition n56690 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "flags" (Tint :: nil))).
#[local] Definition t32402 : type :=
(Tfunction type CC_C Ar_Definite (Tref t413) (Tulong :: nil)).
#[local] Definition t32404 : type :=
(Tfunction type CC_C Ar_Definite (Tref Tdouble) (Tulong :: nil)).
#[local] Definition n56702 : name := (Nscoped n56669 (Nfunction function_qualifiers.Nc "use_scores" nil)).
#[local] Definition t32416 : type :=
(Tfunction type CC_C Ar_Definite (Tref Tschar) (Tulong :: nil)).
#[local] Definition n56722 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "update_queue_unassigned" (Tint :: nil))).
#[local] Definition n56742 : name := (Nscoped n56669 (Nfunction function_qualifiers.Nc "val" (Tint :: nil))).
#[local] Definition n56754 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "next_decision_variable_on_queue" nil)).
#[local] Definition n56755 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "next_decision_variable_with_best_score" nil)).
#[local] Definition n56756 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "start_random_sequence" nil)).
#[local] Definition n56757 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "next_random_decision" nil)).
#[local] Definition n56758 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "satisfied" nil)).
#[local] Definition t32429 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (Tulonglong :: nil)).
#[local] Definition n56759 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "next_decision_variable" nil)).
#[local] Definition n56760 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "decide_phase" (Tint :: Tbool :: nil))).
#[local] Definition n56762 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "new_trail_level" (Tint :: nil))).
#[local] Definition n56763 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "satisfied" nil)).
#[local] Definition n56764 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "better_decision" (Tint :: Tint :: nil))).
#[local] Definition n56765 : name := (Nscoped n56669 (Nfunction function_qualifiers.N "decide" nil)).
#[local] Open Scope pstring_scope.

cpp.prog source
  abi (abi.mkT int_rank.Ilong Signed Signed Little lang_version.Cpp17)
  defns
    (Dfunction (* __builtin_memcpy(void *, const void *, __size_t) *) n1
      (Build_Func t1
        (((localname.anon 0), t1) :: ((localname.anon 1), t2) :: ((localname.anon 2), Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "__builtin_memcpy"))))
    (Dfunction (* std::forward<CaDiCaL::Level>(__libcpp_remove_reference_t<CaDiCaL::Level> &) *) n1541
      (Build_Func t937
        (("__t", t936) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "forward"))))
    (Dfunction (* __builtin_is_constant_evaluated() *) n1646
      (Build_Func Tbool
        nil CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "__builtin_is_constant_evaluated"))))
    (Dfunction (* __builtin_log(double) *) n1923
      (Build_Func Tdouble
        (((localname.anon 0), Tdouble) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "__builtin_log"))))
    (Dfunction (* std::move<unsigned int &>(unsigned int &) *) n3057
      (Build_Func t1807
        (("__t", t1806) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "move"))))
    (Dfunction (* std::move<CaDiCaL::Level *&>(CaDiCaL::Level *&) *) n3096
      (Build_Func t1870
        (("__t", t1869) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "move"))))
    (Dfunction (* std::move<CaDiCaL::Level &>(CaDiCaL::Level &) *) n3104
      (Build_Func t1884
        (("__t", t1883) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "move"))))
    (Dfunction (* __builtin_operator_new(__size_t) *) n3404
      (Build_Func t1
        (((localname.anon 0), Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Builtin "__builtin_operator_new"))))
    (Dfunction (* __builtin_operator_delete(void * ) *) n3405
      (Build_Func Tvoid
        (((localname.anon 0), t1) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "__builtin_operator_delete"))))
    (Dvariable (* std::integral_constant<bool, true>::value *) n34048 (Qconst Tbool)
      (global_init.Init (Ebool true)))
    (Dstruct (* std::integral_constant<bool, false> *) n13056
      (Some
        (Build_Struct nil
          nil (nil) (nil) (Nscoped n13056 Ndtor) true None
          POD 1 1)))
    (Dconstructor (* std::integral_constant<bool, false>::integral_constant() *) n13057
      (Build_Ctor n13056 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Ddestructor (* std::integral_constant<bool, false>::~integral_constant() *) n13062
      (Build_Dtor n13056 CC_C exception_spec.NoThrow (Some Defaulted)))
    (Dvariable (* std::__libcpp_numeric_limits<long>::__max *) n15031 (Qconst Tlong)
      (global_init.Init
        (Eif
          (Ecast Cl2r (Eglobal (Nscoped n15029 (Nid "is_signed")) (Qconst Tbool)))
          (Efunctional_cast (Cnoop Tlong) Tlong
            (Ebinop Bxor
              (Efunctional_cast (Cnoop Tlong) Tlong
                (Ecast (Cintegral Tlong)
                  (Eunop Ubnot (Eint 0%Z Tint) Tint)))
              (Ecast Cl2r (Eglobal (Nscoped n15029 (Nid "__min")) (Qconst Tlong))) Tlong))
          (Efunctional_cast (Cnoop Tlong) Tlong
            (Ecast (Cintegral Tlong)
              (Eunop Ubnot (Eint 0%Z Tint) Tint)))Tlong)))
    (Dmethod (* std::__libcpp_numeric_limits<long>::max() *) n15030 true
      (Build_Method Tlong n15029 QM nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecast Cl2r (Eglobal n15031 (Qconst Tlong)))) :: nil))))))
    (Dmethod (* std::numeric_limits<long>::max() *) n15135 true
      (Build_Method Tlong n15134 QM nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n15030 t5469))
                    nil)) :: nil))))))
    (Dfunction (* std::swap<unsigned int>(unsigned int &, unsigned int &) *) n30246
      (Build_Func Tvoid
        (("__x", t14138) :: ("__y", t14138) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sdecl (
                    (Dvar "__t" Tuint
                      (Some
                        (Ecast Cl2r
                          (Ecall (Ebuiltin n3057 t14139)
                            ((Evar "__x" t14138) :: nil))))) :: nil)) ::
                (Sexpr
                  (Eassign (Evar "__x" t14138)
                    (Ecast Cl2r
                      (Ecall (Ebuiltin n3057 t14139)
                        ((Evar "__y" t14138) :: nil))) Tuint)) ::
                (Sexpr
                  (Eassign (Evar "__y" t14138)
                    (Ecast Cl2r
                      (Ecall (Ebuiltin n3057 t14139)
                        ((Evar "__t" Tuint) :: nil))) Tuint)) :: nil))))))
    (Dfunction (* std::swap<CaDiCaL::Level *>(CaDiCaL::Level *&, CaDiCaL::Level *&) *) n30259
      (Build_Func Tvoid
        (("__x", t14177) :: ("__y", t14177) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sdecl (
                    (Dvar "__t" t443
                      (Some
                        (Ecast Cl2r
                          (Ecall (Ebuiltin n3096 t14178)
                            ((Evar "__x" t14177) :: nil))))) :: nil)) ::
                (Sexpr
                  (Eassign (Evar "__x" t14177)
                    (Ecast Cl2r
                      (Ecall (Ebuiltin n3096 t14178)
                        ((Evar "__y" t14177) :: nil))) t443)) ::
                (Sexpr
                  (Eassign (Evar "__y" t14177)
                    (Ecast Cl2r
                      (Ecall (Ebuiltin n3096 t14178)
                        ((Evar "__t" t443) :: nil))) t443)) :: nil))))))
    (Dfunction (* std::__libcpp_is_constant_evaluated() *) n30289
      (Build_Func Tbool
        nil CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecall (Ebuiltin n1646 t14198)
                    nil)) :: nil))))))
    (Dfunction (* std::__math::log<unsigned long long, 0>(unsigned long long) *) n30398
      (Build_Func Tdouble
        (("__x", Tulonglong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecall (Ebuiltin n1923 t4474)
                    (
                      (Ecstyle_cast (Cnoop Tdouble) Tdouble
                        (Ecast (Cint2float Tdouble)
                          (Ecast Cl2r (Evar "__x" Tulonglong)))) :: nil))) :: nil))))))
    (Dfunction (* std::__math::log<long long, 0>(long long) *) n30399
      (Build_Func Tdouble
        (("__x", Tlonglong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecall (Ebuiltin n1923 t4474)
                    (
                      (Ecstyle_cast (Cnoop Tdouble) Tdouble
                        (Ecast (Cint2float Tdouble)
                          (Ecast Cl2r (Evar "__x" Tlonglong)))) :: nil))) :: nil))))))
    (Dfunction (* operator new(std::size_t, void * ) *) n35209
      (Build_Func t1
        (((localname.anon 0), Tulong) :: ("__p", t1) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecast Cl2r (Evar "__p" t1))) :: nil))))))
    (Denum (* std::__element_count *) n35908 Tulong nil)
    (Dfunction (* std::__is_overaligned_for_new(size_t) *) n35907
      (Build_Func Tbool
        (("__align", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ebinop Bgt
                    (Ecast Cl2r (Evar "__align" Tulong)) (Eint 16%Z Tulong) Tbool)) :: nil))))))
    (Dfunction (* std::__libcpp_allocate<CaDiCaL::Level>(__element_count, size_t) *) n35955
      (Build_Func t18257
        (("__n", t18159) :: ("__align", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sdecl (
                    (Dvar "__size" Tulong
                      (Some
                        (Ebinop Bmul
                          (Estatic_cast (Cintegral Tulong) Tulong
                            (Ecast Cl2r (Evar "__n" t18159))) (Esizeof (inl t442) Tulong) Tulong))) :: nil)) ::
                (Sif None None
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n35907 t18161))
                    (
                      (Ecast Cl2r (Evar "__align" Tulong)) :: nil))
                  (Sreturn_val
                    (Estatic_cast (Cbitcast t18258) t18258
                      (Ecall (Ebuiltin n3404 t18164)
                        (
                          (Ecast Cl2r (Evar "__size" Tulong)) ::
                          (Estatic_cast (Cintegral t18165) t18165
                            (Ecast Cl2r (Evar "__align" Tulong))) :: nil)))) Sskip) ::
                (Sreturn_val
                  (Estatic_cast (Cbitcast t18258) t18258
                    (Ecall (Ebuiltin n3404 t18166)
                      (
                        (Ecast Cl2r (Evar "__size" Tulong)) :: nil)))) :: nil))))))
    (Dfunction (* std::__libcpp_deallocate<CaDiCaL::Level>(__type_identity_t<CaDiCaL::Level> *, __element_count, size_t) *) n36007
      (Build_Func Tvoid
        (("__ptr", t18315) :: ("__n", t18159) :: ("__align", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sdecl (
                    (Dvar "__size" Tulong
                      (Some
                        (Ebinop Bmul
                          (Estatic_cast (Cintegral Tulong) Tulong
                            (Ecast Cl2r (Evar "__n" t18159))) (Esizeof (inl t442) Tulong) Tulong))) :: nil)) ::
                (Sif None None
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n35907 t18161))
                    (
                      (Ecast Cl2r (Evar "__align" Tulong)) :: nil))
                  (Sreturn_val
                    (Ecall (Ebuiltin n3405 t18266)
                      (
                        (Ecast (Cbitcast t1)
                          (Ecast Cl2r (Evar "__ptr" t18315))) ::
                        (Estatic_cast (Cintegral t18165) t18165
                          (Ecast Cl2r (Evar "__align" Tulong))) :: nil))) Sskip) ::
                (Sreturn_val
                  (Ecall (Ebuiltin n3405 t18267)
                    (
                      (Ecast (Cbitcast t1)
                        (Ecast Cl2r (Evar "__ptr" t18315))) :: nil))) :: nil))))))
    (Dstruct (* std::allocator<unsigned int> *) n328
      (Some
        (Build_Struct (
            (mkBase n36253
              (Build_LayoutInfo 0)) :: nil)
          nil (nil) (nil) (Nscoped n328 Ndtor) true None
          Standard 1 1)))
    (Dmethod (* std::allocator<unsigned int>::destroy(pointer) *) n36246 false
      (Build_Method Tvoid n328 QM (("__p", t1966) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Epseudo_destructor true Tuint
                    (Ecast Cl2r (Evar "__p" t1966)))) :: nil))))))
    (Dmethod (* std::allocator<CaDiCaL::Level>::allocate(size_t) *) n37168 false
      (Build_Method t2016 n392 QM (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (nil)) ::
                (Sif None None
                  (Ebinop Bgt
                    (Ecast Cl2r (Evar "__n" Tulong))
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n37169 t19273))
                      (
                        (Ecast (Cnoop (Tref (Qconst t96)))
                          (Ederef (Ethis t19275) t96)) :: nil)) Tbool)
                  (Sexpr
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n35900 t18364))
                      nil)) Sskip) ::
                (Sif None None
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30289 t14198))
                    nil)
                  (Sseq (
                      (Sreturn_val
                        (Estatic_cast (Cbitcast t2016) t2016
                          (Ecall
                            (Ecast Cfun2ptr (Eglobal n36062 t18166))
                            (
                              (Ebinop Bmul
                                (Ecast Cl2r (Evar "__n" Tulong)) (Esizeof (inl t442) Tulong) Tulong) :: nil)))) :: nil))
                  (Sseq (
                      (Sreturn_val
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n35955 t19276))
                          (
                            (Efunctional_cast (Cintegral t18159) t18159
                              (Ecast Cl2r (Evar "__n" Tulong))) ::
                            (Eimplicit (Ealignof (inl t442) Tulong)) :: nil))) :: nil))) :: nil))))))
    (Dmethod (* std::allocator<CaDiCaL::Level>::deallocate(CaDiCaL::Level *, size_t) *) n37170 false
      (Build_Method Tvoid n392 QM (("__p", t2016) :: ("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30289 t14198))
                    nil)
                  (Sseq (
                      (Sexpr
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n36064 t18267))
                          (
                            (Ecast (Cbitcast t1)
                              (Ecast Cl2r (Evar "__p" t2016))) :: nil))) :: nil))
                  (Sseq (
                      (Sexpr
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n36007 t19278))
                          (
                            (Ecast Cl2r (Evar "__p" t2016)) ::
                            (Efunctional_cast (Cintegral t18159) t18159
                              (Ecast Cl2r (Evar "__n" Tulong))) ::
                            (Eimplicit (Ealignof (inl t442) Tulong)) :: nil))) :: nil))) :: nil))))))
    (Dmethod (* std::allocator<CaDiCaL::Level>::max_size() const *) n37178 false
      (Build_Method Tulong n392 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Bdiv
                    (Efunctional_cast (Cnoop Tulong) Tulong
                      (Ecast (Cintegral Tulong)
                        (Eunop Ubnot (Eint 0%Z Tint) Tint))) (Esizeof (inl t442) Tulong) Tulong)) :: nil))))))
    (Dmethod (* std::allocator<CaDiCaL::Level>::construct<CaDiCaL::Level, CaDiCaL::Level>(CaDiCaL::Level *, CaDiCaL::Level &&) *) n37179 false
      (Build_Method Tvoid n392 QM (("__p", t19284) :: ("__args", t19285) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Enew (n35209,
                    (Tfunction type CC_C Ar_Definite t1 (Tulong :: t1 :: nil))) (
                      (Ecstyle_cast (Cnoop t1) t1
                        (Ecast (Cbitcast t1)
                          (Ecast Cl2r (Evar "__p" t19284)))) :: nil) new_form.NonAllocating t442 None
                    (Some
                      (Econstructor n56231 (
                          (Ecall (Ebuiltin n1541 t23084)
                            ((Evar "__args" t19285) :: nil)) :: nil) t442)))) :: nil))))))
    (Dstruct (* std::__less<> *) n37711
      (Some
        (Build_Struct nil
          nil (nil) (nil) (Nscoped n37711 Ndtor) true None
          POD 1 1)))
    (Dmethod (* std::__less<>::operator()<unsigned long, unsigned long>(const unsigned long &, const unsigned long &) const *) n37712 false
      (Build_Method Tbool n37711 QC (("__lhs", t19674) :: ("__rhs", t19675) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Blt
                    (Ecast Cl2r (Evar "__lhs" t19674))
                    (Ecast Cl2r (Evar "__rhs" t19675)) Tbool)) :: nil))))))
    (Dconstructor (* std::__less<>::__less() *) n37714
      (Build_Ctor n37711 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Ddestructor (* std::__less<>::~__less() *) n37719
      (Build_Dtor n37711 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct (* std::vector<int> *) n431
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t1964 false
              (Some
                (Ecast (Cnull2ptr t1964) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t1964 false
              (Some
                (Ecast (Cnull2ptr t1964) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t21849 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n431 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<int>::size() const *) n41485 false
      (Build_Method Tulong n431 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember true (Ethis t21858) (Field (field_name.Id "__end_") false t1964)))
                        (Ecast Cl2r
                          (Emember true (Ethis t21858) (Field (field_name.Id "__begin_") false t1964))) Tlong)))) :: nil))))))
    (Dstruct (* std::vector<unsigned int> *) n2352
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t1966 false
              (Some
                (Ecast (Cnull2ptr t1966) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t1966 false
              (Some
                (Ecast (Cnull2ptr t1966) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t21941 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n2352 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<unsigned int>::size() const *) n41615 false
      (Build_Method Tulong n2352 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember true (Ethis t21949) (Field (field_name.Id "__end_") false t1966)))
                        (Ecast Cl2r
                          (Emember true (Ethis t21949) (Field (field_name.Id "__begin_") false t1966))) Tlong)))) :: nil))))))
    (Dmethod (* std::vector<unsigned int>::capacity() const *) n41607 false
      (Build_Method Tulong n2352 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis t21949) (Field (Nrecord_by_field "__cap_") false t21941)) (Field (field_name.Id "__cap_") false t1966)))
                        (Ecast Cl2r
                          (Emember true (Ethis t21949) (Field (field_name.Id "__begin_") false t1966))) Tlong)))) :: nil))))))
    (Dmethod (* std::vector<unsigned int>::operator[](size_type) *) n41625 false
      (Build_Method (Tref Tuint) n2352 QM (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Esubscript
                    (Ecast Cl2r
                      (Emember true (Ethis t21950) (Field (field_name.Id "__begin_") false t1966)))
                    (Ecast Cl2r (Evar "__n" Tulong)) Tuint)) :: nil))))))
    (Dmethod (* std::vector<unsigned int>::operator[](size_type) const *) n41626 false
      (Build_Method t2212 n2352 QC (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast (Cnoop (Tref (Qconst Tuint)))
                    (Esubscript
                      (Ecast Cl2r
                        (Emember true (Ethis t21949) (Field (field_name.Id "__begin_") false t1966)))
                      (Ecast Cl2r (Evar "__n" Tulong)) Tuint))) :: nil))))))
    (Dmethod (* std::vector<unsigned int>::back() *) n41627 false
      (Build_Method (Tref Tuint) n2352 QM nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ederef
                    (Ebinop Bsub
                      (Ecast Cl2r
                        (Emember true (Ethis t21950) (Field (field_name.Id "__end_") false t1966))) (Eint 1%Z Tint) t1966) Tuint)) :: nil))))))
    (Dmethod (* std::vector<unsigned int>::data() const *) n41628 false
      (Build_Method t21957 n2352 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecast (Cnoop t21957)
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n41629 t21959))
                      (
                        (Ecast Cl2r
                          (Emember true (Ethis t21949) (Field (field_name.Id "__begin_") false t1966))) :: nil)))) :: nil))))))
    (Dmethod (* std::vector<unsigned int>::pop_back() *) n41630 false
      (Build_Method Tvoid n2352 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Emember_call true
                    (inl (n41631, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t1966 :: nil)))) (Ethis t21950) (
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember true (Ethis t21950) (Field (field_name.Id "__end_") false t1966))) (Eint 1%Z Tint) t1966) :: nil))) :: nil))))))
    (Dstruct (* std::vector<unsigned int>::(anonymous struct) *) n41598
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__cap_") t1966 false
              (Some
                (Ecast (Cnull2ptr t1966) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__padding1_562_") (Tnamed n50120) false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__alloc_") t32 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__padding2_562_") (Tnamed n50170) false None
              (Build_LayoutInfo 0)) :: nil) (nil) (nil) (Nscoped n41598 Ndtor) true None
          Standard 8 8)))
    (Dmethod (* std::vector<unsigned int>::__destruct_at_end(pointer) *) n41631 false
      (Build_Method Tvoid n2352 QM (("__new_last", t1966) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "__old_size" Tulong
                      (Some
                        (Emember_call true
                          (inl (n41615, Direct,
                              (Tfunction type CC_C Ar_Definite Tulong nil)))
                          (Ecast (Cnoop t21949) (Ethis t21950)) nil))) :: nil)) ::
                (Sexpr
                  (Emember_call true
                    (inl (n41632, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t1966 :: nil)))) (Ethis t21950) (
                      (Ecast Cl2r (Evar "__new_last" t1966)) :: nil))) ::
                (Sexpr
                  (Emember_call true
                    (inl (n41633, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil))))
                    (Ecast (Cnoop t21949) (Ethis t21950)) (
                      (Ecast Cl2r (Evar "__old_size" Tulong)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<unsigned int>::__annotate_contiguous_container(const void *, const void * ) const *) n41663 false
      (Build_Method Tvoid n2352 QC (("__old_mid", t2) :: ("__new_mid", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n41664 t21899))
                    (
                      (Ecast (Cbitcast t2)
                        (Emember_call true
                          (inl (n41628, Direct,
                              (Tfunction type CC_C Ar_Definite t21957 nil))) (Ethis t21949) nil)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41628, Direct,
                                (Tfunction type CC_C Ar_Definite t21957 nil))) (Ethis t21949) nil)
                          (Emember_call true
                            (inl (n41607, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21949) nil) t21957)) ::
                      (Ecast Cl2r (Evar "__old_mid" t2)) ::
                      (Ecast Cl2r (Evar "__new_mid" t2)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<unsigned int>::__annotate_shrink(size_type) const *) n41633 false
      (Build_Method Tvoid n2352 QC (("__old_size", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n41663, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: nil)))) (Ethis t21949) (
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41628, Direct,
                                (Tfunction type CC_C Ar_Definite t21957 nil))) (Ethis t21949) nil)
                          (Ecast Cl2r (Evar "__old_size" Tulong)) t21957)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41628, Direct,
                                (Tfunction type CC_C Ar_Definite t21957 nil))) (Ethis t21949) nil)
                          (Emember_call true
                            (inl (n41615, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21949) nil) t21957)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<unsigned int>::__base_destruct_at_end(pointer) *) n41632 false
      (Build_Method Tvoid n2352 QM (("__new_last", t1966) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "__soon_to_be_end" t1966
                      (Some
                        (Ecast Cl2r
                          (Emember true (Ethis t21950) (Field (field_name.Id "__end_") false t1966))))) :: nil)) ::
                (Swhile None
                  (Ebinop Bneq
                    (Ecast Cl2r (Evar "__new_last" t1966))
                    (Ecast Cl2r (Evar "__soon_to_be_end" t1966)) Tbool)
                  (Sexpr
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n41669 t21987))
                      (
                        (Emember false
                          (Emember true (Ethis t21950) (Field (Nrecord_by_field "__cap_") false t21941)) (Field (field_name.Id "__alloc_") false t32)) ::
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n41629 t21959))
                          (
                            (Ecast Cl2r
                              (Epredec (Evar "__soon_to_be_end" t1966) t1966)) :: nil)) :: nil)))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t21950) (Field (field_name.Id "__end_") false t1966))
                    (Ecast Cl2r (Evar "__new_last" t1966)) t1966)) :: nil))))))
    (Dstruct (* std::vector<signed char> *) n2359
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t1972 false
              (Some
                (Ecast (Cnull2ptr t1972) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t1972 false
              (Some
                (Ecast (Cnull2ptr t1972) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t22177 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n2359 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<signed char>::operator[](size_type) *) n41984 false
      (Build_Method (Tref Tschar) n2359 QM (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Esubscript
                    (Ecast Cl2r
                      (Emember true (Ethis t22186) (Field (field_name.Id "__begin_") false t1972)))
                    (Ecast Cl2r (Evar "__n" Tulong)) Tschar)) :: nil))))))
    (Dstruct (* std::vector<double> *) n7203
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t2010 false
              (Some
                (Ecast (Cnull2ptr t2010) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t2010 false
              (Some
                (Ecast (Cnull2ptr t2010) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t22919 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n7203 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<double>::operator[](size_type) *) n43139 false
      (Build_Method (Tref Tdouble) n7203 QM (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Esubscript
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n7203))) (Field (field_name.Id "__begin_") false t2010)))
                    (Ecast Cl2r (Evar "__n" Tulong)) Tdouble)) :: nil))))))
    (Dstruct (* std::vector<CaDiCaL::Flags> *) n7353
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t2012 false
              (Some
                (Ecast (Cnull2ptr t2012) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t2012 false
              (Some
                (Ecast (Cnull2ptr t2012) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t22969 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n7353 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<CaDiCaL::Flags>::operator[](size_type) *) n43223 false
      (Build_Method (Tref t413) n7353 QM (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Esubscript
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n7353))) (Field (field_name.Id "__begin_") false t2012)))
                    (Ecast Cl2r (Evar "__n" Tulong)) t413)) :: nil))))))
    (Dstruct (* std::vector<CaDiCaL::Level> *) n7650
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t2016 false
              (Some
                (Ecast (Cnull2ptr t2016) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t2016 false
              (Some
                (Ecast (Cnull2ptr t2016) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t23069 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n7650 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<CaDiCaL::Level>::size() const *) n43392 false
      (Build_Method Tulong n7650 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Qconst (Tnamed n7650)))) (Field (field_name.Id "__end_") false t2016)))
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Qconst (Tnamed n7650)))) (Field (field_name.Id "__begin_") false t2016))) Tlong)))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::capacity() const *) n43382 false
      (Build_Method Tulong n7650 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis (Tptr (Qconst (Tnamed n7650)))) (Field (Nrecord_by_field "__cap_") false t23069)) (Field (field_name.Id "__cap_") false t2016)))
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Qconst (Tnamed n7650)))) (Field (field_name.Id "__begin_") false t2016))) Tlong)))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::max_size() const *) n43393 false
      (Build_Method Tulong n7650 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Eandclean
                    (Ecast Cl2r
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n47016 t29900))
                        (
                          (Ematerialize_temp
                            (Ecast (Cnoop (Qconst Tulong))
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n37169 t19273))
                                (
                                  (Emember false
                                    (Emember true (Ethis (Tptr (Qconst (Tnamed n7650)))) (Field (Nrecord_by_field "__cap_") false t23069)) (Field (field_name.Id "__alloc_") false t96)) :: nil))) Lvalue) ::
                          (Ematerialize_temp
                            (Ecast (Cintegral (Qconst Tulong))
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n15135
                                    (Tfunction type CC_C Ar_Definite Tlong nil)))
                                nil)) Lvalue) :: nil))))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::data() const *) n43394 false
      (Build_Method t23077 n7650 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecast (Cnoop t23077)
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n43395 t23079))
                      (
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Qconst (Tnamed n7650)))) (Field (field_name.Id "__begin_") false t2016))) :: nil)))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::push_back(value_type &&) *) n43396 false
      (Build_Method Tvoid n7650 QM (("__x", t2643) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n43397, Direct,
                        (Tfunction type CC_C Ar_Definite (Tref t442) (t23083 :: nil)))) (Ethis (Tptr (Tnamed n7650))) (
                      (Ecall (Ebuiltin n3104 t23081)
                        ((Evar "__x" t2643) :: nil)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::emplace_back<CaDiCaL::Level>(CaDiCaL::Level &&) *) n43397 false
      (Build_Method (Tref t442) n7650 QM (("__args", t23083) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "__end" t2016
                      (Some
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__end_") false t2016))))) :: nil)) ::
                (Sif None None
                  (Ebinop Blt
                    (Ecast Cl2r (Evar "__end" t2016))
                    (Ecast Cl2r
                      (Emember false
                        (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (Nrecord_by_field "__cap_") false t23069)) (Field (field_name.Id "__cap_") false t2016))) Tbool)
                  (Sseq (
                      (Sexpr
                        (Emember_call true
                          (inl (n43398, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid (t23086 :: nil)))) (Ethis (Tptr (Tnamed n7650))) (
                            (Ecall (Ebuiltin n1541 t23084)
                              ((Evar "__args" t23083) :: nil)) :: nil))) ::
                      (Sexpr
                        (Epreinc (Evar "__end" t2016) t2016)) :: nil))
                  (Sseq (
                      (Sexpr
                        (Eassign (Evar "__end" t2016)
                          (Emember_call true
                            (inl (n43399, Direct,
                                (Tfunction type CC_C Ar_Definite t2016 (t23104 :: nil)))) (Ethis (Tptr (Tnamed n7650))) (
                              (Ecall (Ebuiltin n1541 t23084)
                                ((Evar "__args" t23083) :: nil)) :: nil)) t2016)) :: nil))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__end_") false t2016))
                    (Ecast Cl2r (Evar "__end" t2016)) t2016)) ::
                (Sreturn_val
                  (Ederef
                    (Ebinop Bsub
                      (Ecast Cl2r (Evar "__end" t2016)) (Eint 1%Z Tint) t2016) t442)) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::__emplace_back_assume_capacity<CaDiCaL::Level>(CaDiCaL::Level &&) *) n43398 false
      (Build_Method Tvoid n7650 QM (("__args", t23086) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "__tx" (Tnamed n43420)
                      (Some
                        (Econstructor n43421 (
                            (Ederef (Ethis (Tptr (Tnamed n7650))) (Tnamed n7650)) ::
                            (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) :: nil) (Tnamed n43420)))) :: nil)) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n43400 t23089))
                    (
                      (Emember false
                        (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (Nrecord_by_field "__cap_") false t23069)) (Field (field_name.Id "__alloc_") false t96)) ::
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n43395 t23079))
                        (
                          (Ecast Cl2r
                            (Emember false (Evar "__tx" (Tnamed n43420)) (Field (field_name.Id "__pos_") false t2016))) :: nil)) ::
                      (Ecall (Ebuiltin n1541 t23084)
                        ((Evar "__args" t23086) :: nil)) :: nil))) ::
                (Sexpr
                  (Epreinc
                    (Emember false (Evar "__tx" (Tnamed n43420)) (Field (field_name.Id "__pos_") false t2016)) t2016)) :: nil))))))
    (Dstruct (* std::vector<CaDiCaL::Level>::(anonymous struct) *) n43376
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__cap_") t2016 false
              (Some
                (Ecast (Cnull2ptr t2016) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__padding1_562_") (Tnamed n50680) false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__alloc_") t96 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__padding2_562_") (Tnamed n50686) false None
              (Build_LayoutInfo 0)) :: nil) (nil) (nil) (Nscoped n43376 Ndtor) true None
          Standard 8 8)))
    (Dmethod (* std::vector<CaDiCaL::Level>::__recommend(size_type) const *) n43411 false
      (Build_Method Tulong n7650 QC (("__new_size", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "__ms" (Qconst Tulong)
                      (Some
                        (Emember_call true
                          (inl (n43393, Direct,
                              (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil))) :: nil)) ::
                (Sif None None
                  (Ebinop Bgt
                    (Ecast Cl2r (Evar "__new_size" Tulong))
                    (Ecast Cl2r (Evar "__ms" (Qconst Tulong))) Tbool)
                  (Sexpr
                    (Ecall
                      (Ecast Cfun2ptr
                        (Emember true (Ethis (Tptr (Qconst (Tnamed n7650)))) (Static n43424 t18364)))
                      nil)) Sskip) ::
                (Sdecl (
                    (Dvar "__cap" (Qconst Tulong)
                      (Some
                        (Emember_call true
                          (inl (n43382, Direct,
                              (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil))) :: nil)) ::
                (Sif None None
                  (Ebinop Bge
                    (Ecast Cl2r (Evar "__cap" (Qconst Tulong)))
                    (Ebinop Bdiv
                      (Ecast Cl2r (Evar "__ms" (Qconst Tulong)))
                      (Ecast (Cintegral Tulong) (Eint 2%Z Tint)) Tulong) Tbool)
                  (Sreturn_val
                    (Ecast Cl2r (Evar "__ms" (Qconst Tulong)))) Sskip) ::
                (Sreturn_val
                  (Eandclean
                    (Ecast Cl2r
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n51743
                            (Tfunction type CC_C Ar_Definite t28798 (t28798 :: t28798 :: nil))))
                        (
                          (Ematerialize_temp
                            (Ecast (Cnoop (Qconst Tulong))
                              (Ebinop Bmul
                                (Ecast (Cintegral Tulong) (Eint 2%Z Tint))
                                (Ecast Cl2r (Evar "__cap" (Qconst Tulong))) Tulong)) Lvalue) ::
                          (Ecast (Cnoop (Tref (Qconst Tulong))) (Evar "__new_size" Tulong)) :: nil))))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::__swap_out_circular_buffer(__split_buffer<value_type, allocator_type &> &) *) n43415 false
      (Build_Method Tvoid n7650 QM (("__v", t23098) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n43380, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid nil)))
                    (Ecast (Cnoop (Tptr (Qconst (Tnamed n7650)))) (Ethis (Tptr (Tnamed n7650)))) nil)) ::
                (Sdecl (
                    (Dvar "__new_begin" t2016
                      (Some
                        (Ebinop Bsub
                          (Ecast Cl2r
                            (Emember false (Evar "__v" t23098) (Field (field_name.Id "__begin_") false t2016)))
                          (Ebinop Bsub
                            (Ecast Cl2r
                              (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__end_") false t2016)))
                            (Ecast Cl2r
                              (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__begin_") false t2016))) Tlong) t2016))) :: nil)) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n43416 t23100))
                    (
                      (Emember false
                        (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (Nrecord_by_field "__cap_") false t23069)) (Field (field_name.Id "__alloc_") false t96)) ::
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n43395 t23079))
                        (
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__begin_") false t2016))) :: nil)) ::
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n43395 t23079))
                        (
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__end_") false t2016))) :: nil)) ::
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n43395 t23079))
                        (
                          (Ecast Cl2r (Evar "__new_begin" t2016)) :: nil)) :: nil))) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "__v" t23098) (Field (field_name.Id "__begin_") false t2016))
                    (Ecast Cl2r (Evar "__new_begin" t2016)) t2016)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__end_") false t2016))
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__begin_") false t2016))) t2016)) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30259 t23102))
                    (
                      (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__begin_") false t2016)) ::
                      (Emember false (Evar "__v" t23098) (Field (field_name.Id "__begin_") false t2016)) :: nil))) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30259 t23102))
                    (
                      (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__end_") false t2016)) ::
                      (Emember false (Evar "__v" t23098) (Field (field_name.Id "__end_") false t2016)) :: nil))) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30259 t23102))
                    (
                      (Emember false
                        (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (Nrecord_by_field "__cap_") false t23069)) (Field (field_name.Id "__cap_") false t2016)) ::
                      (Emember false
                        (Emember false (Evar "__v" t23098) (Field (Nrecord_by_field "__cap_") false t30042)) (Field (field_name.Id "__cap_") false t2016)) :: nil))) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "__v" t23098) (Field (field_name.Id "__first_") false t2016))
                    (Ecast Cl2r
                      (Emember false (Evar "__v" t23098) (Field (field_name.Id "__begin_") false t2016))) t2016)) ::
                (Sexpr
                  (Emember_call true
                    (inl (n43410, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil))))
                    (Ecast (Cnoop (Tptr (Qconst (Tnamed n7650)))) (Ethis (Tptr (Tnamed n7650)))) (
                      (Emember_call true
                        (inl (n43392, Direct,
                            (Tfunction type CC_C Ar_Definite Tulong nil)))
                        (Ecast (Cnoop (Tptr (Qconst (Tnamed n7650)))) (Ethis (Tptr (Tnamed n7650)))) nil) :: nil))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::__emplace_back_slow_path<CaDiCaL::Level>(CaDiCaL::Level &&) *) n43399 false
      (Build_Method t2016 n7650 QM (("__args", t23104) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "__v" (Tnamed n9668)
                      (Some
                        (Econstructor n53302 (
                            (Emember_call true
                              (inl (n43411, Direct,
                                  (Tfunction type CC_C Ar_Definite Tulong (Tulong :: nil))))
                              (Ecast (Cnoop (Tptr (Qconst (Tnamed n7650)))) (Ethis (Tptr (Tnamed n7650)))) (
                                (Ebinop Badd
                                  (Emember_call true
                                    (inl (n43392, Direct,
                                        (Tfunction type CC_C Ar_Definite Tulong nil)))
                                    (Ecast (Cnoop (Tptr (Qconst (Tnamed n7650)))) (Ethis (Tptr (Tnamed n7650)))) nil)
                                  (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) Tulong) :: nil)) ::
                            (Emember_call true
                              (inl (n43392, Direct,
                                  (Tfunction type CC_C Ar_Definite Tulong nil)))
                              (Ecast (Cnoop (Tptr (Qconst (Tnamed n7650)))) (Ethis (Tptr (Tnamed n7650)))) nil) ::
                            (Emember false
                              (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (Nrecord_by_field "__cap_") false t23069)) (Field (field_name.Id "__alloc_") false t96)) :: nil) (Tnamed n9668)))) :: nil)) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n43400 t23089))
                    (
                      (Emember false
                        (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (Nrecord_by_field "__cap_") false t23069)) (Field (field_name.Id "__alloc_") false t96)) ::
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n43395 t23079))
                        (
                          (Ecast Cl2r
                            (Emember false (Evar "__v" (Tnamed n9668)) (Field (field_name.Id "__end_") false t2016))) :: nil)) ::
                      (Ecall (Ebuiltin n1541 t23084)
                        ((Evar "__args" t23104) :: nil)) :: nil))) ::
                (Sexpr
                  (Epostinc
                    (Emember false (Evar "__v" (Tnamed n9668)) (Field (field_name.Id "__end_") false t2016)) t2016)) ::
                (Sexpr
                  (Emember_call true
                    (inl (n43415, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t23098 :: nil)))) (Ethis (Tptr (Tnamed n7650))) ((Evar "__v" (Tnamed n9668)) :: nil))) ::
                (Sreturn_val
                  (Ecast Cl2r
                    (Emember true (Ethis (Tptr (Tnamed n7650))) (Field (field_name.Id "__end_") false t2016)))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::__annotate_contiguous_container(const void *, const void * ) const *) n43417 false
      (Build_Method Tvoid n7650 QC (("__old_mid", t2) :: ("__new_mid", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n43418 t21899))
                    (
                      (Ecast (Cbitcast t2)
                        (Emember_call true
                          (inl (n43394, Direct,
                              (Tfunction type CC_C Ar_Definite t23077 nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n43394, Direct,
                                (Tfunction type CC_C Ar_Definite t23077 nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil)
                          (Emember_call true
                            (inl (n43382, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil) t23077)) ::
                      (Ecast Cl2r (Evar "__old_mid" t2)) ::
                      (Ecast Cl2r (Evar "__new_mid" t2)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::__annotate_new(size_type) const *) n43410 false
      (Build_Method Tvoid n7650 QC (("__current_size", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n43417, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: nil)))) (Ethis (Tptr (Qconst (Tnamed n7650)))) (
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n43394, Direct,
                                (Tfunction type CC_C Ar_Definite t23077 nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil)
                          (Emember_call true
                            (inl (n43382, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil) t23077)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n43394, Direct,
                                (Tfunction type CC_C Ar_Definite t23077 nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil)
                          (Ecast Cl2r (Evar "__current_size" Tulong)) t23077)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::__annotate_delete() const *) n43380 false
      (Build_Method Tvoid n7650 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n43417, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: nil)))) (Ethis (Tptr (Qconst (Tnamed n7650)))) (
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n43394, Direct,
                                (Tfunction type CC_C Ar_Definite t23077 nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil)
                          (Emember_call true
                            (inl (n43392, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil) t23077)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n43394, Direct,
                                (Tfunction type CC_C Ar_Definite t23077 nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil)
                          (Emember_call true
                            (inl (n43382, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil) t23077)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::__annotate_increase(size_type) const *) n43419 false
      (Build_Method Tvoid n7650 QC (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n43417, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: nil)))) (Ethis (Tptr (Qconst (Tnamed n7650)))) (
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n43394, Direct,
                                (Tfunction type CC_C Ar_Definite t23077 nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil)
                          (Emember_call true
                            (inl (n43392, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil) t23077)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Ebinop Badd
                            (Emember_call true
                              (inl (n43394, Direct,
                                  (Tfunction type CC_C Ar_Definite t23077 nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil)
                            (Emember_call true
                              (inl (n43392, Direct,
                                  (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis (Tptr (Qconst (Tnamed n7650)))) nil) t23077)
                          (Ecast Cl2r (Evar "__n" Tulong)) t23077)) :: nil))) :: nil))))))
    (Dstruct (* std::vector<CaDiCaL::Level>::_ConstructTransaction *) n43420
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__v_") t2639 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__pos_") t2016 false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "__new_end_") (Qconst t23105) false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n43420 Ndtor) false None
          Unspecified 24 8)))
    (Dconstructor (* std::vector<CaDiCaL::Level>::_ConstructTransaction::_ConstructTransaction(vector<CaDiCaL::Level> &, size_type) *) n43421
      (Build_Ctor n43420 (("__v", t2639) :: ("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined ((
              (Build_Initializer (InitField (field_name.Id "__v_")) (Evar "__v" t2639)) ::
              (Build_Initializer (InitField (field_name.Id "__pos_"))
                (Ecast Cl2r
                  (Emember false (Evar "__v" t2639) (Field (field_name.Id "__end_") false t2016)))) ::
              (Build_Initializer (InitField (field_name.Id "__new_end_"))
                (Ecast (Cnoop t23105)
                  (Ebinop Badd
                    (Ecast Cl2r
                      (Emember false (Evar "__v" t2639) (Field (field_name.Id "__end_") false t2016)))
                    (Ecast Cl2r (Evar "__n" Tulong)) t2016))) :: nil),
            (Sseq (
                (Sexpr
                  (Emember_call false
                    (inl (n43419, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil))))
                    (Ecast (Cnoop (Tref (Qconst (Tnamed n7650))))
                      (Emember true (Ethis (Tptr (Tnamed n43420))) (Field (field_name.Id "__v_") false t2639))) (
                      (Ecast Cl2r (Evar "__n" Tulong)) :: nil))) :: nil)))))))
    (Ddestructor (* std::vector<CaDiCaL::Level>::_ConstructTransaction::~_ConstructTransaction() *) n43422
      (Build_Dtor n43420 CC_C exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember false
                      (Emember true (Ethis (Tptr (Tnamed n43420))) (Field (field_name.Id "__v_") false t2639)) (Field (field_name.Id "__end_") false t2016))
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n43420))) (Field (field_name.Id "__pos_") false t2016))) t2016)) ::
                (Sif None None
                  (Ebinop Bneq
                    (Ecast (Cnoop t23105)
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n43420))) (Field (field_name.Id "__pos_") false t2016))))
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n43420))) (Field (field_name.Id "__new_end_") false (Qconst t23105)))) Tbool)
                  (Sseq (
                      (Sexpr
                        (Emember_call false
                          (inl (n43402, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil))))
                          (Ecast (Cnoop (Tref (Qconst (Tnamed n7650))))
                            (Emember true (Ethis (Tptr (Tnamed n43420))) (Field (field_name.Id "__v_") false t2639))) (
                            (Ecast (Cintegral Tulong)
                              (Ebinop Bsub
                                (Ecast Cl2r
                                  (Emember true (Ethis (Tptr (Tnamed n43420))) (Field (field_name.Id "__new_end_") false (Qconst t23105))))
                                (Ecast Cl2r
                                  (Emember false
                                    (Emember true (Ethis (Tptr (Tnamed n43420))) (Field (field_name.Id "__v_") false t2639)) (Field (field_name.Id "__begin_") false t2016))) Tlong)) :: nil))) :: nil)) Sskip) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Level>::__throw_length_error() *) n43424 true
      (Build_Method Tvoid n7650 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n37434 t19472))
                    (
                      (Ecast Carray2ptr (Estring (118%N :: 101%N :: 99%N :: 116%N :: 111%N :: 114%N :: nil) Tchar)) :: nil))) :: nil))))))
    (Dfunction (* std::__to_address<unsigned int>(unsigned int * ) *) n41629
      (Build_Func t21958
        (("__p", t21958) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sdecl (nil)) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "__p" t21958))) :: nil))))))
    (Dfunction (* std::__to_address<CaDiCaL::Level>(CaDiCaL::Level * ) *) n43395
      (Build_Func t23078
        (("__p", t23078) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sdecl (nil)) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "__p" t23078))) :: nil))))))
    (Dfunction (* std::min<unsigned long, std::__less<void, void>>(const unsigned long &, const unsigned long &, std::__less<void, void>) *) n47014
      (Build_Func t25561
        (("__a", t25561) :: ("__b", t25561) :: ("__comp", t19681) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Eif
                    (Eoperator_member_call OOCall n37712 Direct
                      (Tfunction type CC_C Ar_Definite Tbool (t19674 :: t19675 :: nil)) (
                        (Ecast (Cnoop (Tref (Qconst t19681))) (Evar "__comp" t19681)) :: (Evar "__b" t25561) :: (Evar "__a" t25561) :: nil)) (Evar "__b" t25561) (Evar "__a" t25561)(Tref (Qconst Tulong)))) :: nil))))))
    (Dfunction (* std::min<unsigned long>(const unsigned long &, const unsigned long &) *) n47016
      (Build_Func t25563
        (("__a", t25563) :: ("__b", t25563) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n47014 t25564))
                    ((Evar "__a" t25563) :: (Evar "__b" t25563) ::
                      (Econstructor n37714 nil t19681) :: nil))) :: nil))))))
    (Dmethod (* std::allocator_traits<std::allocator<unsigned int>>::destroy<unsigned int, 0>(allocator_type &, unsigned int * ) *) n41669 true
      (Build_Method Tvoid n49362 QM (("__a", t2780) :: ("__p", t21986) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call false
                    (inl (n36246, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t1966 :: nil)))) (Evar "__a" t2780) (
                      (Ecast Cl2r (Evar "__p" t21986)) :: nil))) :: nil))))))
    (Dmethod (* std::allocator_traits<std::allocator<CaDiCaL::Level>>::deallocate(allocator_type &, pointer, size_type) *) n43381 true
      (Build_Method Tvoid n49718 QM (("__a", t2820) :: ("__p", t2016) :: ("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call false
                    (inl (n37170, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2016 :: Tulong :: nil)))) (Evar "__a" t2820) (
                      (Ecast Cl2r (Evar "__p" t2016)) ::
                      (Ecast Cl2r (Evar "__n" Tulong)) :: nil))) :: nil))))))
    (Dmethod (* std::allocator_traits<std::allocator<CaDiCaL::Level>>::construct<CaDiCaL::Level, CaDiCaL::Level, 0>(allocator_type &, CaDiCaL::Level *, CaDiCaL::Level &&) *) n43400 true
      (Build_Method Tvoid n49718 QM (("__a", t2820) :: ("__p", t23087) :: ("__args", t23088) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call false
                    (inl (n37179, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t19284 :: t19285 :: nil)))) (Evar "__a" t2820) (
                      (Ecast Cl2r (Evar "__p" t23087)) ::
                      (Ecall (Ebuiltin n1541 t23084)
                        ((Evar "__args" t23088) :: nil)) :: nil))) :: nil))))))
    (Dmethod (* std::allocator_traits<std::allocator<CaDiCaL::Level>>::max_size<std::allocator<CaDiCaL::Level>, 0>(const allocator_type &) *) n37169 true
      (Build_Method Tulong n49718 QM (("__a", t19272) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Emember_call false
                    (inl (n37178, Direct,
                        (Tfunction type CC_C Ar_Definite Tulong nil))) (Evar "__a" t19272) nil)) :: nil))))))
    (Dstruct (* std::__compressed_pair_padding<CaDiCaL::Level *> *) n50680
      (Some
        (Build_Struct nil
          nil (nil) (nil) (Nscoped n50680 Ndtor) true None
          POD 1 1)))
    (Dconstructor (* std::__compressed_pair_padding<CaDiCaL::Level *>::__compressed_pair_padding() *) n43387
      (Build_Ctor n50680 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Ddestructor (* std::__compressed_pair_padding<CaDiCaL::Level *>::~__compressed_pair_padding() *) n50685
      (Build_Dtor n50680 CC_C exception_spec.NoThrow (Some Defaulted)))
    (Dstruct (* std::__compressed_pair_padding<std::allocator<CaDiCaL::Level> &> *) n50875
      (Some
        (Build_Struct nil
          nil (nil) (nil) (Nscoped n50875 Ndtor) true None
          POD 1 1)))
    (Dconstructor (* std::__compressed_pair_padding<std::allocator<CaDiCaL::Level> &>::__compressed_pair_padding() *) n50876
      (Build_Ctor n50875 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Ddestructor (* std::__compressed_pair_padding<std::allocator<CaDiCaL::Level> &>::~__compressed_pair_padding() *) n50881
      (Build_Dtor n50875 CC_C exception_spec.NoThrow (Some Defaulted)))
    (Dstruct (* std::__allocation_result<CaDiCaL::Level *> *) n51394
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "ptr") t443 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "count") Tulong false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n51394 Ndtor) true None
          POD 16 8)))
    (Ddestructor (* std::__allocation_result<CaDiCaL::Level *>::~__allocation_result() *) n51400
      (Build_Dtor n51394 CC_C exception_spec.NoThrow (Some Defaulted)))
    (Dfunction (* std::__allocate_at_least<std::allocator<CaDiCaL::Level>>(std::allocator<CaDiCaL::Level> &, size_t) *) n51450
      (Build_Func (Tnamed n51394)
        (("__alloc", t28517) :: ("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Einitlist (
                      (Emember_call false
                        (inl (n37168, Direct,
                            (Tfunction type CC_C Ar_Definite t2016 (Tulong :: nil)))) (Evar "__alloc" t28517) (
                          (Ecast Cl2r (Evar "__n" Tulong)) :: nil)) ::
                      (Ecast Cl2r (Evar "__n" Tulong)) :: nil) None (Tnamed n51394))) :: nil))))))
    (Dfunction (* std::max<unsigned long, std::__less<void, void>>(const unsigned long &, const unsigned long &, std::__less<void, void>) *) n51741
      (Build_Func t28794
        (("__a", t28794) :: ("__b", t28794) :: ("__comp", t19681) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Eif
                    (Eoperator_member_call OOCall n37712 Direct
                      (Tfunction type CC_C Ar_Definite Tbool (t19674 :: t19675 :: nil)) (
                        (Ecast (Cnoop (Tref (Qconst t19681))) (Evar "__comp" t19681)) :: (Evar "__a" t28794) :: (Evar "__b" t28794) :: nil)) (Evar "__b" t28794) (Evar "__a" t28794)(Tref (Qconst Tulong)))) :: nil))))))
    (Dfunction (* std::max<unsigned long>(const unsigned long &, const unsigned long &) *) n51743
      (Build_Func t28798
        (("__a", t28798) :: ("__b", t28798) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n51741 t28799))
                    ((Evar "__a" t28798) :: (Evar "__b" t28798) ::
                      (Econstructor n37714 nil t19681) :: nil))) :: nil))))))
    (Dvariable (* std::__allocator_has_trivial_move_construct_v<std::allocator<CaDiCaL::Level>, CaDiCaL::Level> *) n52766 (Qconst Tbool)
      (global_init.Init (Ebool true)))
    (Dvariable (* std::__allocator_has_trivial_destroy_v<std::allocator<CaDiCaL::Level>, CaDiCaL::Level> *) n52767 (Qconst Tbool)
      (global_init.Init (Ebool true)))
    (Dfunction (* std::__uninitialized_allocator_relocate<std::allocator<CaDiCaL::Level>, CaDiCaL::Level *>(std::allocator<CaDiCaL::Level> &, CaDiCaL::Level *, CaDiCaL::Level *, CaDiCaL::Level * ) *) n43416
      (Build_Func Tvoid
        (("__alloc", t23099) :: ("__first", t443) :: ("__last", t443) :: ("__result", t443) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sdecl (nil)) ::
                (Sdecl (nil)) ::
                (Sdecl (nil)) ::
                (Sif None None
                  (Eseqor
                    (Eseqor
                      (Eseqor
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n30289 t14198))
                          nil)
                        (Eunop Unot
                          (Ecast Cl2r (Eglobal n34048 (Qconst Tbool))) Tbool))
                      (Eunop Unot
                        (Ecast Cl2r (Eglobal n52766 (Qconst Tbool))) Tbool))
                    (Eunop Unot
                      (Ecast Cl2r (Eglobal n52767 (Qconst Tbool))) Tbool))
                  (Sseq (
                      (Sdecl (
                          (Dvar "__destruct_first" t443
                            (Some
                              (Ecast Cl2r (Evar "__result" t443)))) :: nil)) ::
                      (Sdecl (
                          (Dvar "__guard" (Tnamed n9041)
                            (Some
                              (Eandclean
                                (Ecall
                                  (Ecast Cfun2ptr (Eglobal n52627
                                      (Tfunction type CC_C Ar_Definite (Tnamed n9041) (t1885 :: nil))))
                                  (
                                    (Econstructor n52711 ((Evar "__alloc" t23099) :: (Evar "__destruct_first" t443) :: (Evar "__result" t443) :: nil) t1885) :: nil))))) :: nil)) ::
                      (Sdecl (
                          (Dvar "__iter" t443
                            (Some
                              (Ecast Cl2r (Evar "__first" t443)))) :: nil)) ::
                      (Swhile None
                        (Ebinop Bneq
                          (Ecast Cl2r (Evar "__iter" t443))
                          (Ecast Cl2r (Evar "__last" t443)) Tbool)
                        (Sseq (
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n43400 t23089))
                                ((Evar "__alloc" t23099) ::
                                  (Ecall
                                    (Ecast Cfun2ptr (Eglobal n43395 t23079))
                                    (
                                      (Ecast Cl2r (Evar "__result" t443)) :: nil)) ::
                                  (Ecall (Ebuiltin n3104 t23081)
                                    (
                                      (Ederef
                                        (Ecast Cl2r (Evar "__iter" t443)) t442) :: nil)) :: nil))) ::
                            (Sexpr
                              (Epreinc (Evar "__iter" t443) t443)) ::
                            (Sexpr
                              (Epreinc (Evar "__result" t443) t443)) :: nil))) ::
                      (Sexpr
                        (Emember_call false
                          (inl (n52567, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid nil))) (Evar "__guard" (Tnamed n9041)) nil)) ::
                      (Sexpr
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n52418 t29685))
                          ((Evar "__alloc" t23099) ::
                            (Ecast Cl2r (Evar "__first" t443)) ::
                            (Ecast Cl2r (Evar "__last" t443)) :: nil))) :: nil))
                  (Sseq (
                      (Sexpr
                        (Ecall (Ebuiltin n1 t4108)
                          (
                            (Estatic_cast (Cnoop t1) t1
                              (Ecast (Cbitcast t1)
                                (Ecall
                                  (Ecast Cfun2ptr (Eglobal n43395 t23079))
                                  (
                                    (Ecast Cl2r (Evar "__result" t443)) :: nil)))) ::
                            (Ecast (Cbitcast t2)
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n43395 t23079))
                                (
                                  (Ecast Cl2r (Evar "__first" t443)) :: nil))) ::
                            (Ebinop Bmul (Esizeof (inl (@Tunary_xform "remove_cv"%bs t442 t442)) Tulong)
                              (Ecast (Cintegral Tulong)
                                (Ebinop Bsub
                                  (Ecast Cl2r (Evar "__last" t443))
                                  (Ecast Cl2r (Evar "__first" t443)) Tlong)) Tulong) :: nil))) :: nil))) :: nil))))))
    (Dfunction (* std::__annotate_contiguous_container<std::allocator<unsigned int>>(const void *, const void *, const void *, const void * ) *) n41664
      (Build_Func Tvoid
        (("__first_storage", t2) :: ("__last_storage", t2) :: ("__old_last_contained", t2) :: ("__new_last_contained", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__first_storage" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__last_storage" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__old_last_contained" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__new_last_contained" t2))) :: nil))))))
    (Dfunction (* std::__annotate_contiguous_container<std::allocator<CaDiCaL::Level>>(const void *, const void *, const void *, const void * ) *) n43418
      (Build_Func Tvoid
        (("__first_storage", t2) :: ("__last_storage", t2) :: ("__old_last_contained", t2) :: ("__new_last_contained", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__first_storage" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__last_storage" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__old_last_contained" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__new_last_contained" t2))) :: nil))))))
    (Dstruct (* std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &> *) n9668
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__first_") t2016 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__begin_") t2016 false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "__end_") t2016 false None
              (Build_LayoutInfo 128)) ::
            (mkMember (Nrecord_by_field "__cap_") t30042 false None
              (Build_LayoutInfo 192)) :: nil) (nil) (nil) (Nscoped n9668 Ndtor) false None
          Unspecified 40 8)))
    (Dstruct (* std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::(anonymous struct) *) n53298
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__cap_") t2016 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__padding1_84_") (Tnamed n50680) false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__alloc_") t522 false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "__padding2_84_") (Tnamed n50875) false None
              (Build_LayoutInfo 0)) :: nil) (nil) (nil) (Nscoped n53298 Ndtor) true None
          Unspecified 16 8)))
    (Ddestructor (* std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::(anonymous struct)::~(anonymous struct)() *) n53301
      (Build_Dtor n53298 CC_C exception_spec.NoThrow (Some Defaulted)))
    (Dconstructor (* std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::__split_buffer(size_type, size_type, __alloc_rr &) *) n53302
      (Build_Ctor n9668 (("__cap", Tulong) :: ("__start", Tulong) :: ("__a", t3268) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined ((
              (Build_Initializer (@InitIndirect (((Nrecord_by_field "__cap_"), n53298) :: nil) (field_name.Id "__cap_"))
                (Ecast (Cnull2ptr t2016) Enull)) ::
              (Build_Initializer (@InitIndirect (((Nrecord_by_field "__cap_"), n53298) :: nil) (field_name.Id "__padding1_84_"))
                (Econstructor n43387 nil (Tnamed n50680))) ::
              (Build_Initializer (@InitIndirect (((Nrecord_by_field "__cap_"), n53298) :: nil) (field_name.Id "__alloc_")) (Evar "__a" t3268)) ::
              (Build_Initializer (@InitIndirect (((Nrecord_by_field "__cap_"), n53298) :: nil) (field_name.Id "__padding2_84_"))
                (Econstructor n50876 nil (Tnamed n50875))) :: nil),
            (Sseq (
                (Sif None None
                  (Ebinop Beq
                    (Ecast Cl2r (Evar "__cap" Tulong))
                    (Ecast (Cintegral Tulong) (Eint 0%Z Tint)) Tbool)
                  (Sseq (
                      (Sexpr
                        (Eassign
                          (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__first_") false t2016))
                          (Ecast (Cnull2ptr t2016) Enull) t2016)) :: nil))
                  (Sseq (
                      (Sdecl (
                          (Dvar "__allocation" (Tnamed n51394)
                            (Some
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n51450
                                    (Tfunction type CC_C Ar_Definite (Tnamed n51394) (t28517 :: Tulong :: nil))))
                                (
                                  (Emember false
                                    (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (Nrecord_by_field "__cap_") false t30042)) (Field (field_name.Id "__alloc_") false t522)) ::
                                  (Ecast Cl2r (Evar "__cap" Tulong)) :: nil)))) :: nil)) ::
                      (Sexpr
                        (Eassign
                          (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__first_") false t2016))
                          (Ecast Cl2r
                            (Emember false (Evar "__allocation" (Tnamed n51394)) (Field (field_name.Id "ptr") false t443))) t2016)) ::
                      (Sexpr
                        (Eassign (Evar "__cap" Tulong)
                          (Ecast Cl2r
                            (Emember false (Evar "__allocation" (Tnamed n51394)) (Field (field_name.Id "count") false Tulong))) Tulong)) :: nil))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__begin_") false t2016))
                    (Ecast Cl2r
                      (Eassign
                        (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__end_") false t2016))
                        (Ebinop Badd
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__first_") false t2016)))
                          (Ecast Cl2r (Evar "__start" Tulong)) t2016) t2016)) t2016)) ::
                (Sexpr
                  (Eassign
                    (Emember false
                      (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (Nrecord_by_field "__cap_") false t30042)) (Field (field_name.Id "__cap_") false t2016))
                    (Ebinop Badd
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__first_") false t2016)))
                      (Ecast Cl2r (Evar "__cap" Tulong)) t2016) t2016)) :: nil)))))))
    (Ddestructor (* std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::~__split_buffer() *) n53303
      (Build_Dtor n9668 CC_C exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n53304, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid nil))) (Ethis (Tptr (Tnamed n9668))) nil)) ::
                (Sif None None
                  (Ecast Cptr2bool
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__first_") false t2016))))
                  (Sexpr
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n43381 t23070))
                      (
                        (Emember false
                          (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (Nrecord_by_field "__cap_") false t30042)) (Field (field_name.Id "__alloc_") false t522)) ::
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__first_") false t2016))) ::
                        (Emember_call true
                          (inl (n53305, Direct,
                              (Tfunction type CC_C Ar_Definite Tulong nil)))
                          (Ecast (Cnoop (Tptr (Qconst (Tnamed n9668)))) (Ethis (Tptr (Tnamed n9668)))) nil) :: nil))) Sskip) :: nil))))))
    (Dmethod (* std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::clear() *) n53304 false
      (Build_Method Tvoid n9668 QM nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n53306, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2016 :: nil)))) (Ethis (Tptr (Tnamed n9668))) (
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__begin_") false t2016))) :: nil))) :: nil))))))
    (Dmethod (* std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::capacity() const *) n53305 false
      (Build_Method Tulong n9668 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis (Tptr (Qconst (Tnamed n9668)))) (Field (Nrecord_by_field "__cap_") false t30042)) (Field (field_name.Id "__cap_") false t2016)))
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Qconst (Tnamed n9668)))) (Field (field_name.Id "__first_") false t2016))) Tlong)))) :: nil))))))
    (Dmethod (* std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::__destruct_at_end(pointer) *) n53306 false
      (Build_Method Tvoid n9668 QM (("__new_last", t2016) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n53307, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2016 :: t4253 :: nil)))) (Ethis (Tptr (Tnamed n9668))) (
                      (Ecast Cl2r (Evar "__new_last" t2016)) ::
                      (Econstructor n13057 nil t4253) :: nil))) :: nil))))))
    (Dmethod (* std::__split_buffer<CaDiCaL::Level, std::allocator<CaDiCaL::Level> &>::__destruct_at_end(pointer, false_type) *) n53307 false
      (Build_Method Tvoid n9668 QM (("__new_last", t2016) :: ((localname.anon 1), t4253) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Swhile None
                  (Ebinop Bneq
                    (Ecast Cl2r (Evar "__new_last" t2016))
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__end_") false t2016))) Tbool)
                  (Sexpr
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n43423 t23107))
                      (
                        (Emember false
                          (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (Nrecord_by_field "__cap_") false t30042)) (Field (field_name.Id "__alloc_") false t522)) ::
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n43395 t23079))
                          (
                            (Ecast Cl2r
                              (Epredec
                                (Emember true (Ethis (Tptr (Tnamed n9668))) (Field (field_name.Id "__end_") false t2016)) t2016)) :: nil)) :: nil)))) :: nil))))))
    (Dvariable (* CaDiCaL::invalid_heap_position *) n55613 (Qconst Tuint)
      (global_init.Init
        (Ebinop Badd
          (Ebinop Bmul
            (Ecast (Cintegral Tuint) (Eint 2147483647%Z Tint)) (Eint 2%Z Tuint) Tuint) (Eint 1%Z Tuint) Tuint)))
    (Dstruct (* CaDiCaL::heap<CaDiCaL::score_smaller> *) n55611
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "array") t1039 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "pos") t1039 false None
              (Build_LayoutInfo 192)) ::
            (mkMember (field_name.Id "less") t3686 false None
              (Build_LayoutInfo 384)) :: nil) (nil) (nil) (Nscoped n55611 Ndtor) false None
          Standard 56 8)))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::index(unsigned int) *) n55612 false
      (Build_Method t536 n55611 QM (("e", Tuint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Ebinop Bge
                    (Ecast (Cintegral Tulong)
                      (Ecast Cl2r (Evar "e" Tuint)))
                    (Emember_call false
                      (inl (n41615, Direct,
                          (Tfunction type CC_C Ar_Definite Tulong nil)))
                      (Ecast (Cnoop (Tref (Qconst t1039)))
                        (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "pos") false t1039))) nil) Tbool)
                  (Sexpr
                    (Emember_call false
                      (inl (n41636, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: t2212 :: nil))))
                      (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "pos") false t1039)) (
                        (Ebinop Badd
                          (Ecast (Cintegral Tulong) (Eint 1%Z Tint))
                          (Ecstyle_cast (Cnoop Tulong) Tulong
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r (Evar "e" Tuint)))) Tulong) :: (Eglobal n55613 (Qconst Tuint)) :: nil))) Sskip) ::
                (Sdecl (
                    (Dvar "res" t536
                      (Some
                        (Eoperator_member_call OOSubscript n41625 Direct t31574 (
                            (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "pos") false t1039)) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r (Evar "e" Tuint))) :: nil)))) :: nil)) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val (Evar "res" t536)) :: nil))))))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::has_left(unsigned int) *) n55614 false
      (Build_Method Tbool n55611 QM (("e", Tuint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Blt
                    (Ebinop Badd
                      (Ebinop Bmul
                        (Ecstyle_cast (Cnoop Tulong) Tulong
                          (Ecast (Cintegral Tulong) (Eint 2%Z Tint)))
                        (Ecast (Cintegral Tulong)
                          (Ecast Cl2r
                            (Emember_call true
                              (inl (n55612, Direct,
                                  (Tfunction type CC_C Ar_Definite t536 (Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                                (Ecast Cl2r (Evar "e" Tuint)) :: nil)))) Tulong)
                      (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) Tulong)
                    (Emember_call true
                      (inl (n55615, Direct,
                          (Tfunction type CC_C Ar_Definite Tulong nil)))
                      (Ecast (Cnoop (Tptr (Qconst (Tnamed n55611)))) (Ethis (Tptr (Tnamed n55611)))) nil) Tbool)) :: nil))))))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::has_right(unsigned int) *) n55616 false
      (Build_Method Tbool n55611 QM (("e", Tuint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Blt
                    (Ebinop Badd
                      (Ebinop Bmul
                        (Ecstyle_cast (Cnoop Tulong) Tulong
                          (Ecast (Cintegral Tulong) (Eint 2%Z Tint)))
                        (Ecast (Cintegral Tulong)
                          (Ecast Cl2r
                            (Emember_call true
                              (inl (n55612, Direct,
                                  (Tfunction type CC_C Ar_Definite t536 (Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                                (Ecast Cl2r (Evar "e" Tuint)) :: nil)))) Tulong)
                      (Ecast (Cintegral Tulong) (Eint 2%Z Tint)) Tulong)
                    (Emember_call true
                      (inl (n55615, Direct,
                          (Tfunction type CC_C Ar_Definite Tulong nil)))
                      (Ecast (Cnoop (Tptr (Qconst (Tnamed n55611)))) (Ethis (Tptr (Tnamed n55611)))) nil) Tbool)) :: nil))))))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::left(unsigned int) *) n55617 false
      (Build_Method Tuint n55611 QM (("e", Tuint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r
                    (Eoperator_member_call OOSubscript n41625 Direct t31574 (
                        (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "array") false t1039)) ::
                        (Ecast (Cintegral Tulong)
                          (Ebinop Badd
                            (Ebinop Bmul
                              (Ecast (Cintegral Tuint) (Eint 2%Z Tint))
                              (Ecast Cl2r
                                (Emember_call true
                                  (inl (n55612, Direct,
                                      (Tfunction type CC_C Ar_Definite t536 (Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                                    (Ecast Cl2r (Evar "e" Tuint)) :: nil))) Tuint)
                            (Ecast (Cintegral Tuint) (Eint 1%Z Tint)) Tuint)) :: nil)))) :: nil))))))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::right(unsigned int) *) n55618 false
      (Build_Method Tuint n55611 QM (("e", Tuint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r
                    (Eoperator_member_call OOSubscript n41625 Direct t31574 (
                        (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "array") false t1039)) ::
                        (Ecast (Cintegral Tulong)
                          (Ebinop Badd
                            (Ebinop Bmul
                              (Ecast (Cintegral Tuint) (Eint 2%Z Tint))
                              (Ecast Cl2r
                                (Emember_call true
                                  (inl (n55612, Direct,
                                      (Tfunction type CC_C Ar_Definite t536 (Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                                    (Ecast Cl2r (Evar "e" Tuint)) :: nil))) Tuint)
                            (Ecast (Cintegral Tuint) (Eint 2%Z Tint)) Tuint)) :: nil)))) :: nil))))))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::exchange(unsigned int, unsigned int) *) n55619 false
      (Build_Method Tvoid n55611 QM (("a", Tuint) :: ("b", Tuint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "i" t536
                      (Some
                        (Emember_call true
                          (inl (n55612, Direct,
                              (Tfunction type CC_C Ar_Definite t536 (Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                            (Ecast Cl2r (Evar "a" Tuint)) :: nil)))) ::
                    (Dvar "j" t536
                      (Some
                        (Emember_call true
                          (inl (n55612, Direct,
                              (Tfunction type CC_C Ar_Definite t536 (Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                            (Ecast Cl2r (Evar "b" Tuint)) :: nil)))) :: nil)) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30246 t31576))
                    (
                      (Eoperator_member_call OOSubscript n41625 Direct t31574 (
                          (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "array") false t1039)) ::
                          (Ecast (Cintegral Tulong)
                            (Ecast Cl2r (Evar "i" t536))) :: nil)) ::
                      (Eoperator_member_call OOSubscript n41625 Direct t31574 (
                          (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "array") false t1039)) ::
                          (Ecast (Cintegral Tulong)
                            (Ecast Cl2r (Evar "j" t536))) :: nil)) :: nil))) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30246 t31576))
                    ((Evar "i" t536) :: (Evar "j" t536) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::down(unsigned int) *) n55620 false
      (Build_Method Tvoid n55611 QM (("e", Tuint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Swhile None
                  (Emember_call true
                    (inl (n55614, Direct,
                        (Tfunction type CC_C Ar_Definite Tbool (Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                      (Ecast Cl2r (Evar "e" Tuint)) :: nil))
                  (Sseq (
                      (Sdecl (
                          (Dvar "c" Tuint
                            (Some
                              (Emember_call true
                                (inl (n55617, Direct, t25843)) (Ethis (Tptr (Tnamed n55611))) (
                                  (Ecast Cl2r (Evar "e" Tuint)) :: nil)))) :: nil)) ::
                      (Sif None None
                        (Emember_call true
                          (inl (n55616, Direct,
                              (Tfunction type CC_C Ar_Definite Tbool (Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                            (Ecast Cl2r (Evar "e" Tuint)) :: nil))
                        (Sseq (
                            (Sdecl (
                                (Dvar "r" Tuint
                                  (Some
                                    (Emember_call true
                                      (inl (n55618, Direct, t25843)) (Ethis (Tptr (Tnamed n55611))) (
                                        (Ecast Cl2r (Evar "e" Tuint)) :: nil)))) :: nil)) ::
                            (Sif None None
                              (Eoperator_member_call OOCall n55621 Direct t31578 (
                                  (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "less") false t3686)) ::
                                  (Ecast Cl2r (Evar "c" Tuint)) ::
                                  (Ecast Cl2r (Evar "r" Tuint)) :: nil))
                              (Sexpr
                                (Eassign (Evar "c" Tuint)
                                  (Ecast Cl2r (Evar "r" Tuint)) Tuint)) Sskip) :: nil)) Sskip) ::
                      (Sif None None
                        (Eunop Unot
                          (Eoperator_member_call OOCall n55621 Direct t31578 (
                              (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "less") false t3686)) ::
                              (Ecast Cl2r (Evar "e" Tuint)) ::
                              (Ecast Cl2r (Evar "c" Tuint)) :: nil)) Tbool) Sbreak Sskip) ::
                      (Sexpr
                        (Emember_call true
                          (inl (n55619, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid (Tuint :: Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                            (Ecast Cl2r (Evar "e" Tuint)) ::
                            (Ecast Cl2r (Evar "c" Tuint)) :: nil))) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::check() *) n55622 false
      (Build_Method Tvoid n55611 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (nil))))))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::size() const *) n55615 false
      (Build_Method Tulong n55611 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Emember_call false
                    (inl (n41615, Direct,
                        (Tfunction type CC_C Ar_Definite Tulong nil)))
                    (Emember true (Ethis (Tptr (Qconst (Tnamed n55611)))) (Field (field_name.Id "array") false t1039)) nil)) :: nil))))))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::front() const *) n55623 false
      (Build_Method Tuint n55611 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r
                    (Eoperator_member_call OOSubscript n41626 Direct t31580 (
                        (Emember true (Ethis (Tptr (Qconst (Tnamed n55611)))) (Field (field_name.Id "array") false t1039)) ::
                        (Ecast (Cintegral Tulong) (Eint 0%Z Tint)) :: nil)))) :: nil))))))
    (Dmethod (* CaDiCaL::heap<CaDiCaL::score_smaller>::pop_front() *) n55624 false
      (Build_Method Tuint n55611 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "res" Tuint
                      (Some
                        (Ecast Cl2r
                          (Eoperator_member_call OOSubscript n41625 Direct t31574 (
                              (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "array") false t1039)) ::
                              (Ecast (Cintegral Tulong) (Eint 0%Z Tint)) :: nil))))) ::
                    (Dvar "last" Tuint
                      (Some
                        (Ecast Cl2r
                          (Emember_call false
                            (inl (n41627, Direct,
                                (Tfunction type CC_C Ar_Definite (Tref Tuint) nil)))
                            (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "array") false t1039)) nil)))) :: nil)) ::
                (Sif None None
                  (Ebinop Bgt
                    (Emember_call true
                      (inl (n55615, Direct,
                          (Tfunction type CC_C Ar_Definite Tulong nil)))
                      (Ecast (Cnoop (Tptr (Qconst (Tnamed n55611)))) (Ethis (Tptr (Tnamed n55611)))) nil)
                    (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) Tbool)
                  (Sexpr
                    (Emember_call true
                      (inl (n55619, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (Tuint :: Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                        (Ecast Cl2r (Evar "res" Tuint)) ::
                        (Ecast Cl2r (Evar "last" Tuint)) :: nil))) Sskip) ::
                (Sexpr
                  (Eassign
                    (Emember_call true
                      (inl (n55612, Direct,
                          (Tfunction type CC_C Ar_Definite t536 (Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                        (Ecast Cl2r (Evar "res" Tuint)) :: nil))
                    (Ecast Cl2r (Eglobal n55613 (Qconst Tuint))) Tuint)) ::
                (Sexpr
                  (Emember_call false
                    (inl (n41630, Direct, t18364))
                    (Emember true (Ethis (Tptr (Tnamed n55611))) (Field (field_name.Id "array") false t1039)) nil)) ::
                (Sif None None
                  (Ebinop Bgt
                    (Emember_call true
                      (inl (n55615, Direct,
                          (Tfunction type CC_C Ar_Definite Tulong nil)))
                      (Ecast (Cnoop (Tptr (Qconst (Tnamed n55611)))) (Ethis (Tptr (Tnamed n55611)))) nil)
                    (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) Tbool)
                  (Sexpr
                    (Emember_call true
                      (inl (n55620, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (Tuint :: nil)))) (Ethis (Tptr (Tnamed n55611))) (
                        (Ecast Cl2r (Evar "last" Tuint)) :: nil))) Sskip) ::
                (Sexpr
                  (Emember_call true
                    (inl (n55622, Direct, t18364)) (Ethis (Tptr (Tnamed n55611))) nil)) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "res" Tuint))) :: nil))))))
    (Dstruct (* CaDiCaL::Flags *) n666
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "bits") Tuint false None
              (Build_LayoutInfo 0)) :: nil) (nil) (nil) (Nscoped n666 Ndtor) true None
          Standard 4 4)))
    (Denum (* CaDiCaL::Flags::(unnamed enum) *) n56162 Tuint ("UNUSED" :: "DECLARED" :: "ACTIVE" :: "FIXED" :: "ELIMINATED" :: "SUBSTITUTED" :: "PURE" :: nil))
    (Denum_constant (* CaDiCaL::Flags::UNUSED *) n56165 n56162 Tuint (inr 0%Z)
      (Some
        (Ecast (Cintegral Tuint) (Eint 0%Z Tint))))
    (Dvariable (* CaDiCaL::Flags::STATUS_SHIFT *) n56158 (Qconst Tuint)
      (global_init.Init (Eint 25%Z Tuint)))
    (Dvariable (* CaDiCaL::Flags::MASK3 *) n56159 (Qconst Tuint)
      (global_init.Init (Eint 7%Z Tuint)))
    (Dmethod (* CaDiCaL::Flags::get_field(unsigned int, uint32_t) const *) n56083 false
      (Build_Method Tuint n666 QC (("shift", Tuint) :: ("mask", Tuint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Band
                    (Ebinop Bshr
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Qconst t413))) (Field (field_name.Id "bits") false Tuint)))
                      (Ecast Cl2r (Evar "shift" Tuint)) Tuint)
                    (Ecast Cl2r (Evar "mask" Tuint)) Tuint)) :: nil))))))
    (Dmethod (* CaDiCaL::Flags::status() const *) n56157 false
      (Build_Method Tuint n666 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Emember_call true
                    (inl (n56083, Direct,
                        (Tfunction type CC_C Ar_Definite Tuint (Tuint :: Tuint :: nil)))) (Ethis (Tptr (Qconst t413))) (
                      (Ecast Cl2r (Eglobal n56158 (Qconst Tuint))) ::
                      (Ecast Cl2r (Eglobal n56159 (Qconst Tuint))) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Flags::unused() const *) n56164 false
      (Build_Method Tbool n666 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Beq
                    (Emember_call true
                      (inl (n56157, Direct,
                          (Tfunction type CC_C Ar_Definite Tuint nil))) (Ethis (Tptr (Qconst t413))) nil)
                    (Ecast (Cintegral Tuint) (Eenum_const n56162 "UNUSED")) Tbool)) :: nil))))))
    (Dstruct (* CaDiCaL::Level *) n691
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "decision") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "trail") Tint false None
              (Build_LayoutInfo 32)) ::
            (mkMember (field_name.Id "seen") t31986 false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n691 Ndtor) true None
          Standard 16 4)))
    (Dstruct (* CaDiCaL::Level::(unnamed struct) *) n56219
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "count") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "trail") Tint false None
              (Build_LayoutInfo 32)) :: nil) (nil) (nil) (Nscoped n56219 Ndtor) true None
          POD 8 4)))
    (Dconstructor (* CaDiCaL::Level::(unnamed struct)::(unnamed struct)() *) n56220
      (Build_Ctor n56219 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor (* CaDiCaL::Level::(unnamed struct)::(unnamed struct)((unnamed struct) &&) *) n56223
      (Build_Ctor n56219 (((localname.anon 0), t31992) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "count"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t31987)) t31992 (Evar (localname.anon 0) t31992)) (Field (field_name.Id "count") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "trail"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t31987)) t31992 (Evar (localname.anon 0) t31992)) (Field (field_name.Id "trail") false Tint)))) :: nil),
            (Sseq (nil)))))))
    (Ddestructor (* CaDiCaL::Level::(unnamed struct)::~(unnamed struct)() *) n56225
      (Build_Dtor n56219 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dmethod (* CaDiCaL::Level::reset() *) n56226 false
      (Build_Method Tvoid n691 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember false
                      (Emember true (Ethis t443) (Field (field_name.Id "seen") false t31986)) (Field (field_name.Id "count") false Tint)) (Eint 0%Z Tint) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember false
                      (Emember true (Ethis t443) (Field (field_name.Id "seen") false t31986)) (Field (field_name.Id "trail") false Tint)) (Eint 2147483647%Z Tint) Tint)) :: nil))))))
    (Dconstructor (* CaDiCaL::Level::Level(int, int) *) n56227
      (Build_Ctor n691 (("d", Tint) :: ("t", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined ((
              (Build_Initializer (InitField (field_name.Id "decision"))
                (Ecast Cl2r (Evar "d" Tint))) ::
              (Build_Initializer (InitField (field_name.Id "trail"))
                (Ecast Cl2r (Evar "t" Tint))) ::
              (Build_Initializer (InitField (field_name.Id "seen"))
                (Econstructor n56220 nil t31986)) :: nil),
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n56226, Direct, t18364)) (Ethis t443) nil)) :: nil)))))))
    (Dconstructor (* CaDiCaL::Level::Level(Level &&) *) n56231
      (Build_Ctor n691 (((localname.anon 0), t31996) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "decision"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t31993)) t31996 (Evar (localname.anon 0) t31996)) (Field (field_name.Id "decision") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "trail"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t31993)) t31996 (Evar (localname.anon 0) t31996)) (Field (field_name.Id "trail") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "seen"))
                (Econstructor n56223 (
                    (Emember false
                      (Estatic_cast (Cnoop (Trv_ref t31993)) t31996 (Evar (localname.anon 0) t31996)) (Field (field_name.Id "seen") false t31986)) :: nil) t31986)) :: nil),
            (Sseq (nil)))))))
    (Ddestructor (* CaDiCaL::Level::~Level() *) n37181
      (Build_Dtor n691 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct (* CaDiCaL::Options *) n12101
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "internal") t3941 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__start_of_options__") Tint false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "arena") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 96)) ::
            (mkMember (field_name.Id "arenacompact") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 128)) ::
            (mkMember (field_name.Id "arenasort") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 160)) ::
            (mkMember (field_name.Id "arenatype") Tint false
              (Some (Eint 3%Z Tint))
              (Build_LayoutInfo 192)) ::
            (mkMember (field_name.Id "backbone") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 224)) ::
            (mkMember (field_name.Id "backboneeffort") Tint false
              (Some (Eint 20%Z Tint))
              (Build_LayoutInfo 256)) ::
            (mkMember (field_name.Id "backbonemaxrounds") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4652007308841189376%Z)))
              (Build_LayoutInfo 288)) ::
            (mkMember (field_name.Id "backbonerounds") Tint false
              (Some (Eint 100%Z Tint))
              (Build_LayoutInfo 320)) ::
            (mkMember (field_name.Id "backbonethresh") Tint false
              (Some (Eint 5%Z Tint))
              (Build_LayoutInfo 352)) ::
            (mkMember (field_name.Id "binary") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 384)) ::
            (mkMember (field_name.Id "block") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 416)) ::
            (mkMember (field_name.Id "blockmaxclslim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4681608360884174848%Z)))
              (Build_LayoutInfo 448)) ::
            (mkMember (field_name.Id "blockminclslim") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 480)) ::
            (mkMember (field_name.Id "blockocclim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 512)) ::
            (mkMember (field_name.Id "bump") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 544)) ::
            (mkMember (field_name.Id "bumpreason") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 576)) ::
            (mkMember (field_name.Id "bumpreasondepth") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 608)) ::
            (mkMember (field_name.Id "bumpreasonlimit") Tint false
              (Some (Eint 10%Z Tint))
              (Build_LayoutInfo 640)) ::
            (mkMember (field_name.Id "bumpreasonrate") Tint false
              (Some (Eint 100%Z Tint))
              (Build_LayoutInfo 672)) ::
            (mkMember (field_name.Id "check") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 704)) ::
            (mkMember (field_name.Id "checkassumptions") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 736)) ::
            (mkMember (field_name.Id "checkconstraint") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 768)) ::
            (mkMember (field_name.Id "checkfailed") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 800)) ::
            (mkMember (field_name.Id "checkfrozen") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 832)) ::
            (mkMember (field_name.Id "checkproof") Tint false
              (Some (Eint 3%Z Tint))
              (Build_LayoutInfo 864)) ::
            (mkMember (field_name.Id "checkwitness") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 896)) ::
            (mkMember (field_name.Id "chrono") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 928)) ::
            (mkMember (field_name.Id "chronoalways") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 960)) ::
            (mkMember (field_name.Id "chronolevelim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 992)) ::
            (mkMember (field_name.Id "chronoreusetrail") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1024)) ::
            (mkMember (field_name.Id "compact") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1056)) ::
            (mkMember (field_name.Id "compactint") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4656510908468559872%Z)))
              (Build_LayoutInfo 1088)) ::
            (mkMember (field_name.Id "compactlim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 1120)) ::
            (mkMember (field_name.Id "compactmin") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 1152)) ::
            (mkMember (field_name.Id "condition") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 1184)) ::
            (mkMember (field_name.Id "conditioneffort") Tint false
              (Some (Eint 100%Z Tint))
              (Build_LayoutInfo 1216)) ::
            (mkMember (field_name.Id "conditionint") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4666723172467343360%Z)))
              (Build_LayoutInfo 1248)) ::
            (mkMember (field_name.Id "conditionmaxeff") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4711630319722168320%Z)))
              (Build_LayoutInfo 1280)) ::
            (mkMember (field_name.Id "conditionmaxrat") Tint false
              (Some (Eint 100%Z Tint))
              (Build_LayoutInfo 1312)) ::
            (mkMember (field_name.Id "conditionmineff") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 1344)) ::
            (mkMember (field_name.Id "congruence") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1376)) ::
            (mkMember (field_name.Id "congruenceand") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1408)) ::
            (mkMember (field_name.Id "congruenceandarity") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4696837146684686336%Z)))
              (Build_LayoutInfo 1440)) ::
            (mkMember (field_name.Id "congruenceanddummy") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1472)) ::
            (mkMember (field_name.Id "congruencebinaries") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1504)) ::
            (mkMember (field_name.Id "congruenceite") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1536)) ::
            (mkMember (field_name.Id "congruencexor") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1568)) ::
            (mkMember (field_name.Id "congruencexorarity") Tint false
              (Some (Eint 4%Z Tint))
              (Build_LayoutInfo 1600)) ::
            (mkMember (field_name.Id "congruencexorcounts") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1632)) ::
            (mkMember (field_name.Id "cover") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 1664)) ::
            (mkMember (field_name.Id "covereffort") Tint false
              (Some (Eint 4%Z Tint))
              (Build_LayoutInfo 1696)) ::
            (mkMember (field_name.Id "covermaxclslim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4681608360884174848%Z)))
              (Build_LayoutInfo 1728)) ::
            (mkMember (field_name.Id "covermaxeff") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4726483295884279808%Z)))
              (Build_LayoutInfo 1760)) ::
            (mkMember (field_name.Id "coverminclslim") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 1792)) ::
            (mkMember (field_name.Id "covermineff") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 1824)) ::
            (mkMember (field_name.Id "decompose") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1856)) ::
            (mkMember (field_name.Id "decomposerounds") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 1888)) ::
            (mkMember (field_name.Id "deduplicate") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1920)) ::
            (mkMember (field_name.Id "deduplicateallinit") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 1952)) ::
            (mkMember (field_name.Id "eagersubsume") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 1984)) ::
            (mkMember (field_name.Id "eagersubsumelim") Tint false
              (Some (Eint 20%Z Tint))
              (Build_LayoutInfo 2016)) ::
            (mkMember (field_name.Id "elevate") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 2048)) ::
            (mkMember (field_name.Id "elim") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2080)) ::
            (mkMember (field_name.Id "elimaggressiveGC") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 2112)) ::
            (mkMember (field_name.Id "elimands") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2144)) ::
            (mkMember (field_name.Id "elimbackward") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2176)) ::
            (mkMember (field_name.Id "elimboundmax") Tint false
              (Some (Eint 16%Z Tint))
              (Build_LayoutInfo 2208)) ::
            (mkMember (field_name.Id "elimboundmin") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 2240)) ::
            (mkMember (field_name.Id "elimclslim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 2272)) ::
            (mkMember (field_name.Id "elimdef") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 2304)) ::
            (mkMember (field_name.Id "elimdefcores") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2336)) ::
            (mkMember (field_name.Id "elimdefticks") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4686111960511545344%Z)))
              (Build_LayoutInfo 2368)) ::
            (mkMember (field_name.Id "elimeffort") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4652007308841189376%Z)))
              (Build_LayoutInfo 2400)) ::
            (mkMember (field_name.Id "elimequivs") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2432)) ::
            (mkMember (field_name.Id "elimfactor") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2464)) ::
            (mkMember (field_name.Id "elimint") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4656510908468559872%Z)))
              (Build_LayoutInfo 2496)) ::
            (mkMember (field_name.Id "elimites") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2528)) ::
            (mkMember (field_name.Id "elimlimited") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2560)) ::
            (mkMember (field_name.Id "elimmaxeff") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4746175415993761792%Z)))
              (Build_LayoutInfo 2592)) ::
            (mkMember (field_name.Id "elimmineff") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4711630319722168320%Z)))
              (Build_LayoutInfo 2624)) ::
            (mkMember (field_name.Id "elimocclim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 2656)) ::
            (mkMember (field_name.Id "elimprod") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2688)) ::
            (mkMember (field_name.Id "elimrounds") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 2720)) ::
            (mkMember (field_name.Id "elimsubst") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2752)) ::
            (mkMember (field_name.Id "elimsum") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2784)) ::
            (mkMember (field_name.Id "elimxorlim") Tint false
              (Some (Eint 5%Z Tint))
              (Build_LayoutInfo 2816)) ::
            (mkMember (field_name.Id "elimxors") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 2848)) ::
            (mkMember (field_name.Id "emadecisions") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4681608360884174848%Z)))
              (Build_LayoutInfo 2880)) ::
            (mkMember (field_name.Id "emagluefast") Tint false
              (Some (Eint 33%Z Tint))
              (Build_LayoutInfo 2912)) ::
            (mkMember (field_name.Id "emaglueslow") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4681608360884174848%Z)))
              (Build_LayoutInfo 2944)) ::
            (mkMember (field_name.Id "emajump") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4681608360884174848%Z)))
              (Build_LayoutInfo 2976)) ::
            (mkMember (field_name.Id "emalevel") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4681608360884174848%Z)))
              (Build_LayoutInfo 3008)) ::
            (mkMember (field_name.Id "emasize") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4681608360884174848%Z)))
              (Build_LayoutInfo 3040)) ::
            (mkMember (field_name.Id "ematrailfast") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 3072)) ::
            (mkMember (field_name.Id "ematrailslow") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4681608360884174848%Z)))
              (Build_LayoutInfo 3104)) ::
            (mkMember (field_name.Id "exteagerreasons") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 3136)) ::
            (mkMember (field_name.Id "exteagerrecalc") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3168)) ::
            (mkMember (field_name.Id "exttracecalls") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3200)) ::
            (mkMember (field_name.Id "factor") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 3232)) ::
            (mkMember (field_name.Id "factorbound") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3264)) ::
            (mkMember (field_name.Id "factorboundelim") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 3296)) ::
            (mkMember (field_name.Id "factorbumpheap") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3328)) ::
            (mkMember (field_name.Id "factorbumpqueue") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3360)) ::
            (mkMember (field_name.Id "factorcandrounds") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 3392)) ::
            (mkMember (field_name.Id "factorcheck") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3424)) ::
            (mkMember (field_name.Id "factordelay") Tint false
              (Some (Eint 4%Z Tint))
              (Build_LayoutInfo 3456)) ::
            (mkMember (field_name.Id "factoreffort") Tint false
              (Some (Eint 75%Z Tint))
              (Build_LayoutInfo 3488)) ::
            (mkMember (field_name.Id "factorelim") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3520)) ::
            (mkMember (field_name.Id "factoriniticks") Tint false
              (Some (Eint 300%Z Tint))
              (Build_LayoutInfo 3552)) ::
            (mkMember (field_name.Id "factorredundant") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 3584)) ::
            (mkMember (field_name.Id "factorschedule") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 3616)) ::
            (mkMember (field_name.Id "factorsize") Tint false
              (Some (Eint 20%Z Tint))
              (Build_LayoutInfo 3648)) ::
            (mkMember (field_name.Id "factorthresh") Tint false
              (Some (Eint 7%Z Tint))
              (Build_LayoutInfo 3680)) ::
            (mkMember (field_name.Id "factorxor") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3712)) ::
            (mkMember (field_name.Id "factorxorite") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3744)) ::
            (mkMember (field_name.Id "factorxorrand") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3776)) ::
            (mkMember (field_name.Id "factorxorsave") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3808)) ::
            (mkMember (field_name.Id "fastelim") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3840)) ::
            (mkMember (field_name.Id "fastelimbound") Tint false
              (Some (Eint 8%Z Tint))
              (Build_LayoutInfo 3872)) ::
            (mkMember (field_name.Id "fastelimclslim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 3904)) ::
            (mkMember (field_name.Id "fastelimfactor") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 3936)) ::
            (mkMember (field_name.Id "fastelimocclim") Tint false
              (Some (Eint 100%Z Tint))
              (Build_LayoutInfo 3968)) ::
            (mkMember (field_name.Id "fastelimrounds") Tint false
              (Some (Eint 4%Z Tint))
              (Build_LayoutInfo 4000)) ::
            (mkMember (field_name.Id "flush") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 4032)) ::
            (mkMember (field_name.Id "flushfactor") Tint false
              (Some (Eint 3%Z Tint))
              (Build_LayoutInfo 4064)) ::
            (mkMember (field_name.Id "flushint") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4681608360884174848%Z)))
              (Build_LayoutInfo 4096)) ::
            (mkMember (field_name.Id "forcephase") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 4128)) ::
            (mkMember (field_name.Id "frat") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 4160)) ::
            (mkMember (field_name.Id "glueassumptions") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 4192)) ::
            (mkMember (field_name.Id "idrup") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 4224)) ::
            (mkMember (field_name.Id "ilb") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 4256)) ::
            (mkMember (field_name.Id "incdecay") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4288)) ::
            (mkMember (field_name.Id "incdecayint") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4696837146684686336%Z)))
              (Build_LayoutInfo 4320)) ::
            (mkMember (field_name.Id "inprobeint") Tint false
              (Some (Eint 100%Z Tint))
              (Build_LayoutInfo 4352)) ::
            (mkMember (field_name.Id "inprobing") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4384)) ::
            (mkMember (field_name.Id "inprocessing") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4416)) ::
            (mkMember (field_name.Id "instantiate") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 4448)) ::
            (mkMember (field_name.Id "instantiateclslim") Tint false
              (Some (Eint 3%Z Tint))
              (Build_LayoutInfo 4480)) ::
            (mkMember (field_name.Id "instantiateocclim") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4512)) ::
            (mkMember (field_name.Id "instantiateonce") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4544)) ::
            (mkMember (field_name.Id "lidrup") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 4576)) ::
            (mkMember (field_name.Id "lrat") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 4608)) ::
            (mkMember (field_name.Id "lucky") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4640)) ::
            (mkMember (field_name.Id "luckyassumptions") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4672)) ::
            (mkMember (field_name.Id "luckyearly") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4704)) ::
            (mkMember (field_name.Id "luckylate") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4736)) ::
            (mkMember (field_name.Id "luckylimitpercls") Tint false
              (Some (Eint 8%Z Tint))
              (Build_LayoutInfo 4768)) ::
            (mkMember (field_name.Id "luckymininterval") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4681608360884174848%Z)))
              (Build_LayoutInfo 4800)) ::
            (mkMember (field_name.Id "luckyrandom") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 4832)) ::
            (mkMember (field_name.Id "luckyrounds") Tint false
              (Some (Eint 10%Z Tint))
              (Build_LayoutInfo 4864)) ::
            (mkMember (field_name.Id "minimize") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4896)) ::
            (mkMember (field_name.Id "minimizedepth") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4652007308841189376%Z)))
              (Build_LayoutInfo 4928)) ::
            (mkMember (field_name.Id "minimizeticks") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 4960)) ::
            (mkMember (field_name.Id "modelalllits") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 4992)) ::
            (mkMember (field_name.Id "otfs") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5024)) ::
            (mkMember (field_name.Id "phase") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5056)) ::
            (mkMember (field_name.Id "preprocessinit") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4701340746312056832%Z)))
              (Build_LayoutInfo 5088)) ::
            (mkMember (field_name.Id "preprocesslight") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 5120)) ::
            (mkMember (field_name.Id "probe") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5152)) ::
            (mkMember (field_name.Id "probeeffort") Tint false
              (Some (Eint 8%Z Tint))
              (Build_LayoutInfo 5184)) ::
            (mkMember (field_name.Id "probehbr") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5216)) ::
            (mkMember (field_name.Id "probethresh") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 5248)) ::
            (mkMember (field_name.Id "profile") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 5280)) ::
            (mkMember (field_name.Id "radixsortlim") Tint false
              (Some (Eint 32%Z Tint))
              (Build_LayoutInfo 5312)) ::
            (mkMember (field_name.Id "randec") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5344)) ::
            (mkMember (field_name.Id "randecfocused") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5376)) ::
            (mkMember (field_name.Id "randecinit") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4652007308841189376%Z)))
              (Build_LayoutInfo 5408)) ::
            (mkMember (field_name.Id "randecint") Tint false
              (Some (Eint 500%Z Tint))
              (Build_LayoutInfo 5440)) ::
            (mkMember (field_name.Id "randeclength") Tint false
              (Some (Eint 10%Z Tint))
              (Build_LayoutInfo 5472)) ::
            (mkMember (field_name.Id "randecstable") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 5504)) ::
            (mkMember (field_name.Id "realtime") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 5536)) ::
            (mkMember (field_name.Id "recomputetier") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5568)) ::
            (mkMember (field_name.Id "reduce") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5600)) ::
            (mkMember (field_name.Id "reduceinit") Tint false
              (Some (Eint 300%Z Tint))
              (Build_LayoutInfo 5632)) ::
            (mkMember (field_name.Id "reduceint") Tint false
              (Some (Eint 25%Z Tint))
              (Build_LayoutInfo 5664)) ::
            (mkMember (field_name.Id "reduceopt") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5696)) ::
            (mkMember (field_name.Id "reducetarget") Tint false
              (Some (Eint 75%Z Tint))
              (Build_LayoutInfo 5728)) ::
            (mkMember (field_name.Id "reducetier1glue") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 5760)) ::
            (mkMember (field_name.Id "reducetier2glue") Tint false
              (Some (Eint 6%Z Tint))
              (Build_LayoutInfo 5792)) ::
            (mkMember (field_name.Id "reluctant") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5824)) ::
            (mkMember (field_name.Id "reluctantint") Tint false
              (Some (Eint 1024%Z Tint))
              (Build_LayoutInfo 5856)) ::
            (mkMember (field_name.Id "reluctantmax") Tint false
              (Some (Eint 1048576%Z Tint))
              (Build_LayoutInfo 5888)) ::
            (mkMember (field_name.Id "rephase") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 5920)) ::
            (mkMember (field_name.Id "rephaseint") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4652007308841189376%Z)))
              (Build_LayoutInfo 5952)) ::
            (mkMember (field_name.Id "report") Tint false
              (Some
                (Ecast Cl2r (Eglobal (Nscoped n12101 (Nid "reportdefault")) Tint)))
              (Build_LayoutInfo 5984)) ::
            (mkMember (field_name.Id "reportall") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 6016)) ::
            (mkMember (field_name.Id "reportheader") Tint false
              (Some (Eint 19%Z Tint))
              (Build_LayoutInfo 6048)) ::
            (mkMember (field_name.Id "reportsolve") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 6080)) ::
            (mkMember (field_name.Id "reportsystem") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6112)) ::
            (mkMember (field_name.Id "restart") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6144)) ::
            (mkMember (field_name.Id "restartint") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 6176)) ::
            (mkMember (field_name.Id "restartmarginfocused") Tint false
              (Some (Eint 10%Z Tint))
              (Build_LayoutInfo 6208)) ::
            (mkMember (field_name.Id "restartmarginstable") Tint false
              (Some (Eint 25%Z Tint))
              (Build_LayoutInfo 6240)) ::
            (mkMember (field_name.Id "restartreusetrail") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6272)) ::
            (mkMember (field_name.Id "restoreall") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 6304)) ::
            (mkMember (field_name.Id "restoredefraglim") Tint false
              (Some (Eint 25%Z Tint))
              (Build_LayoutInfo 6336)) ::
            (mkMember (field_name.Id "score") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6368)) ::
            (mkMember (field_name.Id "scorefactor") Tint false
              (Some (Eint 950%Z Tint))
              (Build_LayoutInfo 6400)) ::
            (mkMember (field_name.Id "seed") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 6432)) ::
            (mkMember (field_name.Id "shrink") Tint false
              (Some (Eint 3%Z Tint))
              (Build_LayoutInfo 6464)) ::
            (mkMember (field_name.Id "shrinkreap") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6496)) ::
            (mkMember (field_name.Id "shuffle") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 6528)) ::
            (mkMember (field_name.Id "shufflequeue") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6560)) ::
            (mkMember (field_name.Id "shufflerandom") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 6592)) ::
            (mkMember (field_name.Id "shufflescores") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6624)) ::
            (mkMember (field_name.Id "stabilize") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6656)) ::
            (mkMember (field_name.Id "stabilizeinit") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4652007308841189376%Z)))
              (Build_LayoutInfo 6688)) ::
            (mkMember (field_name.Id "stabilizeonly") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 6720)) ::
            (mkMember (field_name.Id "stats") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6752)) ::
            (mkMember (field_name.Id "stubbornIOfocused") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 6784)) ::
            (mkMember (field_name.Id "subsume") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6816)) ::
            (mkMember (field_name.Id "subsumebinlim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4666723172467343360%Z)))
              (Build_LayoutInfo 6848)) ::
            (mkMember (field_name.Id "subsumeclslim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 6880)) ::
            (mkMember (field_name.Id "subsumeeffort") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4652007308841189376%Z)))
              (Build_LayoutInfo 6912)) ::
            (mkMember (field_name.Id "subsumelimited") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 6944)) ::
            (mkMember (field_name.Id "subsumemaxeff") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4726483295884279808%Z)))
              (Build_LayoutInfo 6976)) ::
            (mkMember (field_name.Id "subsumemineff") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 7008)) ::
            (mkMember (field_name.Id "subsumeocclim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 7040)) ::
            (mkMember (field_name.Id "subsumestr") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 7072)) ::
            (mkMember (field_name.Id "sweep") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 7104)) ::
            (mkMember (field_name.Id "sweepclauses") Tint false
              (Some (Eint 1024%Z Tint))
              (Build_LayoutInfo 7136)) ::
            (mkMember (field_name.Id "sweepcomplete") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 7168)) ::
            (mkMember (field_name.Id "sweepcountbinary") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 7200)) ::
            (mkMember (field_name.Id "sweepdepth") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 7232)) ::
            (mkMember (field_name.Id "sweepeffort") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 7264)) ::
            (mkMember (field_name.Id "sweepfliprounds") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 7296)) ::
            (mkMember (field_name.Id "sweepmaxclauses") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4688897573220515840%Z)))
              (Build_LayoutInfo 7328)) ::
            (mkMember (field_name.Id "sweepmaxdepth") Tint false
              (Some (Eint 3%Z Tint))
              (Build_LayoutInfo 7360)) ::
            (mkMember (field_name.Id "sweepmaxvars") Tint false
              (Some (Eint 8192%Z Tint))
              (Build_LayoutInfo 7392)) ::
            (mkMember (field_name.Id "sweeprand") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 7424)) ::
            (mkMember (field_name.Id "sweepthresh") Tint false
              (Some (Eint 5%Z Tint))
              (Build_LayoutInfo 7456)) ::
            (mkMember (field_name.Id "sweepvars") Tint false
              (Some (Eint 256%Z Tint))
              (Build_LayoutInfo 7488)) ::
            (mkMember (field_name.Id "target") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 7520)) ::
            (mkMember (field_name.Id "terminateint") Tint false
              (Some (Eint 10%Z Tint))
              (Build_LayoutInfo 7552)) ::
            (mkMember (field_name.Id "ternary") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 7584)) ::
            (mkMember (field_name.Id "ternaryeffort") Tint false
              (Some (Eint 8%Z Tint))
              (Build_LayoutInfo 7616)) ::
            (mkMember (field_name.Id "ternarymaxadd") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4652007308841189376%Z)))
              (Build_LayoutInfo 7648)) ::
            (mkMember (field_name.Id "ternaryocclim") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 7680)) ::
            (mkMember (field_name.Id "ternaryrounds") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 7712)) ::
            (mkMember (field_name.Id "ternarythresh") Tint false
              (Some (Eint 6%Z Tint))
              (Build_LayoutInfo 7744)) ::
            (mkMember (field_name.Id "tier1limit") Tint false
              (Some (Eint 50%Z Tint))
              (Build_LayoutInfo 7776)) ::
            (mkMember (field_name.Id "tier1minglue") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 7808)) ::
            (mkMember (field_name.Id "tier2limit") Tint false
              (Some (Eint 90%Z Tint))
              (Build_LayoutInfo 7840)) ::
            (mkMember (field_name.Id "tier2minglue") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 7872)) ::
            (mkMember (field_name.Id "transred") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 7904)) ::
            (mkMember (field_name.Id "transredeffort") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4636737291354636288%Z)))
              (Build_LayoutInfo 7936)) ::
            (mkMember (field_name.Id "transredmaxeff") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4726483295884279808%Z)))
              (Build_LayoutInfo 7968)) ::
            (mkMember (field_name.Id "transredmineff") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 8000)) ::
            (mkMember (field_name.Id "varindexorder") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 8032)) ::
            (mkMember (field_name.Id "varinitswitch") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4696837146684686336%Z)))
              (Build_LayoutInfo 8064)) ::
            (mkMember (field_name.Id "varkeepname") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 8096)) ::
            (mkMember (field_name.Id "varprioritizefirst") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8128)) ::
            (mkMember (field_name.Id "varprioritizeswap") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 8160)) ::
            (mkMember (field_name.Id "varswitchscale") Tint false
              (Some (Eint 20%Z Tint))
              (Build_LayoutInfo 8192)) ::
            (mkMember (field_name.Id "verifiedkernel") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 8224)) ::
            (mkMember (field_name.Id "veripb") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 8256)) ::
            (mkMember (field_name.Id "vivify") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8288)) ::
            (mkMember (field_name.Id "vivifycalctier") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8320)) ::
            (mkMember (field_name.Id "vivifydemote") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 8352)) ::
            (mkMember (field_name.Id "vivifyeffort") Tint false
              (Some (Eint 50%Z Tint))
              (Build_LayoutInfo 8384)) ::
            (mkMember (field_name.Id "vivifyflush") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8416)) ::
            (mkMember (field_name.Id "vivifyinst") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 8448)) ::
            (mkMember (field_name.Id "vivifyirred") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8480)) ::
            (mkMember (field_name.Id "vivifyirredbumpdel") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8512)) ::
            (mkMember (field_name.Id "vivifyirredeff") Tint false
              (Some (Eint 3%Z Tint))
              (Build_LayoutInfo 8544)) ::
            (mkMember (field_name.Id "vivifyonce") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 8576)) ::
            (mkMember (field_name.Id "vivifyretry") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 8608)) ::
            (mkMember (field_name.Id "vivifyschedmax") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4662219572839972864%Z)))
              (Build_LayoutInfo 8640)) ::
            (mkMember (field_name.Id "vivifythresh") Tint false
              (Some (Eint 20%Z Tint))
              (Build_LayoutInfo 8672)) ::
            (mkMember (field_name.Id "vivifytier1") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8704)) ::
            (mkMember (field_name.Id "vivifytier1eff") Tint false
              (Some (Eint 4%Z Tint))
              (Build_LayoutInfo 8736)) ::
            (mkMember (field_name.Id "vivifytier2") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8768)) ::
            (mkMember (field_name.Id "vivifytier2eff") Tint false
              (Some (Eint 2%Z Tint))
              (Build_LayoutInfo 8800)) ::
            (mkMember (field_name.Id "vivifytier3") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8832)) ::
            (mkMember (field_name.Id "vivifytier3eff") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8864)) ::
            (mkMember (field_name.Id "walk") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8896)) ::
            (mkMember (field_name.Id "walkalgo") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 8928)) ::
            (mkMember (field_name.Id "walkbinarylimit") Tint false
              (Some (Eint 31%Z Tint))
              (Build_LayoutInfo 8960)) ::
            (mkMember (field_name.Id "walkddfwstrat") Tint false
              (Some (Eint 4%Z Tint))
              (Build_LayoutInfo 8992)) ::
            (mkMember (field_name.Id "walkeffort") Tint false
              (Some (Eint 80%Z Tint))
              (Build_LayoutInfo 9024)) ::
            (mkMember (field_name.Id "walkmaxeff") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4711630319722168320%Z)))
              (Build_LayoutInfo 9056)) ::
            (mkMember (field_name.Id "walkmineff") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 9088)) ::
            (mkMember (field_name.Id "walkmineffinit") Tint false
              (Some
                (Ecast (Cfloat2int Tint) (Efloat_of_bits float_type.Fdouble 4652007308841189376%Z)))
              (Build_LayoutInfo 9120)) ::
            (mkMember (field_name.Id "walknonstable") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 9152)) ::
            (mkMember (field_name.Id "walkredundant") Tint false
              (Some (Eint 0%Z Tint))
              (Build_LayoutInfo 9184)) ::
            (mkMember (field_name.Id "warmup") Tint false
              (Some (Eint 1%Z Tint))
              (Build_LayoutInfo 9216)) :: nil) (nil) (nil) (Nscoped n12101 Ndtor) true None
          Unspecified 1160 8)))
    (Dstruct (* CaDiCaL::Phases *) n56415
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "best") t1050 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "forced") t1050 false None
              (Build_LayoutInfo 192)) ::
            (mkMember (field_name.Id "prev") t1050 false None
              (Build_LayoutInfo 384)) ::
            (mkMember (field_name.Id "saved") t1050 false None
              (Build_LayoutInfo 576)) ::
            (mkMember (field_name.Id "target") t1050 false None
              (Build_LayoutInfo 768)) :: nil) (nil) (nil) (Nscoped n56415 Ndtor) false None
          Standard 120 8)))
    (Dstruct (* CaDiCaL::Link *) n11243
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "prev") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "next") Tint false None
              (Build_LayoutInfo 32)) :: nil) (nil) (nil) (Nscoped n11243 Ndtor) true None
          POD 8 4)))
    (Dstruct (* CaDiCaL::Queue *) n56437
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "first") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "last") Tint false None
              (Build_LayoutInfo 32)) ::
            (mkMember (field_name.Id "unassigned") Tint false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "bumped") Tlonglong false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n56437 Ndtor) true None
          Standard 24 8)))
    (Dstruct (* CaDiCaL::Random *) n56457
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "state") Tulonglong false None
              (Build_LayoutInfo 0)) :: nil) (nil) (nil) (Nscoped n56457 Ndtor) true None
          Standard 8 8)))
    (Dmethod (* CaDiCaL::Random::add(uint64_t) *) n56458 false
      (Build_Method Tvoid n56457 QM (("a", Tulonglong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r
                        (Eassign_op Badd
                          (Emember true (Ethis t32231) (Field (field_name.Id "state") false Tulonglong))
                          (Ecast Cl2r (Evar "a" Tulonglong)) Tulonglong))) Tbool)
                  (Sexpr
                    (Eassign
                      (Emember true (Ethis t32231) (Field (field_name.Id "state") false Tulonglong))
                      (Ecast (Cintegral Tulonglong) (Eint 1%Z Tint)) Tulonglong)) Sskip) ::
                (Sexpr
                  (Emember_call true
                    (inl (n56459, Direct,
                        (Tfunction type CC_C Ar_Definite Tulonglong nil))) (Ethis t32231) nil)) :: nil))))))
    (Dconstructor (* CaDiCaL::Random::Random(uint64_t) *) n56460
      (Build_Ctor n56457 (("seed", Tulonglong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined ((
              (Build_Initializer (InitField (field_name.Id "state"))
                (Ecast Cl2r (Evar "seed" Tulonglong))) :: nil),
            (Sseq (nil)))))))
    (Dmethod (* CaDiCaL::Random::operator+=(uint64_t) *) n56464 false
      (Build_Method Tvoid n56457 QM (("a", Tulonglong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n56458, Direct, t32429)) (Ethis t32231) (
                      (Ecast Cl2r (Evar "a" Tulonglong)) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Random::next() *) n56459 false
      (Build_Method Tulonglong n56457 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Eassign_op Bmul
                    (Emember true (Ethis t32231) (Field (field_name.Id "state") false Tulonglong))
                    (Ecast (Cintegral Tulonglong) (Eint 6364136223846793005%Z Tulong)) Tulonglong)) ::
                (Sexpr
                  (Eassign_op Badd
                    (Emember true (Ethis t32231) (Field (field_name.Id "state") false Tulonglong))
                    (Ecast (Cintegral Tulonglong) (Eint 1442695040888963407%Z Tulong)) Tulonglong)) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r
                    (Emember true (Ethis t32231) (Field (field_name.Id "state") false Tulonglong)))) :: nil))))))
    (Ddestructor (* CaDiCaL::Random::~Random() *) n56473
      (Build_Dtor n56457 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct (* CaDiCaL::score_smaller *) n11388
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "internal") t32246 false None
              (Build_LayoutInfo 0)) :: nil) (nil) (nil) (Nscoped n11388 Ndtor) true None
          Standard 8 8)))
    (Dstruct (* CaDiCaL::Stats *) n56551
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "internal") t3978 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "api_init") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "api_reset") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 128)) ::
            (mkMember (field_name.Id "api_vars") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 192)) ::
            (mkMember (field_name.Id "api_val") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 256)) ::
            (mkMember (field_name.Id "api_declare_var") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 320)) ::
            (mkMember (field_name.Id "api_declare_vars") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 384)) ::
            (mkMember (field_name.Id "api_resize") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 448)) ::
            (mkMember (field_name.Id "api_set") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 512)) ::
            (mkMember (field_name.Id "api_set_long_option") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 576)) ::
            (mkMember (field_name.Id "api_optimize") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 640)) ::
            (mkMember (field_name.Id "api_limit") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 704)) ::
            (mkMember (field_name.Id "api_configure") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 768)) ::
            (mkMember (field_name.Id "api_add") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 832)) ::
            (mkMember (field_name.Id "api_constrain") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 896)) ::
            (mkMember (field_name.Id "api_assume") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 960)) ::
            (mkMember (field_name.Id "api_lookahead") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1024)) ::
            (mkMember (field_name.Id "api_generate_cubes") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1088)) ::
            (mkMember (field_name.Id "api_reset_assumptions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1152)) ::
            (mkMember (field_name.Id "api_propagate_assumptions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1216)) ::
            (mkMember (field_name.Id "api_implied") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1280)) ::
            (mkMember (field_name.Id "api_solve") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1344)) ::
            (mkMember (field_name.Id "api_simplify") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1408)) ::
            (mkMember (field_name.Id "api_flip") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1472)) ::
            (mkMember (field_name.Id "api_flippable") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1536)) ::
            (mkMember (field_name.Id "api_failed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1600)) ::
            (mkMember (field_name.Id "api_constraint_failed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1664)) ::
            (mkMember (field_name.Id "api_fixed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1728)) ::
            (mkMember (field_name.Id "api_phase") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1792)) ::
            (mkMember (field_name.Id "api_unphase") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1856)) ::
            (mkMember (field_name.Id "api_active") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1920)) ::
            (mkMember (field_name.Id "api_redundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 1984)) ::
            (mkMember (field_name.Id "api_irredundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2048)) ::
            (mkMember (field_name.Id "api_freeze") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2112)) ::
            (mkMember (field_name.Id "api_melt") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2176)) ::
            (mkMember (field_name.Id "api_frozen") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2240)) ::
            (mkMember (field_name.Id "api_trace_proof") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2304)) ::
            (mkMember (field_name.Id "api_flush_proof_trace") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2368)) ::
            (mkMember (field_name.Id "api_close_proof_trace") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2432)) ::
            (mkMember (field_name.Id "api_conclude") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2496)) ::
            (mkMember (field_name.Id "api_stats") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2560)) ::
            (mkMember (field_name.Id "api_resources") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2624)) ::
            (mkMember (field_name.Id "api_dump") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2688)) ::
            (mkMember (field_name.Id "api_observed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2752)) ::
            (mkMember (field_name.Id "api_is_decision") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2816)) ::
            (mkMember (field_name.Id "api_connect_propagator") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2880)) ::
            (mkMember (field_name.Id "api_disconnect_propagator") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 2944)) ::
            (mkMember (field_name.Id "api_connect_proof_tracer") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3008)) ::
            (mkMember (field_name.Id "api_disconnect_proof_tracer") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3072)) ::
            (mkMember (field_name.Id "api_connect_fixed_listener") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3136)) ::
            (mkMember (field_name.Id "api_disconnect_fixed_listener") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3200)) ::
            (mkMember (field_name.Id "api_connect_learner") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3264)) ::
            (mkMember (field_name.Id "api_disconnect_learner") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3328)) ::
            (mkMember (field_name.Id "api_connect_terminator") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3392)) ::
            (mkMember (field_name.Id "api_disconnect_terminator") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3456)) ::
            (mkMember (field_name.Id "api_observe") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3520)) ::
            (mkMember (field_name.Id "api_unobserve") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3584)) ::
            (mkMember (field_name.Id "api_reset_observed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3648)) ::
            (mkMember (field_name.Id "api_force_backtrack") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3712)) ::
            (mkMember (field_name.Id "api_is_witness") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3776)) ::
            (mkMember (field_name.Id "api_force_unassign") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3840)) ::
            (mkMember (field_name.Id "api_read_dimacs") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3904)) ::
            (mkMember (field_name.Id "api_read_solution") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 3968)) ::
            (mkMember (field_name.Id "api_write_dimacs") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4032)) ::
            (mkMember (field_name.Id "api_write_extension") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4096)) ::
            (mkMember (field_name.Id "api_copy") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4160)) ::
            (mkMember (field_name.Id "api_traverse_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4224)) ::
            (mkMember (field_name.Id "api_traverse_constraint") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4288)) ::
            (mkMember (field_name.Id "api_traverse_witness_forward") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4352)) ::
            (mkMember (field_name.Id "api_traverse_witness_backward") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4416)) ::
            (mkMember (field_name.Id "backbone_phases") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4480)) ::
            (mkMember (field_name.Id "backbone_probes") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4544)) ::
            (mkMember (field_name.Id "backbone_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4608)) ::
            (mkMember (field_name.Id "backbone_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4672)) ::
            (mkMember (field_name.Id "backtracked") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4736)) ::
            (mkMember (field_name.Id "blocked") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4800)) ::
            (mkMember (field_name.Id "blocked_candidates") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4864)) ::
            (mkMember (field_name.Id "blocked_pure_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4928)) ::
            (mkMember (field_name.Id "blocked_pure_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 4992)) ::
            (mkMember (field_name.Id "blocked_resolutions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5056)) ::
            (mkMember (field_name.Id "blockings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5120)) ::
            (mkMember (field_name.Id "clause_improved_glue") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5184)) ::
            (mkMember (field_name.Id "clause_promoted_tier1") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 5248)) ::
            (mkMember (field_name.Id "clause_promoted_tier2") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 5312)) ::
            (mkMember (field_name.Id "clause_recompute_glue") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5376)) ::
            (mkMember (field_name.Id "clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5440)) ::
            (mkMember (field_name.Id "clauses_irredundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5504)) ::
            (mkMember (field_name.Id "clauses_now_irr") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5568)) ::
            (mkMember (field_name.Id "clauses_now_red") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5632)) ::
            (mkMember (field_name.Id "clauses_now_total") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5696)) ::
            (mkMember (field_name.Id "clauses_redundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5760)) ::
            (mkMember (field_name.Id "collected") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5824)) ::
            (mkMember (field_name.Id "collections") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5888)) ::
            (mkMember (field_name.Id "compacts") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 5952)) ::
            (mkMember (field_name.Id "condition_active") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6016)) ::
            (mkMember (field_name.Id "condition_candidates") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6080)) ::
            (mkMember (field_name.Id "conditioned") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6144)) ::
            (mkMember (field_name.Id "conditioned_assign") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6208)) ::
            (mkMember (field_name.Id "conditioned_autarky") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6272)) ::
            (mkMember (field_name.Id "conditioned_cond") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6336)) ::
            (mkMember (field_name.Id "conditioned_initial") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6400)) ::
            (mkMember (field_name.Id "conditionings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6464)) ::
            (mkMember (field_name.Id "condition_pre_assign") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6528)) ::
            (mkMember (field_name.Id "condition_pre_autarky") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6592)) ::
            (mkMember (field_name.Id "condition_pre_cond") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6656)) ::
            (mkMember (field_name.Id "condition_propagated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6720)) ::
            (mkMember (field_name.Id "conflicts") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6784)) ::
            (mkMember (field_name.Id "conflicts_chrono") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6848)) ::
            (mkMember (field_name.Id "congruence_ands") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6912)) ::
            (mkMember (field_name.Id "congruence_dummy_ands") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 6976)) ::
            (mkMember (field_name.Id "congruence_gates") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 7040)) ::
            (mkMember (field_name.Id "congruence_gates_and") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7104)) ::
            (mkMember (field_name.Id "congruence_gates_ite") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7168)) ::
            (mkMember (field_name.Id "congruence_gates_xor") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7232)) ::
            (mkMember (field_name.Id "congruence_ites") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 7296)) ::
            (mkMember (field_name.Id "congruence_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 7360)) ::
            (mkMember (field_name.Id "congruence_rw_ands") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7424)) ::
            (mkMember (field_name.Id "congruence_rw_ites") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7488)) ::
            (mkMember (field_name.Id "congruence_rw_xors") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7552)) ::
            (mkMember (field_name.Id "congruence_simp_ands") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7616)) ::
            (mkMember (field_name.Id "congruence_simp_ites") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7680)) ::
            (mkMember (field_name.Id "congruence_simplified") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7744)) ::
            (mkMember (field_name.Id "congruence_simp_xors") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7808)) ::
            (mkMember (field_name.Id "congruence_subsumed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 7872)) ::
            (mkMember (field_name.Id "congruence_trite") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 7936)) ::
            (mkMember (field_name.Id "congruence_unary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8000)) ::
            (mkMember (field_name.Id "congruence_unary_and") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 8064)) ::
            (mkMember (field_name.Id "congruence_unary_ite") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 8128)) ::
            (mkMember (field_name.Id "congruence_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8192)) ::
            (mkMember (field_name.Id "congruence_xors") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8256)) ::
            (mkMember (field_name.Id "congruent") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8320)) ::
            (mkMember (field_name.Id "cover_asymmetric") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8384)) ::
            (mkMember (field_name.Id "cover_blocked") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8448)) ::
            (mkMember (field_name.Id "coverings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8512)) ::
            (mkMember (field_name.Id "cover_total") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8576)) ::
            (mkMember (field_name.Id "decision_random") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8640)) ::
            (mkMember (field_name.Id "decision_random_phase") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8704)) ::
            (mkMember (field_name.Id "decisions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8768)) ::
            (mkMember (field_name.Id "decision_searched") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8832)) ::
            (mkMember (field_name.Id "decompositions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8896)) ::
            (mkMember (field_name.Id "deduplicated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 8960)) ::
            (mkMember (field_name.Id "deduplicate_init") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9024)) ::
            (mkMember (field_name.Id "deduplicate_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9088)) ::
            (mkMember (field_name.Id "deduplicate_unary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9152)) ::
            (mkMember (field_name.Id "deduplications") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9216)) ::
            (mkMember (field_name.Id "eager_subsumed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9280)) ::
            (mkMember (field_name.Id "eager_subsumptions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9344)) ::
            (mkMember (field_name.Id "eliminate_and") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9408)) ::
            (mkMember (field_name.Id "eliminate_complete") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9472)) ::
            (mkMember (field_name.Id "eliminated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9536)) ::
            (mkMember (field_name.Id "eliminated_and") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9600)) ::
            (mkMember (field_name.Id "eliminated_defs") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9664)) ::
            (mkMember (field_name.Id "eliminate_def_check") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9728)) ::
            (mkMember (field_name.Id "eliminate_def_success") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9792)) ::
            (mkMember (field_name.Id "eliminate_def_ticks") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9856)) ::
            (mkMember (field_name.Id "eliminate_def_unit") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9920)) ::
            (mkMember (field_name.Id "eliminated_equivalent") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 9984)) ::
            (mkMember (field_name.Id "eliminated_ite") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10048)) ::
            (mkMember (field_name.Id "eliminated_xor") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10112)) ::
            (mkMember (field_name.Id "eliminate_equivalence") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10176)) ::
            (mkMember (field_name.Id "eliminate_fast_phases") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10240)) ::
            (mkMember (field_name.Id "eliminate_fast_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10304)) ::
            (mkMember (field_name.Id "eliminate_gates") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10368)) ::
            (mkMember (field_name.Id "eliminate_ite") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10432)) ::
            (mkMember (field_name.Id "eliminate_otf_str") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10496)) ::
            (mkMember (field_name.Id "eliminate_otf_sub") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10560)) ::
            (mkMember (field_name.Id "eliminate_phases") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10624)) ::
            (mkMember (field_name.Id "eliminate_resolved") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10688)) ::
            (mkMember (field_name.Id "eliminate_strength_bw") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10752)) ::
            (mkMember (field_name.Id "eliminate_substituted") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10816)) ::
            (mkMember (field_name.Id "eliminate_subsumed_bw") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10880)) ::
            (mkMember (field_name.Id "eliminate_tried") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 10944)) ::
            (mkMember (field_name.Id "eliminate_tried_res") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11008)) ::
            (mkMember (field_name.Id "eliminate_xor") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11072)) ::
            (mkMember (field_name.Id "eliminations") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11136)) ::
            (mkMember (field_name.Id "extensions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11200)) ::
            (mkMember (field_name.Id "extended") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11264)) ::
            (mkMember (field_name.Id "extend_clause_blocked") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11328)) ::
            (mkMember (field_name.Id "extend_clause_read") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11392)) ::
            (mkMember (field_name.Id "exttointchecked") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11456)) ::
            (mkMember (field_name.Id "exttointswitched") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11520)) ::
            (mkMember (field_name.Id "factor_added_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11584)) ::
            (mkMember (field_name.Id "factor_added_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11648)) ::
            (mkMember (field_name.Id "factored") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11712)) ::
            (mkMember (field_name.Id "factored_and") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11776)) ::
            (mkMember (field_name.Id "factored_eliminated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11840)) ::
            (mkMember (field_name.Id "factored_ite") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11904)) ::
            (mkMember (field_name.Id "factored_xor") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 11968)) ::
            (mkMember (field_name.Id "factorings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12032)) ::
            (mkMember (field_name.Id "factor_removed_irr") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12096)) ::
            (mkMember (field_name.Id "factor_removed_lits") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12160)) ::
            (mkMember (field_name.Id "factor_removed_red") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12224)) ::
            (mkMember (field_name.Id "failed_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12288)) ::
            (mkMember (field_name.Id "flush_hyper") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12352)) ::
            (mkMember (field_name.Id "flushings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12416)) ::
            (mkMember (field_name.Id "flush_learned") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12480)) ::
            (mkMember (field_name.Id "garbage_bytes") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12544)) ::
            (mkMember (field_name.Id "garbage_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12608)) ::
            (mkMember (field_name.Id "garbage_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12672)) ::
            (mkMember (field_name.Id "hbr_redundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12736)) ::
            (mkMember (field_name.Id "hbrs") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12800)) ::
            (mkMember (field_name.Id "hbr_sizes") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12864)) ::
            (mkMember (field_name.Id "hbr_subsuming") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12928)) ::
            (mkMember (field_name.Id "ilb_reuse_assumptions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 12992)) ::
            (mkMember (field_name.Id "ilb_reuse_levels") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13056)) ::
            (mkMember (field_name.Id "ilb_reuse_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13120)) ::
            (mkMember (field_name.Id "ilb_success") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13184)) ::
            (mkMember (field_name.Id "ilb_triggers") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13248)) ::
            (mkMember (field_name.Id "incremental_decay") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13312)) ::
            (mkMember (field_name.Id "inprobingphases") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13376)) ::
            (mkMember (field_name.Id "inprobingsuccess") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13440)) ::
            (mkMember (field_name.Id "instantiated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13504)) ::
            (mkMember (field_name.Id "instantiate_tried") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13568)) ::
            (mkMember (field_name.Id "instantiations") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13632)) ::
            (mkMember (field_name.Id "irredundant_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13696)) ::
            (mkMember (field_name.Id "learned_binaries") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13760)) ::
            (mkMember (field_name.Id "learned_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13824)) ::
            (mkMember (field_name.Id "learned_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13888)) ::
            (mkMember (field_name.Id "learned_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 13952)) ::
            (mkMember (field_name.Id "lucky") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14016)) ::
            (mkMember (field_name.Id "lucky_backward_one") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14080)) ::
            (mkMember (field_name.Id "lucky_backward_zero") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14144)) ::
            (mkMember (field_name.Id "lucky_constant_one") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14208)) ::
            (mkMember (field_name.Id "lucky_constant_zero") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14272)) ::
            (mkMember (field_name.Id "lucky_forward_one") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14336)) ::
            (mkMember (field_name.Id "lucky_forward_zero") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14400)) ::
            (mkMember (field_name.Id "lucky_random") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14464)) ::
            (mkMember (field_name.Id "lucky_tried") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14528)) ::
            (mkMember (field_name.Id "lucky_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14592)) ::
            (mkMember (field_name.Id "mark_block") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14656)) ::
            (mkMember (field_name.Id "mark_elim") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14720)) ::
            (mkMember (field_name.Id "mark_factor") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14784)) ::
            (mkMember (field_name.Id "mark_subsume") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14848)) ::
            (mkMember (field_name.Id "mark_ternary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14912)) ::
            (mkMember (field_name.Id "minimized") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 14976)) ::
            (mkMember (field_name.Id "otfs_strengthened") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15040)) ::
            (mkMember (field_name.Id "otfs_subsumed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15104)) ::
            (mkMember (field_name.Id "preprocessings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15168)) ::
            (mkMember (field_name.Id "probed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15232)) ::
            (mkMember (field_name.Id "probe_failed_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15296)) ::
            (mkMember (field_name.Id "probingrounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15360)) ::
            (mkMember (field_name.Id "propagations") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15424)) ::
            (mkMember (field_name.Id "propagations_backbone") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15488)) ::
            (mkMember (field_name.Id "propagations_cover") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15552)) ::
            (mkMember (field_name.Id "propagations_inst") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15616)) ::
            (mkMember (field_name.Id "propagations_probe") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15680)) ::
            (mkMember (field_name.Id "propagations_search") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15744)) ::
            (mkMember (field_name.Id "propagations_transred") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15808)) ::
            (mkMember (field_name.Id "propagations_vivify") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15872)) ::
            (mkMember (field_name.Id "recomputed_tiers") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 15936)) ::
            (mkMember (field_name.Id "reduced") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16000)) ::
            (mkMember (field_name.Id "reductions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16064)) ::
            (mkMember (field_name.Id "rephased") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16128)) ::
            (mkMember (field_name.Id "rephased_best") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16192)) ::
            (mkMember (field_name.Id "rephased_flipped") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16256)) ::
            (mkMember (field_name.Id "rephased_inverted") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16320)) ::
            (mkMember (field_name.Id "rephased_original") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16384)) ::
            (mkMember (field_name.Id "rephased_random") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16448)) ::
            (mkMember (field_name.Id "rephased_walk") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16512)) ::
            (mkMember (field_name.Id "restart") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16576)) ::
            (mkMember (field_name.Id "restart_levels") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16640)) ::
            (mkMember (field_name.Id "restart_stable") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16704)) ::
            (mkMember (field_name.Id "restorations") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16768)) ::
            (mkMember (field_name.Id "restored_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16832)) ::
            (mkMember (field_name.Id "restored_literals") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16896)) ::
            (mkMember (field_name.Id "restore_defrags") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 16960)) ::
            (mkMember (field_name.Id "reused") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17024)) ::
            (mkMember (field_name.Id "reused_levels") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17088)) ::
            (mkMember (field_name.Id "reused_stable") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17152)) ::
            (mkMember (field_name.Id "scores_rescored") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17216)) ::
            (mkMember (field_name.Id "scores_shuffled") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17280)) ::
            (mkMember (field_name.Id "searches") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17344)) ::
            (mkMember (field_name.Id "sections") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17408)) ::
            (mkMember (field_name.Id "shrunken") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17472)) ::
            (mkMember (field_name.Id "shrunken_minimize") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17536)) ::
            (mkMember (field_name.Id "stable_conflicts") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17600)) ::
            (mkMember (field_name.Id "stable_phases_current") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17664)) ::
            (mkMember (field_name.Id "stable_phases_total") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17728)) ::
            (mkMember (field_name.Id "strengthened") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17792)) ::
            (mkMember (field_name.Id "subsume_checks") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17856)) ::
            (mkMember (field_name.Id "subsume_checks_binary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17920)) ::
            (mkMember (field_name.Id "subsumed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 17984)) ::
            (mkMember (field_name.Id "subsumed_irredundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18048)) ::
            (mkMember (field_name.Id "subsumed_redundant") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18112)) ::
            (mkMember (field_name.Id "subsume_phases") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18176)) ::
            (mkMember (field_name.Id "subsume_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18240)) ::
            (mkMember (field_name.Id "subsume_tried") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18304)) ::
            (mkMember (field_name.Id "sweepings") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18368)) ::
            (mkMember (field_name.Id "sweep_bb_fixed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18432)) ::
            (mkMember (field_name.Id "sweep_bb_flip") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18496)) ::
            (mkMember (field_name.Id "sweep_bb_flipped") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18560)) ::
            (mkMember (field_name.Id "sweep_bb_solved") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18624)) ::
            (mkMember (field_name.Id "sweep_bb_solved_sat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18688)) ::
            (mkMember (field_name.Id "sweep_bb_solved_to") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18752)) ::
            (mkMember (field_name.Id "sweep_bb_solved_unsat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18816)) ::
            (mkMember (field_name.Id "sweep_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18880)) ::
            (mkMember (field_name.Id "sweep_completed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 18944)) ::
            (mkMember (field_name.Id "sweep_depth") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19008)) ::
            (mkMember (field_name.Id "sweep_environment") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19072)) ::
            (mkMember (field_name.Id "sweep_eq") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19136)) ::
            (mkMember (field_name.Id "sweep_eq_flip") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19200)) ::
            (mkMember (field_name.Id "sweep_eq_flipped") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19264)) ::
            (mkMember (field_name.Id "sweep_eq_solved") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19328)) ::
            (mkMember (field_name.Id "sweep_eq_solved_sat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19392)) ::
            (mkMember (field_name.Id "sweep_eq_solved_to") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19456)) ::
            (mkMember (field_name.Id "sweep_eq_solved_unsat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19520)) ::
            (mkMember (field_name.Id "sweep_solved") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19584)) ::
            (mkMember (field_name.Id "sweep_solved_sat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19648)) ::
            (mkMember (field_name.Id "sweep_solved_to") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19712)) ::
            (mkMember (field_name.Id "sweep_solved_unsat") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19776)) ::
            (mkMember (field_name.Id "sweep_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19840)) ::
            (mkMember (field_name.Id "sweep_variables") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19904)) ::
            (mkMember (field_name.Id "ternary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 19968)) ::
            (mkMember (field_name.Id "ternary_htrs") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20032)) ::
            (mkMember (field_name.Id "ternary_htrs_binary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20096)) ::
            (mkMember (field_name.Id "ternary_htrs_ternary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20160)) ::
            (mkMember (field_name.Id "ternary_resolutions") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20224)) ::
            (mkMember (field_name.Id "ticks") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20288)) ::
            (mkMember (field_name.Id "ticks_backbone") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20352)) ::
            (mkMember (field_name.Id "ticks_elim") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20416)) ::
            (mkMember (field_name.Id "ticks_fastelim") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20480)) ::
            (mkMember (field_name.Id "ticks_factor") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20544)) ::
            (mkMember (field_name.Id "ticks_probe") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20608)) ::
            (mkMember (field_name.Id "ticks_search_stable") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20672)) ::
            (mkMember (field_name.Id "ticks_search_unstable") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20736)) ::
            (mkMember (field_name.Id "ticks_sweep") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20800)) ::
            (mkMember (field_name.Id "ticks_ternary") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20864)) ::
            (mkMember (field_name.Id "ticks_vivify") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20928)) ::
            (mkMember (field_name.Id "ticks_walk") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 20992)) ::
            (mkMember (field_name.Id "ticks_walk_break") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 21056)) ::
            (mkMember (field_name.Id "ticks_walk_flip") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 21120)) ::
            (mkMember (field_name.Id "ticks_walk_flip_broke") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 21184)) ::
            (mkMember (field_name.Id "ticks_walk_flip_wl") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 21248)) ::
            (mkMember (field_name.Id "ticks_walk_pick") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 21312)) ::
            (mkMember (field_name.Id "transitive_clauses") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21376)) ::
            (mkMember (field_name.Id "transitive_rounds") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21440)) ::
            (mkMember (field_name.Id "transitive_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21504)) ::
            (mkMember (field_name.Id "up_cb") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21568)) ::
            (mkMember (field_name.Id "up_cb_add") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21632)) ::
            (mkMember (field_name.Id "up_cb_check_model") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21696)) ::
            (mkMember (field_name.Id "up_cb_decide") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21760)) ::
            (mkMember (field_name.Id "up_cb_decided") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21824)) ::
            (mkMember (field_name.Id "up_cb_decide_force_bt") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21888)) ::
            (mkMember (field_name.Id "up_cb_prop") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 21952)) ::
            (mkMember (field_name.Id "up_cb_prop_assign") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22016)) ::
            (mkMember (field_name.Id "up_cb_prop_clash") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22080)) ::
            (mkMember (field_name.Id "up_cb_prop_explain") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22144)) ::
            (mkMember (field_name.Id "up_learn") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 22208)) ::
            (mkMember (field_name.Id "up_learn_conflict") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22272)) ::
            (mkMember (field_name.Id "up_learn_elevating") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22336)) ::
            (mkMember (field_name.Id "up_learn_empty") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22400)) ::
            (mkMember (field_name.Id "up_learn_lazy_elevate") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22464)) ::
            (mkMember (field_name.Id "up_learn_out_of_order") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22528)) ::
            (mkMember (field_name.Id "up_learn_propagating") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22592)) ::
            (mkMember (field_name.Id "up_learn_satisfied") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22656)) ::
            (mkMember (field_name.Id "up_learn_unit") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 22720)) ::
            (mkMember (field_name.Id "variables_extension") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 22784)) ::
            (mkMember (field_name.Id "variables_original") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 22848)) ::
            (mkMember (field_name.Id "vars") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 22912)) ::
            (mkMember (field_name.Id "vars_active") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 22976)) ::
            (mkMember (field_name.Id "vars_all_elim") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23040)) ::
            (mkMember (field_name.Id "vars_all_elim_fast") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23104)) ::
            (mkMember (field_name.Id "vars_all_fixed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23168)) ::
            (mkMember (field_name.Id "vars_all_pure") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23232)) ::
            (mkMember (field_name.Id "vars_all_substituted") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23296)) ::
            (mkMember (field_name.Id "vars_bumped") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23360)) ::
            (mkMember (field_name.Id "vars_declared") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23424)) ::
            (mkMember (field_name.Id "vars_inactive") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23488)) ::
            (mkMember (field_name.Id "vars_now_eliminated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23552)) ::
            (mkMember (field_name.Id "vars_now_fixed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23616)) ::
            (mkMember (field_name.Id "vars_now_pure") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23680)) ::
            (mkMember (field_name.Id "vars_now_substituted") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23744)) ::
            (mkMember (field_name.Id "vars_reactivated") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23808)) ::
            (mkMember (field_name.Id "vars_unused") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23872)) ::
            (mkMember (field_name.Id "vivifications") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 23936)) ::
            (mkMember (field_name.Id "vivified") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 24000)) ::
            (mkMember (field_name.Id "vivified_irr") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24064)) ::
            (mkMember (field_name.Id "vivified_tier1") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24128)) ::
            (mkMember (field_name.Id "vivified_tier2") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24192)) ::
            (mkMember (field_name.Id "vivified_tier3") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24256)) ::
            (mkMember (field_name.Id "vivify_checks") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 24320)) ::
            (mkMember (field_name.Id "vivify_decisions") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24384)) ::
            (mkMember (field_name.Id "vivify_demote") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24448)) ::
            (mkMember (field_name.Id "vivify_flushed") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24512)) ::
            (mkMember (field_name.Id "vivify_implied") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24576)) ::
            (mkMember (field_name.Id "vivify_instantiated") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24640)) ::
            (mkMember (field_name.Id "vivify_reused") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24704)) ::
            (mkMember (field_name.Id "vivify_scheduled") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 24768)) ::
            (mkMember (field_name.Id "vivify_strength") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 24832)) ::
            (mkMember (field_name.Id "vivify_strength_irr") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 24896)) ::
            (mkMember (field_name.Id "vivify_strength_tier1") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 24960)) ::
            (mkMember (field_name.Id "vivify_strength_tier2") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 25024)) ::
            (mkMember (field_name.Id "vivify_strength_tier3") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 25088)) ::
            (mkMember (field_name.Id "vivify_subsumed") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25152)) ::
            (mkMember (field_name.Id "vivify_subsumed_irr") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 25216)) ::
            (mkMember (field_name.Id "vivify_subsumed_red") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 25280)) ::
            (mkMember (field_name.Id "vivify_units") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25344)) ::
            (mkMember (field_name.Id "walk") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25408)) ::
            (mkMember (field_name.Id "walk_broken") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 25472)) ::
            (mkMember (field_name.Id "walk_flips") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25536)) ::
            (mkMember (field_name.Id "walk_flips_reducing") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 25600)) ::
            (mkMember (field_name.Id "walk_flips_sideways") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 25664)) ::
            (mkMember (field_name.Id "walk_flips_transfer") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 25728)) ::
            (mkMember (field_name.Id "walk_improved") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25792)) ::
            (mkMember (field_name.Id "walk_warmup") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 25856)) ::
            (mkMember (field_name.Id "walk_warmup_conflicts") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 25920)) ::
            (mkMember (field_name.Id "walk_warmup_decision") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 25984)) ::
            (mkMember (field_name.Id "walk_warmup_dummy") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 26048)) ::
            (mkMember (field_name.Id "walk_warmup_propagate") t32267 false
              (Some
                (Ecast (Cctor t32267)
                  (Econstructor n56535 (
                      (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)) :: nil) t32267)))
              (Build_LayoutInfo 26112)) ::
            (mkMember (field_name.Id "weakened") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 26176)) ::
            (mkMember (field_name.Id "weakened_cube_cls") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 26240)) ::
            (mkMember (field_name.Id "weakened_lengths") Tlonglong false
              (Some
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))
              (Build_LayoutInfo 26304)) ::
            (mkMember (field_name.Id "time") t32274 false None
              (Build_LayoutInfo 26368)) ::
            (mkMember (field_name.Id "bump_used") t32275 false
              (Some
                (Einitlist (
                    (Ecast (Cintegral Tulonglong) (Eint 0%Z Tint)) ::
                    (Ecast (Cintegral Tulonglong) (Eint 0%Z Tint)) :: nil) None t32275))
              (Build_LayoutInfo 26496)) ::
            (mkMember (field_name.Id "used") t32276 false
              (Some
                (Einitlist (
                    (Econstructor n6104 nil t1105) ::
                    (Econstructor n6104 nil t1105) :: nil) None t32276))
              (Build_LayoutInfo 26624)) ::
            (mkMember (field_name.Id "walk_minimum") Tlonglong false None
              (Build_LayoutInfo 27008)) :: nil) (nil) (nil) (Nscoped n56551 Ndtor) false None
          Standard 3384 8)))
    (Dstruct (* CaDiCaL::Internal *) n56669
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "mode") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "tier1") t2103 false
              (Some
                (Einitlist ((Eint 2%Z Tint) :: (Eint 2%Z Tint) :: nil) None t2103))
              (Build_LayoutInfo 32)) ::
            (mkMember (field_name.Id "tier2") t2103 false
              (Some
                (Einitlist ((Eint 6%Z Tint) :: (Eint 6%Z Tint) :: nil) None t2103))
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
            (mkMember (field_name.Id "reluctant") t32239 false None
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
            (mkMember (field_name.Id "probehbr_chains") (Tnamed n7127) false None
              (Build_LayoutInfo 4032)) ::
            (mkMember (field_name.Id "lrat") Tbool false None
              (Build_LayoutInfo 4224)) ::
            (mkMember (field_name.Id "frat") Tbool false None
              (Build_LayoutInfo 4232)) ::
            (mkMember (field_name.Id "new_binary_since_dedup") Tbool false None
              (Build_LayoutInfo 4240)) ::
            (mkMember (field_name.Id "level") Tint false None
              (Build_LayoutInfo 4256)) ::
            (mkMember (field_name.Id "phases") t32187 false None
              (Build_LayoutInfo 4288)) ::
            (mkMember (field_name.Id "vals") t161 false None
              (Build_LayoutInfo 5248)) ::
            (mkMember (field_name.Id "marks") t1050 false None
              (Build_LayoutInfo 5312)) ::
            (mkMember (field_name.Id "frozentab") t1039 false None
              (Build_LayoutInfo 5504)) ::
            (mkMember (field_name.Id "i2e") t139 false None
              (Build_LayoutInfo 5696)) ::
            (mkMember (field_name.Id "relevanttab") t1039 false None
              (Build_LayoutInfo 5888)) ::
            (mkMember (field_name.Id "queue") t32211 false None
              (Build_LayoutInfo 6080)) ::
            (mkMember (field_name.Id "links") (Tnamed n11245) false None
              (Build_LayoutInfo 6272)) ::
            (mkMember (field_name.Id "score_inc") Tdouble false None
              (Build_LayoutInfo 6464)) ::
            (mkMember (field_name.Id "scores") (Tnamed n55611) false None
              (Build_LayoutInfo 6528)) ::
            (mkMember (field_name.Id "stab") (Tnamed n7203) false None
              (Build_LayoutInfo 6976)) ::
            (mkMember (field_name.Id "vtab") (Tnamed n7278) false None
              (Build_LayoutInfo 7168)) ::
            (mkMember (field_name.Id "parents") t139 false None
              (Build_LayoutInfo 7360)) ::
            (mkMember (field_name.Id "ftab") (Tnamed n7353) false None
              (Build_LayoutInfo 7552)) ::
            (mkMember (field_name.Id "btab") t395 false None
              (Build_LayoutInfo 7744)) ::
            (mkMember (field_name.Id "gtab") t395 false None
              (Build_LayoutInfo 7936)) ::
            (mkMember (field_name.Id "otab") (Tnamed n7427) false None
              (Build_LayoutInfo 8128)) ::
            (mkMember (field_name.Id "ptab") t139 false None
              (Build_LayoutInfo 8320)) ::
            (mkMember (field_name.Id "ntab") t1105 false None
              (Build_LayoutInfo 8512)) ::
            (mkMember (field_name.Id "big") (Tnamed n7501) false None
              (Build_LayoutInfo 8704)) ::
            (mkMember (field_name.Id "wtab") (Tnamed n7576) false None
              (Build_LayoutInfo 8896)) ::
            (mkMember (field_name.Id "conflict") t4007 false None
              (Build_LayoutInfo 9088)) ::
            (mkMember (field_name.Id "ignore") t4007 false None
              (Build_LayoutInfo 9152)) ::
            (mkMember (field_name.Id "dummy_binary") t4007 false None
              (Build_LayoutInfo 9216)) ::
            (mkMember (field_name.Id "external_reason") t4007 false None
              (Build_LayoutInfo 9280)) ::
            (mkMember (field_name.Id "newest_clause") t4007 false None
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
            (mkMember (field_name.Id "probe_reason") t4007 false None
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
            (mkMember (field_name.Id "reap") t32233 false None
              (Build_LayoutInfo 12224)) ::
            (mkMember (field_name.Id "sweep_schedule") t139 false None
              (Build_LayoutInfo 18752)) ::
            (mkMember (field_name.Id "randomized_deciding") Tulonglong false None
              (Build_LayoutInfo 18944)) ::
            (mkMember (field_name.Id "imports") t139 false None
              (Build_LayoutInfo 19008)) ::
            (mkMember (field_name.Id "citten") t32386 false None
              (Build_LayoutInfo 19200)) ::
            (mkMember (field_name.Id "verified_inc") t32388 false None
              (Build_LayoutInfo 19264)) ::
            (mkMember (field_name.Id "verified_inc_active") Tbool false None
              (Build_LayoutInfo 19328)) ::
            (mkMember (field_name.Id "verified_inc_cached_sat") Tbool false
              (Some (Ebool false))
              (Build_LayoutInfo 19336)) ::
            (mkMember (field_name.Id "verified_inc_add_signs") t1050 false None
              (Build_LayoutInfo 19392)) ::
            (mkMember (field_name.Id "num_assigned") Tulong false None
              (Build_LayoutInfo 19584)) ::
            (mkMember (field_name.Id "probes") t139 false None
              (Build_LayoutInfo 19648)) ::
            (mkMember (field_name.Id "control") (Tnamed n7650) false None
              (Build_LayoutInfo 19840)) ::
            (mkMember (field_name.Id "clauses") t419 false None
              (Build_LayoutInfo 20032)) ::
            (mkMember (field_name.Id "averages") t31497 false None
              (Build_LayoutInfo 20224)) ::
            (mkMember (field_name.Id "delay") t32389 false None
              (Build_LayoutInfo 25408)) ::
            (mkMember (field_name.Id "congruence_delay") t32035 false None
              (Build_LayoutInfo 25792)) ::
            (mkMember (field_name.Id "lim") t32020 false None
              (Build_LayoutInfo 25984)) ::
            (mkMember (field_name.Id "last") t32111 false None
              (Build_LayoutInfo 27584)) ::
            (mkMember (field_name.Id "inc") t32117 false None
              (Build_LayoutInfo 28928)) ::
            (mkMember (field_name.Id "delaying_vivify_irredundant") t32035 false None
              (Build_LayoutInfo 29376)) ::
            (mkMember (field_name.Id "delaying_sweep") t32035 false None
              (Build_LayoutInfo 29568)) ::
            (mkMember (field_name.Id "proof") t32390 false None
              (Build_LayoutInfo 29760)) ::
            (mkMember (field_name.Id "tracers") t1099 false None
              (Build_LayoutInfo 29824)) ::
            (mkMember (field_name.Id "file_tracers") t1102 false None
              (Build_LayoutInfo 30016)) ::
            (mkMember (field_name.Id "stat_tracers") (Tnamed n7723) false None
              (Build_LayoutInfo 30208)) ::
            (mkMember (field_name.Id "opts") t32165 false None
              (Build_LayoutInfo 30400)) ::
            (mkMember (field_name.Id "stats") t32283 false None
              (Build_LayoutInfo 39680)) ::
            (mkMember (field_name.Id "arena") t31465 false None
              (Build_LayoutInfo 66752)) ::
            (mkMember (field_name.Id "gc_moved") (Tnamed n9894) false None
              (Build_LayoutInfo 67584)) ::
            (mkMember (field_name.Id "error_message") t31948 false None
              (Build_LayoutInfo 67904)) ::
            (mkMember (field_name.Id "prefix") t2960 false None
              (Build_LayoutInfo 68096)) ::
            (mkMember (field_name.Id "internal") t32392 false None
              (Build_LayoutInfo 68288)) ::
            (mkMember (field_name.Id "external") t32394 false None
              (Build_LayoutInfo 68352)) ::
            (mkMember (field_name.Id "termination_forced") (Qvolatile Tbool) false None
              (Build_LayoutInfo 68416)) ::
            (mkMember (field_name.Id "vars") (Qconst t31882) false None
              (Build_LayoutInfo 68480)) ::
            (mkMember (field_name.Id "lits") (Qconst t31893) false None
              (Build_LayoutInfo 68544)) :: nil) (nil) (nil) (Nscoped n56669 Ndtor) false None
          Unspecified 8576 8)))
    (Dmethod (* CaDiCaL::Internal::link(int) *) n56689 false
      (Build_Method t31524 n56669 QM (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Eoperator_member_call OOSubscript n55555 Direct t32400 (
                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "links") false (Tnamed n11245))) ::
                      (Ecast (Cintegral Tulong)
                        (Emember_call true
                          (inl (n56681, Direct,
                              (Tfunction type CC_C Ar_Definite Tint (Tint :: nil))))
                          (Ecast (Cnoop (Tptr (Qconst (Tnamed n11229)))) (Ethis (Tptr (Tnamed n11229)))) (
                            (Ecast Cl2r (Evar "lit" Tint)) :: nil))) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::flags(int) *) n56690 false
      (Build_Method t31946 n56669 QM (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Eoperator_member_call OOSubscript n43223 Direct t32402 (
                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "ftab") false (Tnamed n7353))) ::
                      (Ecast (Cintegral Tulong)
                        (Emember_call true
                          (inl (n56681, Direct,
                              (Tfunction type CC_C Ar_Definite Tint (Tint :: nil))))
                          (Ecast (Cnoop (Tptr (Qconst (Tnamed n11229)))) (Ethis (Tptr (Tnamed n11229)))) (
                            (Ecast Cl2r (Evar "lit" Tint)) :: nil))) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::use_scores() const *) n56702 false
      (Build_Method Tbool n56669 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Eseqand
                    (Ecast Cint2bool
                      (Ecast Cl2r
                        (Emember false
                          (Emember true (Ethis (Tptr (Qconst (Tnamed n11229)))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "score") false Tint))))
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Qconst (Tnamed n11229)))) (Field (field_name.Id "stable") false Tbool))))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::val(int) const *) n56742 false
      (Build_Method Tschar n56669 QC (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r
                    (Esubscript
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Qconst (Tnamed n11229)))) (Field (field_name.Id "vals") false t161)))
                      (Ecast Cl2r (Evar "lit" Tint)) Tschar))) :: nil))))))
    (Dmethod (* CaDiCaL::score_smaller::operator()(unsigned int, unsigned int) *) n55621 false
      (Build_Method Tbool n11388 QM (("a", Tuint) :: ("b", Tuint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "s" Tdouble
                      (Some
                        (Ecast Cl2r
                          (Eoperator_member_call OOSubscript n43139 Direct t32404 (
                              (Emember true
                                (Ecast Cl2r
                                  (Emember true (Ethis t32250) (Field (field_name.Id "internal") false t32246))) (Field (field_name.Id "stab") false (Tnamed n7203))) ::
                              (Ecast (Cintegral Tulong)
                                (Ecast Cl2r (Evar "a" Tuint))) :: nil))))) :: nil)) ::
                (Sdecl (
                    (Dvar "t" Tdouble
                      (Some
                        (Ecast Cl2r
                          (Eoperator_member_call OOSubscript n43139 Direct t32404 (
                              (Emember true
                                (Ecast Cl2r
                                  (Emember true (Ethis t32250) (Field (field_name.Id "internal") false t32246))) (Field (field_name.Id "stab") false (Tnamed n7203))) ::
                              (Ecast (Cintegral Tulong)
                                (Ecast Cl2r (Evar "b" Tuint))) :: nil))))) :: nil)) ::
                (Sif None None
                  (Ebinop Blt
                    (Ecast Cl2r (Evar "s" Tdouble))
                    (Ecast Cl2r (Evar "t" Tdouble)) Tbool)
                  (Sreturn_val (Ebool true)) Sskip) ::
                (Sif None None
                  (Ebinop Bgt
                    (Ecast Cl2r (Evar "s" Tdouble))
                    (Ecast Cl2r (Evar "t" Tdouble)) Tbool)
                  (Sreturn_val (Ebool false)) Sskip) ::
                (Sreturn_val
                  (Ebinop Bgt
                    (Ecast Cl2r (Evar "a" Tuint))
                    (Ecast Cl2r (Evar "b" Tuint)) Tbool)) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::next_decision_variable_on_queue() *) n56754 false
      (Build_Method Tint n56669 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "searched" Tlonglong
                      (Some
                        (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))) :: nil)) ::
                (Sdecl (
                    (Dvar "res" Tint
                      (Some
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "queue") false t32211)) (Field (field_name.Id "unassigned") false Tint))))) :: nil)) ::
                (Swhile None
                  (Ecast Cint2bool
                    (Emember_call true
                      (inl (n56742, Direct,
                          (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                      (Ecast (Cnoop (Tptr (Qconst (Tnamed n11229)))) (Ethis (Tptr (Tnamed n11229)))) (
                        (Ecast Cl2r (Evar "res" Tint)) :: nil)))
                  (Sexpr
                    (Ecomma
                      (Eassign (Evar "res" Tint)
                        (Ecast Cl2r
                          (Emember false
                            (Emember_call true
                              (inl (n56689, Direct,
                                  (Tfunction type CC_C Ar_Definite t31524 (Tint :: nil)))) (Ethis (Tptr (Tnamed n11229))) (
                                (Ecast Cl2r (Evar "res" Tint)) :: nil)) (Field (field_name.Id "prev") false Tint))) Tint)
                      (Epostinc (Evar "searched" Tlonglong) Tlonglong)))) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r (Evar "searched" Tlonglong)))
                  (Sseq (
                      (Sexpr
                        (Eassign_op Badd
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "decision_searched") false Tlonglong))
                          (Ecast Cl2r (Evar "searched" Tlonglong)) Tlonglong)) ::
                      (Sexpr
                        (Emember_call true
                          (inl (n56722, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis (Tptr (Tnamed n11229))) (
                            (Ecast Cl2r (Evar "res" Tint)) :: nil))) :: nil)) Sskip) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "res" Tint))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::next_decision_variable_with_best_score() *) n56755 false
      (Build_Method Tint n56669 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "res" Tint
                      (Some (Eint 0%Z Tint))) :: nil)) ::
                (Sfor None None None None
                  (Sseq (
                      (Sexpr
                        (Eassign (Evar "res" Tint)
                          (Ecast (Cintegral Tint)
                            (Emember_call false
                              (inl (n55623, Direct,
                                  (Tfunction type CC_C Ar_Definite Tuint nil)))
                              (Ecast (Cnoop (Tref (Qconst (Tnamed n55611))))
                                (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "scores") false (Tnamed n55611)))) nil)) Tint)) ::
                      (Sif None None
                        (Eunop Unot
                          (Ecast Cint2bool
                            (Emember_call true
                              (inl (n56742, Direct,
                                  (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                              (Ecast (Cnoop (Tptr (Qconst (Tnamed n11229)))) (Ethis (Tptr (Tnamed n11229)))) (
                                (Ecast Cl2r (Evar "res" Tint)) :: nil))) Tbool) Sbreak Sskip) ::
                      (Sexpr
                        (Ecstyle_cast C2void Tvoid
                          (Emember_call false
                            (inl (n55624, Direct,
                                (Tfunction type CC_C Ar_Definite Tuint nil)))
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "scores") false (Tnamed n55611))) nil))) :: nil))) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "res" Tint))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::start_random_sequence() *) n56756 false
      (Build_Method Tvoid n56669 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r
                        (Emember false
                          (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "randec") false Tint)))) Tbool) Sreturn_void Sskip) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "count" (Qconst Tulonglong)
                      (Some
                        (Ecast (Cintegral (Qconst Tulonglong))
                          (Ecast Cl2r
                            (Epreinc
                              (Emember false
                                (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "decision_random_phase") false Tlonglong)) Tlonglong))))) :: nil)) ::
                (Sdecl (
                    (Dvar "length" (Qconst Tuint)
                      (Some
                        (Ecast (Cfloat2int (Qconst Tuint))
                          (Ebinop Bmul
                            (Ecast (Cint2float Tdouble)
                              (Ecast Cl2r
                                (Emember false
                                  (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "randeclength") false Tint))))
                            (Ecall
                              (Ecast Cfun2ptr (Eglobal n30398
                                  (Tfunction type CC_C Ar_Definite Tdouble (Tulonglong :: nil))))
                              (
                                (Ebinop Badd
                                  (Ecast Cl2r (Evar "count" (Qconst Tulonglong)))
                                  (Ecast (Cintegral Tulonglong) (Eint 10%Z Tint)) Tulonglong) :: nil)) Tdouble)))) :: nil)) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "randomized_deciding") false Tulonglong))
                    (Ecast (Cintegral Tulonglong)
                      (Ecast Cl2r (Evar "length" (Qconst Tuint)))) Tulonglong)) ::
                (Sdecl (
                    (Dvar "delta" (Qconst Tdouble)
                      (Some
                        (Ebinop Bmul
                          (Ecast (Cint2float Tdouble)
                            (Ecast Cl2r
                              (Emember false
                                (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "decision_random_phase") false Tlonglong))))
                          (Ecall
                            (Ecast Cfun2ptr (Eglobal n30399
                                (Tfunction type CC_C Ar_Definite Tdouble (Tlonglong :: nil))))
                            (
                              (Ecast Cl2r
                                (Emember false
                                  (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "decision_random_phase") false Tlonglong))) :: nil)) Tdouble))) :: nil)) ::
                (Sexpr
                  (Eassign
                    (Emember false
                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "lim") false t32020)) (Field (field_name.Id "random_decision") false Tlonglong))
                    (Ecast (Cfloat2int Tlonglong)
                      (Ebinop Badd
                        (Ecast (Cint2float Tdouble)
                          (Ecast Cl2r
                            (Emember false
                              (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "conflicts") false Tlonglong))))
                        (Ebinop Bmul
                          (Ecast Cl2r (Evar "delta" (Qconst Tdouble)))
                          (Ecast (Cint2float Tdouble)
                            (Ecast Cl2r
                              (Emember false
                                (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "randecint") false Tint)))) Tdouble) Tdouble)) Tlonglong)) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::next_random_decision() *) n56757 false
      (Build_Method Tint n56669 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r
                        (Emember false
                          (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "randec") false Tint)))) Tbool)
                  (Sreturn_val (Eint 0%Z Tint)) Sskip) ::
                (Sif None None
                  (Eseqand
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stable") false Tbool)))
                    (Eunop Unot
                      (Ecast Cint2bool
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "randecstable") false Tint)))) Tbool))
                  (Sreturn_val (Eint 0%Z Tint)) Sskip) ::
                (Sif None None
                  (Eseqand
                    (Eunop Unot
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stable") false Tbool))) Tbool)
                    (Eunop Unot
                      (Ecast Cint2bool
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "randecfocused") false Tint)))) Tbool))
                  (Sreturn_val (Eint 0%Z Tint)) Sskip) ::
                (Sif None None
                  (Ebinop Blt
                    (Ecast Cl2r
                      (Emember false
                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "conflicts") false Tlonglong)))
                    (Ecast Cl2r
                      (Emember false
                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "lim") false t32020)) (Field (field_name.Id "random_decision") false Tlonglong))) Tbool)
                  (Sreturn_val (Eint 0%Z Tint)) Sskip) ::
                (Sif None None
                  (Emember_call true
                    (inl (n56758, Direct,
                        (Tfunction type CC_C Ar_Definite Tbool nil))) (Ethis (Tptr (Tnamed n11229))) nil)
                  (Sreturn_val (Eint 0%Z Tint)) Sskip) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "randomized_deciding") false Tulonglong)))) Tbool)
                  (Sseq (
                      (Sif None None
                        (Ebinop Bgt
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "level") false Tint)))
                          (Ebinop Badd
                            (Ecstyle_cast (Cnoop Tint) Tint
                              (Ecast (Cintegral Tint)
                                (Emember_call false
                                  (inl (n41485, Direct,
                                      (Tfunction type CC_C Ar_Definite Tulong nil)))
                                  (Ecast (Cnoop (Tref (Qconst t139)))
                                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "assumptions") false t139))) nil)))
                            (Ecast (Cintegral Tint)
                              (Eunop Unot
                                (Eunop Unot
                                  (Ecast Cint2bool
                                    (Emember_call false
                                      (inl (n41485, Direct,
                                          (Tfunction type CC_C Ar_Definite Tulong nil)))
                                      (Ecast (Cnoop (Tref (Qconst t139)))
                                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139))) nil)) Tbool) Tbool)) Tint) Tbool)
                        (Sseq (
                            (Sdo
                              (Sseq (nil))
                              (Ecast Cint2bool (Eint 0%Z Tint))) ::
                            (Sreturn_val (Eint 0%Z Tint)) :: nil)) Sskip) ::
                      (Sexpr
                        (Emember_call true
                          (inl (n56756, Direct, t18364)) (Ethis (Tptr (Tnamed n11229))) nil)) :: nil)) Sskip) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "random" t32227
                      (Some
                        (Econstructor n56460 (
                            (Ecast (Cintegral Tulonglong)
                              (Ecast Cl2r
                                (Emember false
                                  (Emember true
                                    (Ecast Cl2r
                                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "internal") false t32392))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "seed") false Tint)))) :: nil) t32227))) :: nil)) ::
                (Sexpr
                  (Eoperator_member_call OOPlusEqual n56464 Direct t32429 ((Evar "random" t32227) ::
                      (Ecast (Cintegral Tulonglong)
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "decisions") false Tlonglong)))) :: nil))) ::
                (Sexpr
                  (Epreinc
                    (Emember false
                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "decision_random") false Tlonglong)) Tlonglong)) ::
                (Sfor None None None None
                  (Sseq (
                      (Sdecl (
                          (Dvar "idx" Tint
                            (Some
                              (Ecast (Cintegral Tint)
                                (Ebinop Badd
                                  (Ecast (Cintegral Tulonglong) (Eint 1%Z Tint))
                                  (Ebinop Bmod
                                    (Emember_call false
                                      (inl (n56459, Direct,
                                          (Tfunction type CC_C Ar_Definite Tulonglong nil))) (Evar "random" t32227) nil)
                                    (Ecast (Cintegral Tulonglong)
                                      (Ecast Cl2r
                                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "max_var") false Tint)))) Tulonglong) Tulonglong)))) :: nil)) ::
                      (Sdo
                        (Sseq (nil))
                        (Ecast Cint2bool (Eint 0%Z Tint))) ::
                      (Sif None None
                        (Ecast Cint2bool
                          (Emember_call true
                            (inl (n56742, Direct,
                                (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                            (Ecast (Cnoop (Tptr (Qconst (Tnamed n11229)))) (Ethis (Tptr (Tnamed n11229)))) (
                              (Ecast Cl2r (Evar "idx" Tint)) :: nil))) Scontinue Sskip) ::
                      (Sif None None
                        (Emember_call false
                          (inl (n56164, Direct,
                              (Tfunction type CC_C Ar_Definite Tbool nil)))
                          (Ecast (Cnoop (Tref (Qconst t413)))
                            (Emember_call true
                              (inl (n56690, Direct,
                                  (Tfunction type CC_C Ar_Definite t31946 (Tint :: nil)))) (Ethis (Tptr (Tnamed n11229))) (
                                (Ecast Cl2r (Evar "idx" Tint)) :: nil))) nil) Scontinue Sskip) ::
                      (Sreturn_val
                        (Ecast Cl2r (Evar "idx" Tint))) :: nil))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecall (Ebuiltin n7896 t23429)
                    nil)) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::next_decision_variable() *) n56759 false
      (Build_Method Tint n56669 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "res" Tint
                      (Some
                        (Emember_call true
                          (inl (n56757, Direct, t29247)) (Ethis (Tptr (Tnamed n11229))) nil))) :: nil)) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r (Evar "res" Tint)))
                  (Sseq (
                      (Sdo
                        (Sseq (nil))
                        (Ecast Cint2bool (Eint 0%Z Tint))) ::
                      (Sreturn_val
                        (Ecast Cl2r (Evar "res" Tint))) :: nil)) Sskip) ::
                (Sif None None
                  (Emember_call true
                    (inl (n56702, Direct,
                        (Tfunction type CC_C Ar_Definite Tbool nil)))
                    (Ecast (Cnoop (Tptr (Qconst (Tnamed n11229)))) (Ethis (Tptr (Tnamed n11229)))) nil)
                  (Sreturn_val
                    (Emember_call true
                      (inl (n56755, Direct, t29247)) (Ethis (Tptr (Tnamed n11229))) nil))
                  (Sreturn_val
                    (Emember_call true
                      (inl (n56754, Direct, t29247)) (Ethis (Tptr (Tnamed n11229))) nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::decide_phase(int, bool) *) n56760 false
      (Build_Method Tint n56669 QM (("idx", Tint) :: ("target", Tbool) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "initial_phase" (Qconst Tint)
                      (Some
                        (Eif
                          (Ecast Cint2bool
                            (Ecast Cl2r
                              (Emember false
                                (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "phase") false Tint)))) (Eint 1%Z Tint)
                          (Eunop Uminus (Eint 1%Z Tint) Tint)Tint))) :: nil)) ::
                (Sdecl (
                    (Dvar "phase" Tint
                      (Some (Eint 0%Z Tint))) :: nil)) ::
                (Sif None None
                  (Ecast Cl2r
                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "force_saved_phase") false Tbool)))
                  (Sseq (
                      (Sexpr
                        (Eassign (Evar "phase" Tint)
                          (Ecast (Cintegral Tint)
                            (Ecast Cl2r
                              (Eoperator_member_call OOSubscript n41984 Direct t32416 (
                                  (Emember false
                                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "phases") false t32187)) (Field (field_name.Id "saved") false t1050)) ::
                                  (Ecast (Cintegral Tulong)
                                    (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) Tint)) ::
                      (Sdo
                        (Sseq (nil))
                        (Ecast Cint2bool (Eint 0%Z Tint))) :: nil)) Sskip) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r (Evar "phase" Tint))) Tbool)
                  (Sseq (
                      (Sexpr
                        (Eassign (Evar "phase" Tint)
                          (Ecast (Cintegral Tint)
                            (Ecast Cl2r
                              (Eoperator_member_call OOSubscript n41984 Direct t32416 (
                                  (Emember false
                                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "phases") false t32187)) (Field (field_name.Id "forced") false t1050)) ::
                                  (Ecast (Cintegral Tulong)
                                    (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) Tint)) ::
                      (Sdo
                        (Sseq (nil))
                        (Ecast Cint2bool (Eint 0%Z Tint))) :: nil)) Sskip) ::
                (Sif None None
                  (Eseqand
                    (Eunop Unot
                      (Ecast Cint2bool
                        (Ecast Cl2r (Evar "phase" Tint))) Tbool)
                    (Ecast Cint2bool
                      (Ecast Cl2r
                        (Emember false
                          (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "forcephase") false Tint)))))
                  (Sseq (
                      (Sexpr
                        (Eassign (Evar "phase" Tint)
                          (Ecast Cl2r (Evar "initial_phase" (Qconst Tint))) Tint)) ::
                      (Sdo
                        (Sseq (nil))
                        (Ecast Cint2bool (Eint 0%Z Tint))) :: nil)) Sskip) ::
                (Sif None None
                  (Eseqand
                    (Eunop Unot
                      (Ecast Cint2bool
                        (Ecast Cl2r (Evar "phase" Tint))) Tbool)
                    (Ecast Cl2r (Evar "target" Tbool)))
                  (Sseq (
                      (Sexpr
                        (Eassign (Evar "phase" Tint)
                          (Ecast (Cintegral Tint)
                            (Ecast Cl2r
                              (Eoperator_member_call OOSubscript n41984 Direct t32416 (
                                  (Emember false
                                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "phases") false t32187)) (Field (field_name.Id "target") false t1050)) ::
                                  (Ecast (Cintegral Tulong)
                                    (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) Tint)) :: nil)) Sskip) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r (Evar "phase" Tint))) Tbool)
                  (Sseq (
                      (Sif None None
                        (Eseqand
                          (Ecast Cint2bool
                            (Ecast Cl2r
                              (Emember false
                                (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "stubbornIOfocused") false Tint))))
                          (Ebinop Beq
                            (Ecast Cl2r
                              (Emember false
                                (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "rephase") false Tint))) (Eint 2%Z Tint) Tbool))
                        (Sswitch None None
                          (Ebinop Band
                            (Ebinop Bshr
                              (Ecast Cl2r
                                (Emember false
                                  (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "rephased") false Tlonglong))) (Eint 1%Z Tint) Tlonglong)
                            (Ecast (Cintegral Tlonglong) (Eint 7%Z Tint)) Tlonglong)
                          (Sseq (
                              (Scase
                                (Exact 1%Z)) ::
                              (Sexpr
                                (Eassign (Evar "phase" Tint)
                                  (Ecast Cl2r (Evar "initial_phase" (Qconst Tint))) Tint)) :: Sbreak ::
                              (Scase
                                (Exact 5%Z)) ::
                              (Sexpr
                                (Eassign (Evar "phase" Tint)
                                  (Eunop Uminus
                                    (Ecast Cl2r (Evar "initial_phase" (Qconst Tint))) Tint) Tint)) :: Sbreak :: Sdefault ::
                              (Sexpr
                                (Eassign (Evar "phase" Tint)
                                  (Ecast (Cintegral Tint)
                                    (Ecast Cl2r
                                      (Eoperator_member_call OOSubscript n41984 Direct t32416 (
                                          (Emember false
                                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "phases") false t32187)) (Field (field_name.Id "saved") false t1050)) ::
                                          (Ecast (Cintegral Tulong)
                                            (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) Tint)) :: Sbreak :: nil)))
                        (Sexpr
                          (Eassign (Evar "phase" Tint)
                            (Ecast (Cintegral Tint)
                              (Ecast Cl2r
                                (Eoperator_member_call OOSubscript n41984 Direct t32416 (
                                    (Emember false
                                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "phases") false t32187)) (Field (field_name.Id "saved") false t1050)) ::
                                    (Ecast (Cintegral Tulong)
                                      (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) Tint))) :: nil)) Sskip) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r (Evar "phase" Tint))) Tbool)
                  (Sexpr
                    (Eassign (Evar "phase" Tint)
                      (Ecast Cl2r (Evar "initial_phase" (Qconst Tint))) Tint)) Sskip) ::
                (Sreturn_val
                  (Ebinop Bmul
                    (Ecast Cl2r (Evar "phase" Tint))
                    (Ecast Cl2r (Evar "idx" Tint)) Tint)) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::new_trail_level(int) *) n56762 false
      (Build_Method Tvoid n56669 QM (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Epostinc
                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "level") false Tint)) Tint)) ::
                (Sexpr
                  (Eandclean
                    (Emember_call false
                      (inl (n43396, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (t2643 :: nil))))
                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "control") false (Tnamed n7650))) (
                        (Ematerialize_temp
                          (Econstructor n56227 (
                              (Ecast Cl2r (Evar "lit" Tint)) ::
                              (Ecast (Cintegral Tint)
                                (Emember_call false
                                  (inl (n41485, Direct,
                                      (Tfunction type CC_C Ar_Definite Tulong nil)))
                                  (Ecast (Cnoop (Tref (Qconst t139)))
                                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "trail") false t139))) nil)) :: nil) t31993) Xvalue) :: nil)))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::satisfied() *) n56763 false
      (Build_Method Tbool n56669 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n12471, Direct, t18364)) (Ethis (Tptr (Tnamed n11229))) nil)) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sif None None
                  (Ebinop Blt
                    (Ecstyle_cast (Cnoop Tulong) Tulong
                      (Ecast (Cintegral Tulong)
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "level") false Tint)))))
                    (Ebinop Badd
                      (Emember_call false
                        (inl (n41485, Direct,
                            (Tfunction type CC_C Ar_Definite Tulong nil)))
                        (Ecast (Cnoop (Tref (Qconst t139)))
                          (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "assumptions") false t139))) nil)
                      (Ecast (Cintegral Tulong)
                        (Eunop Unot
                          (Eunop Unot
                            (Ecast Cint2bool
                              (Emember_call false
                                (inl (n41485, Direct,
                                    (Tfunction type CC_C Ar_Definite Tulong nil)))
                                (Ecast (Cnoop (Tref (Qconst t139)))
                                  (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139))) nil)) Tbool) Tbool)) Tulong) Tbool)
                  (Sreturn_val (Ebool false)) Sskip) ::
                (Sif None None
                  (Ebinop Blt
                    (Ebinop Badd
                      (Ecast (Cintegral Tulonglong)
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "num_assigned") false Tulong))))
                      (Ecast (Cintegral Tulonglong)
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "vars_unused") false Tlonglong)))) Tulonglong)
                    (Ecast (Cintegral Tulonglong)
                      (Ecstyle_cast (Cnoop Tulong) Tulong
                        (Ecast (Cintegral Tulong)
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "max_var") false Tint)))))) Tbool)
                  (Sreturn_val (Ebool false)) Sskip) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sif None None
                  (Ebinop Blt
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "propagated") false Tulong)))
                    (Emember_call false
                      (inl (n41485, Direct,
                          (Tfunction type CC_C Ar_Definite Tulong nil)))
                      (Ecast (Cnoop (Tref (Qconst t139)))
                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "trail") false t139))) nil) Tbool)
                  (Sreturn_val (Ebool false)) Sskip) ::
                (Sdecl (
                    (Dvar "assigned" Tulong
                      (Some
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "num_assigned") false Tulong))))) :: nil)) ::
                (Sreturn_val
                  (Ebinop Beq
                    (Ebinop Badd
                      (Ecast (Cintegral Tulonglong)
                        (Ecast Cl2r (Evar "assigned" Tulong)))
                      (Ecast (Cintegral Tulonglong)
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "vars_unused") false Tlonglong)))) Tulonglong)
                    (Ecast (Cintegral Tulonglong)
                      (Ecstyle_cast (Cnoop Tulong) Tulong
                        (Ecast (Cintegral Tulong)
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "max_var") false Tint)))))) Tbool)) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::decide() *) n56765 false
      (Build_Method Tint n56669 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) :: Sskip ::
                (Sif None None
                  (Eunop Unot
                    (Emember_call false
                      (inl (n41503, Direct,
                          (Tfunction type CC_C Ar_Definite Tbool nil)))
                      (Ecast (Cnoop (Tref (Qconst t139)))
                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "imports") false t139))) nil) Tbool)
                  (Sexpr
                    (Emember_call true
                      (inl (n12291, Direct, t18364)) (Ethis (Tptr (Tnamed n11229))) nil)) Sskip) ::
                (Sexpr
                  (Emember_call true
                    (inl (n12295, Direct, t18364)) (Ethis (Tptr (Tnamed n11229))) nil)) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "res" Tint
                      (Some (Eint 0%Z Tint))) :: nil)) ::
                (Sif None None
                  (Ebinop Blt
                    (Ecstyle_cast (Cnoop Tulong) Tulong
                      (Ecast (Cintegral Tulong)
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "level") false Tint)))))
                    (Emember_call false
                      (inl (n41485, Direct,
                          (Tfunction type CC_C Ar_Definite Tulong nil)))
                      (Ecast (Cnoop (Tref (Qconst t139)))
                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "assumptions") false t139))) nil) Tbool)
                  (Sseq (
                      (Sdecl (
                          (Dvar "lit" (Qconst Tint)
                            (Some
                              (Ecast Cl2r
                                (Eoperator_member_call OOSubscript n41505 Direct t31512 (
                                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "assumptions") false t139)) ::
                                    (Ecast (Cintegral Tulong)
                                      (Ecast Cl2r
                                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "level") false Tint)))) :: nil))))) :: nil)) ::
                      (Sexpr
                        (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                      (Sdecl (
                          (Dvar "tmp" (Qconst Tschar)
                            (Some
                              (Emember_call true
                                (inl (n56742, Direct,
                                    (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                                (Ecast (Cnoop (Tptr (Qconst (Tnamed n11229)))) (Ethis (Tptr (Tnamed n11229)))) (
                                  (Ecast Cl2r (Evar "lit" (Qconst Tint))) :: nil)))) :: nil)) ::
                      (Sif None None
                        (Ebinop Blt
                          (Ecast (Cintegral Tint)
                            (Ecast Cl2r (Evar "tmp" (Qconst Tschar)))) (Eint 0%Z Tint) Tbool)
                        (Sseq (
                            (Sdo
                              (Sseq (nil))
                              (Ecast Cint2bool (Eint 0%Z Tint))) ::
                            (Sexpr
                              (Eassign (Evar "res" Tint) (Eint 20%Z Tint) Tint)) :: nil))
                        (Sif None None
                          (Ebinop Bgt
                            (Ecast (Cintegral Tint)
                              (Ecast Cl2r (Evar "tmp" (Qconst Tschar)))) (Eint 0%Z Tint) Tbool)
                          (Sseq (
                              (Sdo
                                (Sseq (nil))
                                (Ecast Cint2bool (Eint 0%Z Tint))) ::
                              (Sexpr
                                (Emember_call true
                                  (inl (n56762, Direct,
                                      (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis (Tptr (Tnamed n11229))) ((Eint 0%Z Tint) :: nil))) ::
                              (Sdo
                                (Sseq (nil))
                                (Ecast Cint2bool (Eint 0%Z Tint))) ::
                              (Sexpr
                                (Emember_call true
                                  (inl (n12401, Direct, t18364)) (Ethis (Tptr (Tnamed n11229))) nil)) :: nil))
                          (Sseq (
                              (Sdo
                                (Sseq (nil))
                                (Ecast Cint2bool (Eint 0%Z Tint))) ::
                              (Sexpr
                                (Emember_call true
                                  (inl (n12353, Direct,
                                      (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis (Tptr (Tnamed n11229))) (
                                    (Ecast Cl2r (Evar "lit" (Qconst Tint))) :: nil))) :: nil)))) :: nil))
                  (Sif None None
                    (Eseqand
                      (Ebinop Beq
                        (Ecstyle_cast (Cnoop Tulong) Tulong
                          (Ecast (Cintegral Tulong)
                            (Ecast Cl2r
                              (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "level") false Tint)))))
                        (Emember_call false
                          (inl (n41485, Direct,
                              (Tfunction type CC_C Ar_Definite Tulong nil)))
                          (Ecast (Cnoop (Tref (Qconst t139)))
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "assumptions") false t139))) nil) Tbool)
                      (Ecast Cint2bool
                        (Emember_call false
                          (inl (n41485, Direct,
                              (Tfunction type CC_C Ar_Definite Tulong nil)))
                          (Ecast (Cnoop (Tref (Qconst t139)))
                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139))) nil)))
                    (Sseq (
                        (Sdecl (
                            (Dvar "satisfied_lit" Tint
                              (Some (Eint 0%Z Tint))) :: nil)) ::
                        (Sdecl (
                            (Dvar "unassigned_lit" Tint
                              (Some (Eint 0%Z Tint))) :: nil)) ::
                        (Sdecl (
                            (Dvar "previous_lit" Tint
                              (Some (Eint 0%Z Tint))) :: nil)) ::
                        (Sdecl (
                            (Dvar "size_constraint" (Qconst Tulong)
                              (Some
                                (Emember_call false
                                  (inl (n41485, Direct,
                                      (Tfunction type CC_C Ar_Definite Tulong nil)))
                                  (Ecast (Cnoop (Tref (Qconst t139)))
                                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139))) nil))) :: nil)) ::
                        (Sfor
                          (Some
                            (Sdecl (
                                (Dvar "i" Tulong
                                  (Some
                                    (Ecast (Cintegral Tulong) (Eint 0%Z Tint)))) :: nil))) None
                          (Some
                            (Ebinop Bneq
                              (Ecast Cl2r (Evar "i" Tulong))
                              (Ecast Cl2r (Evar "size_constraint" (Qconst Tulong))) Tbool))
                          (Some
                            (Epostinc (Evar "i" Tulong) Tulong))
                          (Sseq (
                              (Sdecl (
                                  (Dvar "lit" Tint
                                    (Some
                                      (Ecast Cl2r
                                        (Eoperator_member_call OOSubscript n41505 Direct t31512 (
                                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139)) ::
                                            (Ecast Cl2r (Evar "i" Tulong)) :: nil))))) :: nil)) ::
                              (Sexpr
                                (Eassign
                                  (Eoperator_member_call OOSubscript n41505 Direct t31512 (
                                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139)) ::
                                      (Ecast Cl2r (Evar "i" Tulong)) :: nil))
                                  (Ecast Cl2r (Evar "previous_lit" Tint)) Tint)) ::
                              (Sexpr
                                (Eassign (Evar "previous_lit" Tint)
                                  (Ecast Cl2r (Evar "lit" Tint)) Tint)) ::
                              (Sdecl (
                                  (Dvar "tmp" (Qconst Tschar)
                                    (Some
                                      (Emember_call true
                                        (inl (n56742, Direct,
                                            (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                                        (Ecast (Cnoop (Tptr (Qconst (Tnamed n11229)))) (Ethis (Tptr (Tnamed n11229)))) (
                                          (Ecast Cl2r (Evar "lit" Tint)) :: nil)))) :: nil)) ::
                              (Sif None None
                                (Ebinop Blt
                                  (Ecast (Cintegral Tint)
                                    (Ecast Cl2r (Evar "tmp" (Qconst Tschar)))) (Eint 0%Z Tint) Tbool)
                                (Sseq (
                                    (Sdo
                                      (Sseq (nil))
                                      (Ecast Cint2bool (Eint 0%Z Tint))) :: Scontinue :: nil)) Sskip) ::
                              (Sif None None
                                (Ebinop Bgt
                                  (Ecast (Cintegral Tint)
                                    (Ecast Cl2r (Evar "tmp" (Qconst Tschar)))) (Eint 0%Z Tint) Tbool)
                                (Sseq (
                                    (Sdo
                                      (Sseq (nil))
                                      (Ecast Cint2bool (Eint 0%Z Tint))) ::
                                    (Sexpr
                                      (Eassign (Evar "satisfied_lit" Tint)
                                        (Ecast Cl2r (Evar "lit" Tint)) Tint)) :: Sbreak :: nil)) Sskip) ::
                              (Sexpr
                                (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                              (Sdo
                                (Sseq (nil))
                                (Ecast Cint2bool (Eint 0%Z Tint))) ::
                              (Sif None None
                                (Eseqor
                                  (Eunop Unot
                                    (Ecast Cint2bool
                                      (Ecast Cl2r (Evar "unassigned_lit" Tint))) Tbool)
                                  (Emember_call true
                                    (inl (n56764, Direct,
                                        (Tfunction type CC_C Ar_Definite Tbool (Tint :: Tint :: nil)))) (Ethis (Tptr (Tnamed n11229))) (
                                      (Ecast Cl2r (Evar "lit" Tint)) ::
                                      (Ecast Cl2r (Evar "unassigned_lit" Tint)) :: nil)))
                                (Sexpr
                                  (Eassign (Evar "unassigned_lit" Tint)
                                    (Ecast Cl2r (Evar "lit" Tint)) Tint)) Sskip) :: nil))) ::
                        (Sif None None
                          (Ecast Cint2bool
                            (Ecast Cl2r (Evar "satisfied_lit" Tint)))
                          (Sseq (
                              (Sexpr
                                (Eassign
                                  (Eoperator_member_call OOSubscript n41505 Direct t31512 (
                                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139)) ::
                                      (Ecast (Cintegral Tulong) (Eint 0%Z Tint)) :: nil))
                                  (Ecast Cl2r (Evar "satisfied_lit" Tint)) Tint)) ::
                              (Sdo
                                (Sseq (nil))
                                (Ecast Cint2bool (Eint 0%Z Tint))) ::
                              (Sexpr
                                (Emember_call true
                                  (inl (n56762, Direct,
                                      (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis (Tptr (Tnamed n11229))) ((Eint 0%Z Tint) :: nil))) ::
                              (Sdo
                                (Sseq (nil))
                                (Ecast Cint2bool (Eint 0%Z Tint))) ::
                              (Sexpr
                                (Emember_call true
                                  (inl (n12401, Direct, t18364)) (Ethis (Tptr (Tnamed n11229))) nil)) :: nil))
                          (Sseq (
                              (Sif None None
                                (Ecast Cint2bool
                                  (Ecast Cl2r (Evar "size_constraint" (Qconst Tulong))))
                                (Sseq (
                                    (Sfor
                                      (Some
                                        (Sdecl (
                                            (Dvar "i" Tulong
                                              (Some
                                                (Ecast (Cintegral Tulong) (Eint 0%Z Tint)))) :: nil))) None
                                      (Some
                                        (Ebinop Bneq
                                          (Ebinop Badd
                                            (Ecast Cl2r (Evar "i" Tulong))
                                            (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) Tulong)
                                          (Ecast Cl2r (Evar "size_constraint" (Qconst Tulong))) Tbool))
                                      (Some
                                        (Epostinc (Evar "i" Tulong) Tulong))
                                      (Sexpr
                                        (Eassign
                                          (Eoperator_member_call OOSubscript n41505 Direct t31512 (
                                              (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139)) ::
                                              (Ecast Cl2r (Evar "i" Tulong)) :: nil))
                                          (Ecast Cl2r
                                            (Eoperator_member_call OOSubscript n41505 Direct t31512 (
                                                (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139)) ::
                                                (Ebinop Badd
                                                  (Ecast Cl2r (Evar "i" Tulong))
                                                  (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) Tulong) :: nil))) Tint))) ::
                                    (Sexpr
                                      (Eassign
                                        (Eoperator_member_call OOSubscript n41505 Direct t31512 (
                                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139)) ::
                                            (Ebinop Bsub
                                              (Ecast Cl2r (Evar "size_constraint" (Qconst Tulong)))
                                              (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) Tulong) :: nil))
                                        (Ecast Cl2r (Evar "previous_lit" Tint)) Tint)) :: nil)) Sskip) ::
                              (Sif None None
                                (Ecast Cint2bool
                                  (Ecast Cl2r (Evar "unassigned_lit" Tint)))
                                (Sseq (
                                    (Sdo
                                      (Sseq (nil))
                                      (Ecast Cint2bool (Eint 0%Z Tint))) ::
                                    (Sexpr
                                      (Emember_call true
                                        (inl (n12353, Direct,
                                            (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis (Tptr (Tnamed n11229))) (
                                          (Ecast Cl2r (Evar "unassigned_lit" Tint)) :: nil))) :: nil))
                                (Sseq (
                                    (Sdo
                                      (Sseq (nil))
                                      (Ecast Cint2bool (Eint 0%Z Tint))) ::
                                    (Sexpr
                                      (Eassign
                                        (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "unsat_constraint") false Tbool)) (Ebool true) Tbool)) ::
                                    (Sexpr
                                      (Eassign (Evar "res" Tint) (Eint 20%Z Tint) Tint)) :: nil))) :: nil))) :: nil))
                    (Sseq (
                        (Sexpr
                          (Emember_call true
                            (inl (n12295, Direct, t18364)) (Ethis (Tptr (Tnamed n11229))) nil)) ::
                        (Sdecl (
                            (Dvar "decision" Tint
                              (Some
                                (Emember_call true
                                  (inl (n12404, Direct, t29247)) (Ethis (Tptr (Tnamed n11229))) nil))) :: nil)) ::
                        (Sif None None
                          (Eseqor
                            (Ebinop Blt
                              (Ecstyle_cast (Cnoop Tulong) Tulong
                                (Ecast (Cintegral Tulong)
                                  (Ecast Cl2r
                                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "level") false Tint)))))
                              (Emember_call false
                                (inl (n41485, Direct,
                                    (Tfunction type CC_C Ar_Definite Tulong nil)))
                                (Ecast (Cnoop (Tref (Qconst t139)))
                                  (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "assumptions") false t139))) nil) Tbool)
                            (Eseqand
                              (Ebinop Beq
                                (Ecstyle_cast (Cnoop Tulong) Tulong
                                  (Ecast (Cintegral Tulong)
                                    (Ecast Cl2r
                                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "level") false Tint)))))
                                (Emember_call false
                                  (inl (n41485, Direct,
                                      (Tfunction type CC_C Ar_Definite Tulong nil)))
                                  (Ecast (Cnoop (Tref (Qconst t139)))
                                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "assumptions") false t139))) nil) Tbool)
                              (Ecast Cint2bool
                                (Emember_call false
                                  (inl (n41485, Direct,
                                      (Tfunction type CC_C Ar_Definite Tulong nil)))
                                  (Ecast (Cnoop (Tref (Qconst t139)))
                                    (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "constraint") false t139))) nil))))
                          (Sseq (
                              (Sreturn_val
                                (Emember_call true
                                  (inl (n56765, Direct, t29247)) (Ethis (Tptr (Tnamed n11229))) nil)) :: nil)) Sskip) ::
                        (Sexpr
                          (Epostinc
                            (Emember false
                              (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stats") false t32283)) (Field (field_name.Id "decisions") false Tlonglong)) Tlonglong)) ::
                        (Sif None None
                          (Eunop Unot
                            (Ecast Cint2bool
                              (Ecast Cl2r (Evar "decision" Tint))) Tbool)
                          (Sseq (
                              (Sdecl (
                                  (Dvar "idx" Tint
                                    (Some
                                      (Emember_call true
                                        (inl (n56759, Direct, t29247)) (Ethis (Tptr (Tnamed n11229))) nil))) :: nil)) ::
                              (Sdecl (
                                  (Dvar "target" (Qconst Tbool)
                                    (Some
                                      (Eseqor
                                        (Ebinop Bgt
                                          (Ecast Cl2r
                                            (Emember false
                                              (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "target") false Tint))) (Eint 1%Z Tint) Tbool)
                                        (Eseqand
                                          (Ecast Cl2r
                                            (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "stable") false Tbool)))
                                          (Ecast Cint2bool
                                            (Ecast Cl2r
                                              (Emember false
                                                (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "opts") false t32165)) (Field (field_name.Id "target") false Tint)))))))) :: nil)) ::
                              (Sexpr
                                (Eassign (Evar "decision" Tint)
                                  (Emember_call true
                                    (inl (n56760, Direct,
                                        (Tfunction type CC_C Ar_Definite Tint (Tint :: Tbool :: nil)))) (Ethis (Tptr (Tnamed n11229))) (
                                      (Ecast Cl2r (Evar "idx" Tint)) ::
                                      (Ecast Cl2r (Evar "target" (Qconst Tbool))) :: nil)) Tint)) :: nil)) Sskip) ::
                        (Sexpr
                          (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                        (Sexpr
                          (Emember_call true
                            (inl (n12353, Direct,
                                (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis (Tptr (Tnamed n11229))) (
                              (Ecast Cl2r (Evar "decision" Tint)) :: nil))) :: nil)))) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r (Evar "res" Tint)))
                  (Sexpr
                    (Eassign
                      (Emember true (Ethis (Tptr (Tnamed n11229))) (Field (field_name.Id "marked_failed") false Tbool)) (Ebool false) Tbool)) Sskip) ::
                (Sexpr
                  (Emember_call true
                    (inl (n12471, Direct, t18364)) (Ethis (Tptr (Tnamed n11229))) nil)) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "res" Tint))) :: nil)))))).
End Decision.

Module Propagation.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Import skylabs.lang.cpp.parser.

#[local] Definition t1 : type := (Tptr Tvoid).
#[local] Definition t2 : type := (Tptr (Qconst Tvoid)).
#[local] Definition n1 : name := (Nglobal (Nid "__builtin_memcpy")).
#[local] Definition t9 : type := (Tptr Tint).
#[local] Definition n316 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tchar) :: nil)).
#[local] Definition t20 : type := (Tnamed n316).
#[local] Definition n324 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tint) :: nil)).
#[local] Definition t28 : type := (Tnamed n324).
#[local] Definition n326 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")))) :: nil)).
#[local] Definition t30 : type := (Tnamed n326).
#[local] Definition n328 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tuint) :: nil)).
#[local] Definition t32 : type := (Tnamed n328).
#[local] Definition n330 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause"))))) :: nil)).
#[local] Definition t34 : type := (Tnamed n330).
#[local] Definition n336 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tschar) :: nil)).
#[local] Definition t40 : type := (Tnamed n336).
#[local] Definition n344 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tulonglong) :: nil)).
#[local] Definition t48 : type := (Tnamed n344).
#[local] Definition n352 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tlonglong) :: nil)).
#[local] Definition t56 : type := (Tnamed n352).
#[local] Definition n366 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Tracer"))))) :: nil)).
#[local] Definition t70 : type := (Tnamed n366).
#[local] Definition n368 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "FileTracer"))))) :: nil)).
#[local] Definition t72 : type := (Tnamed n368).
#[local] Definition n378 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: nil)))) :: nil)))) :: nil)).
#[local] Definition t82 : type := (Tnamed n378).
#[local] Definition n380 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tdouble) :: nil)).
#[local] Definition t84 : type := (Tnamed n380).
#[local] Definition n382 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Var")))) :: nil)).
#[local] Definition t86 : type := (Tnamed n382).
#[local] Definition n384 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Flags")))) :: nil)).
#[local] Definition t88 : type := (Tnamed n384).
#[local] Definition n386 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause"))))) :: (Atype t34) :: nil)))) :: nil)).
#[local] Definition t90 : type := (Tnamed n386).
#[local] Definition n388 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")))) :: (Atype t30) :: nil)))) :: nil)).
#[local] Definition t92 : type := (Tnamed n388).
#[local] Definition n390 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")))) :: nil)))) :: nil)).
#[local] Definition t94 : type := (Tnamed n390).
#[local] Definition n392 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Level")))) :: nil)).
#[local] Definition t96 : type := (Tnamed n392).
#[local] Definition n394 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "StatTracer"))))) :: nil)).
#[local] Definition t98 : type := (Tnamed n394).
#[local] Definition n414 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")).
#[local] Definition t118 : type := (Tnamed n414).
#[local] Definition n419 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t124 : type := (Tnamed n419).
#[local] Definition t125 : type := (Tptr t124).
#[local] Definition n431 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tint) :: (Atype t28) :: nil)).
#[local] Definition t139 : type := (Tnamed n431).
#[local] Definition t140 : type := (Tptr t139).
#[local] Definition t161 : type := (Tptr Tschar).
#[local] Definition t231 : type := (Tptr Tlonglong).
#[local] Definition n601 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Tracer")).
#[local] Definition t336 : type := (Tnamed n601).
#[local] Definition t337 : type := (Tptr t336).
#[local] Definition n611 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "FileTracer")).
#[local] Definition t348 : type := (Tnamed n611).
#[local] Definition t349 : type := (Tptr t348).
#[local] Definition n642 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: nil)).
#[local] Definition t385 : type := (Tnamed n642).
#[local] Definition n645 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: (Atype t385) :: nil)).
#[local] Definition t388 : type := (Tnamed n645).
#[local] Definition n651 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)).
#[local] Definition t395 : type := (Tnamed n651).
#[local] Definition t396 : type := (Tptr t395).
#[local] Definition n661 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Var")).
#[local] Definition t407 : type := (Tnamed n661).
#[local] Definition n666 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Flags")).
#[local] Definition t413 : type := (Tnamed n666).
#[local] Definition n671 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t125) :: (Atype t34) :: nil)).
#[local] Definition t419 : type := (Tnamed n671).
#[local] Definition n677 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t118) :: (Atype t30) :: nil)).
#[local] Definition t426 : type := (Tnamed n677).
#[local] Definition n685 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")))) :: nil)).
#[local] Definition t435 : type := (Tnamed n685).
#[local] Definition n691 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Level")).
#[local] Definition t442 : type := (Tnamed n691).
#[local] Definition n696 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "StatTracer")).
#[local] Definition t448 : type := (Tnamed n696).
#[local] Definition t449 : type := (Tptr t448).
#[local] Definition n704 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "pair")) ((Atype (Qconst (Tptr (Qconst t124)))) :: (Atype t125) :: nil)).
#[local] Definition t458 : type := (Tnamed n704).
#[local] Definition n716 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "hash")) ((Atype (Tptr (Qconst t124))) :: nil)).
#[local] Definition t472 : type := (Tnamed n716).
#[local] Definition t474 : type := (Tptr (Qconst t124)).
#[local] Definition n719 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "equal_to")) ((Atype t474) :: nil)).
#[local] Definition t476 : type := (Tnamed n719).
#[local] Definition t487 : type := (Tref t28).
#[local] Definition t529 : type := (Tref Tint).
#[local] Definition t559 : type := (Tref (Qconst Tint)).
#[local] Definition t560 : type := (Tref t9).
#[local] Definition t646 : type := (Tref (@Tunary_xform "remove_reference_t"%bs t559 (Qconst Tint))).
#[local] Definition t647 : type := (Tref (Qconst Tint)).
#[local] Definition n1391 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "forward" (t646 :: nil))) ((Atype t559) :: nil)).
#[local] Definition n1644 : name := (Nglobal (Nid "__builtin_is_constant_evaluated")).
#[local] Definition n2349 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tuint) :: (Atype t32) :: nil)).
#[local] Definition t1038 : type := (Tnamed n2349).
#[local] Definition n2356 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tschar) :: (Atype t40) :: nil)).
#[local] Definition t1049 : type := (Tnamed n2356).
#[local] Definition n2385 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t337) :: (Atype t70) :: nil)).
#[local] Definition t1098 : type := (Tnamed n2385).
#[local] Definition n2387 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t349) :: (Atype t72) :: nil)).
#[local] Definition t1101 : type := (Tnamed n2387).
#[local] Definition n2389 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tulonglong) :: (Atype t48) :: nil)).
#[local] Definition t1104 : type := (Tnamed n2389).
#[local] Definition n2911 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "_AllocatorDestroyRangeReverse")) ((Atype t28) :: (Atype t9) :: nil)).
#[local] Definition t1563 : type := (Tnamed n2911).
#[local] Definition t1566 : type := (Tref Tint).
#[local] Definition t1567 : type := (Trv_ref (@Tunary_xform "remove_reference_t"%bs t529 Tint)).
#[local] Definition n2913 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "move" (t1566 :: nil))) ((Atype t529) :: nil)).
#[local] Definition t1568 : type := (Tref t9).
#[local] Definition t1569 : type := (Trv_ref (@Tunary_xform "remove_reference_t"%bs t560 t9)).
#[local] Definition n2914 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "move" (t1568 :: nil))) ((Atype t560) :: nil)).
#[local] Definition n3108 : name := (Nscoped (Nglobal (Nid "std")) (Nid "align_val_t")).
#[local] Definition t1946 : type := (Tenum n3108).
#[local] Definition n3401 : name := (Nglobal (Nid "__builtin_operator_new")).
#[local] Definition n3402 : name := (Nglobal (Nid "__builtin_operator_delete")).
#[local] Definition t1963 : type := (Tptr Tint).
#[local] Definition t1968 : type := (Tptr Tlonglong).
#[local] Definition t2010 : type := (Tptr t407).
#[local] Definition t2014 : type := (Tptr t435).
#[local] Definition n3662 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "basic_string")) ((Atype Tchar) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "char_traits")) ((Atype Tchar) :: nil)))) :: (Atype t20) :: nil)).
#[local] Definition t2102 : type := (Tarray Tint 2).
#[local] Definition t2189 : type := (Tref (Qconst Tint)).
#[local] Definition t2190 : type := (Tnamed n431).
#[local] Definition t2193 : type := (Tref t2190).
#[local] Definition n7127 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t388) :: (Atype t82) :: nil)).
#[local] Definition n7203 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tdouble) :: (Atype t84) :: nil)).
#[local] Definition n7278 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t407) :: (Atype t86) :: nil)).
#[local] Definition n7353 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t413) :: (Atype t88) :: nil)).
#[local] Definition n7427 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t419) :: (Atype t90) :: nil)).
#[local] Definition n7501 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t426) :: (Atype t92) :: nil)).
#[local] Definition n7576 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t435) :: (Atype t94) :: nil)).
#[local] Definition n7650 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t442) :: (Atype t96) :: nil)).
#[local] Definition n7725 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t449) :: (Atype t98) :: nil)).
#[local] Definition t2794 : type := (Tref t56).
#[local] Definition t2959 : type := (Tnamed n3662).
#[local] Definition n8927 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__exception_guard_noexceptions")) ((Atype t1563) :: nil)).
#[local] Definition t3227 : type := (Tref (@Tunary_xform "remove_reference_t"%bs t487 t28)).
#[local] Definition n9407 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__split_buffer")) ((Atype Tint) :: (Atype t487) :: nil)).
#[local] Definition n9897 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "unordered_map")) ((Atype t474) :: (Atype t125) :: (Atype t472) :: (Atype t476) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype t458) :: nil)))) :: nil)).
#[local] Definition n11232 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition n11246 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Link")).
#[local] Definition t3663 : type := (Tnamed n11246).
#[local] Definition n11248 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype t3663) :: nil)).
#[local] Definition n11278 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")).
#[local] Definition t3672 : type := (Tnamed n11278).
#[local] Definition t3673 : type := (Tref (Qconst t3672)).
#[local] Definition t3678 : type := (Tptr t3672).
#[local] Definition n11396 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "score_smaller")).
#[local] Definition t3685 : type := (Tnamed n11396).
#[local] Definition n12112 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Options")).
#[local] Definition n12259 : name := (Nglobal (Nid "citten")).
#[local] Definition n12298 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "IncrementalKernel")).
#[local] Definition n12319 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t4005 : type := (Tnamed n12319).
#[local] Definition t4006 : type := (Tptr t4005).
#[local] Definition n12367 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "learn_unit_clause" (Tint :: nil))).
#[local] Definition n12402 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "notify_decision" nil)).
#[local] Definition t4023 : type := (Tref t435).
#[local] Definition n12701 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "new_trail_level" (Tint :: nil))).
#[local] Definition n12895 : name := (Nglobal (Nid "__builtin_prefetch")).
#[local] Definition t4107 : type :=
(Tfunction type CC_C Ar_Definite t1 (t1 :: t2 :: Tulong :: nil)).
#[local] Definition n13062 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "integral_constant")) ((Atype Tbool) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n13069 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "integral_constant")) ((Atype Tbool) :: (Avalue (Eint 0%Z Tbool)) :: nil)).
#[local] Definition n13070 : name := (Nscoped n13069 (Nctor nil)).
#[local] Definition t4252 : type := (Tnamed n13069).
#[local] Definition n13075 : name := (Nscoped n13069 Ndtor).
#[local] Definition n15042 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__libcpp_numeric_limits")) ((Atype Tlong) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n15043 : name := (Nscoped n15042 (Nfunction function_qualifiers.N "max" nil)).
#[local] Definition n15044 : name := (Nscoped n15042 (Nid "__max")).
#[local] Definition n15147 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "numeric_limits")) ((Atype Tlong) :: nil)).
#[local] Definition n15148 : name := (Nscoped n15147 (Nfunction function_qualifiers.N "max" nil)).
#[local] Definition t5468 : type :=
(Tfunction type CC_C Ar_Definite Tlong nil).
#[local] Definition t14138 : type :=
(Tfunction type CC_C Ar_Definite t1567 (t1566 :: nil)).
#[local] Definition t14146 : type := (Tref t9).
#[local] Definition n30262 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "swap" (t14146 :: t14146 :: nil))) ((Atype t9) :: nil)).
#[local] Definition t14147 : type :=
(Tfunction type CC_C Ar_Definite t1569 (t1568 :: nil)).
#[local] Definition n30301 : name := (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__libcpp_is_constant_evaluated" nil)).
#[local] Definition t14194 : type :=
(Tfunction type CC_C Ar_Definite Tbool nil).
#[local] Definition t14954 : type :=
(Tfunction type CC_C Ar_Definite t647 (t646 :: nil)).
#[local] Definition n34058 : name := (Nscoped n13062 (Nid "value")).
#[local] Definition n35219 : name := (Nglobal (Nop function_qualifiers.N (OONew false) (Tulong :: t1 :: nil))).
#[local] Definition n35910 : name := (Nscoped (Nglobal (Nid "std")) (Nfunction function_qualifiers.N "__throw_bad_array_new_length" nil)).
#[local] Definition n35917 : name := (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__is_overaligned_for_new" (Tulong :: nil))).
#[local] Definition n35918 : name := (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__element_count")).
#[local] Definition t18155 : type := (Tenum n35918).
#[local] Definition t18157 : type :=
(Tfunction type CC_C Ar_Definite Tbool (Tulong :: nil)).
#[local] Definition t18160 : type :=
(Tfunction type CC_C Ar_Definite t1 (Tulong :: t1946 :: nil)).
#[local] Definition t18161 : type := (Tenum n3108).
#[local] Definition t18162 : type :=
(Tfunction type CC_C Ar_Definite t1 (Tulong :: nil)).
#[local] Definition t18169 : type := (Tptr Tint).
#[local] Definition n35923 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__libcpp_allocate" (t18155 :: Tulong :: nil))) ((Atype Tint) :: nil)).
#[local] Definition t18170 : type := (Tptr Tint).
#[local] Definition t18262 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t1 :: t1946 :: nil)).
#[local] Definition t18263 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t1 :: nil)).
#[local] Definition t18267 : type := (Tptr Tint).
#[local] Definition n35973 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__libcpp_deallocate" (t18267 :: t18155 :: Tulong :: nil))) ((Atype Tint) :: nil)).
#[local] Definition t18360 : type :=
(Tfunction type CC_C Ar_Definite Tvoid nil).
#[local] Definition n36072 : name := (Nglobal (Nop function_qualifiers.N (OONew false) (Tulong :: nil))).
#[local] Definition n36074 : name := (Nglobal (Nop function_qualifiers.N (OODelete false) (t1 :: nil))).
#[local] Definition n36180 : name := (Nscoped n324 (Nfunction function_qualifiers.N "allocate" (Tulong :: nil))).
#[local] Definition t18441 : type := (Tref (Qconst t28)).
#[local] Definition t18442 : type :=
(Tfunction type CC_C Ar_Definite Tulong (t18441 :: nil)).
#[local] Definition n36181 : name := (Ninst (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t28) :: nil)) (Nfunction function_qualifiers.N "max_size" (t18441 :: nil))) ((Atype t28) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition t18444 : type := (Tptr t28).
#[local] Definition t18445 : type :=
(Tfunction type CC_C Ar_Definite t18169 (t18155 :: Tulong :: nil)).
#[local] Definition n36182 : name := (Nscoped n324 (Nfunction function_qualifiers.N "deallocate" (t1963 :: Tulong :: nil))).
#[local] Definition t18447 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t18267 :: t18155 :: Tulong :: nil)).
#[local] Definition n36204 : name := (Nscoped n324 (Nfunction function_qualifiers.Nc "max_size" nil)).
#[local] Definition t18461 : type := (Tptr Tint).
#[local] Definition t18465 : type := (Tref (Qconst Tint)).
#[local] Definition n36207 : name := (Ninst (Nscoped n324 (Nfunction function_qualifiers.N "construct" (t18461 :: t18465 :: nil))) ((Atype Tint) :: (Apack ((Atype t559) :: nil)) :: nil)).
#[local] Definition n36215 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__non_trivial_if")) ((Avalue (Eint 1%Z Tbool)) :: (Atype t28) :: nil)).
#[local] Definition n36346 : name := (Nscoped n352 (Nfunction function_qualifiers.N "destroy" (t1968 :: nil))).
#[local] Definition n36353 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__non_trivial_if")) ((Avalue (Eint 1%Z Tbool)) :: (Atype t56) :: nil)).
#[local] Definition n37721 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__less")) ((Atype Tvoid) :: (Atype Tvoid) :: nil)).
#[local] Definition t19670 : type := (Tref (Qconst Tulong)).
#[local] Definition t19671 : type := (Tref (Qconst Tulong)).
#[local] Definition n37722 : name := (Ninst (Nscoped n37721 (Nop function_qualifiers.Nc OOCall (t19670 :: t19671 :: nil))) ((Atype Tulong) :: (Atype Tulong) :: nil)).
#[local] Definition n37724 : name := (Nscoped n37721 (Nctor nil)).
#[local] Definition t19677 : type := (Tnamed n37721).
#[local] Definition n37729 : name := (Nscoped n37721 Ndtor).
#[local] Definition n41480 : name := (Nscoped n431 (Nrecord_by_field "__cap_")).
#[local] Definition t21845 : type := (Tnamed n41480).
#[local] Definition n41481 : name := (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t9) :: (Avalue (Eint 1%Z Tbool)) :: nil)) (Nctor nil)).
#[local] Definition n41487 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "__annotate_delete" nil)).
#[local] Definition t21846 : type := (Tref t28).
#[local] Definition t21847 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t21846 :: t1963 :: Tulong :: nil)).
#[local] Definition n41488 : name := (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t28) :: nil)) (Nfunction function_qualifiers.N "deallocate" (t21846 :: t1963 :: Tulong :: nil))).
#[local] Definition n41489 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "capacity" nil)).
#[local] Definition n41495 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition t21854 : type := (Tptr (Qconst t139)).
#[local] Definition n41514 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "max_size" nil)).
#[local] Definition t21863 : type := (Tptr (Qconst Tint)).
#[local] Definition n41517 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "data" nil)).
#[local] Definition t21864 : type := (Tptr Tint).
#[local] Definition t21865 : type :=
(Tfunction type CC_C Ar_Definite t21864 (t21864 :: nil)).
#[local] Definition n41518 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__to_address" (t21864 :: nil))) ((Atype Tint) :: nil)).
#[local] Definition n41519 : name := (Nscoped n431 (Nfunction function_qualifiers.N "push_back" (t2189 :: nil))).
#[local] Definition n41520 : name := (Ninst (Nscoped n431 (Nfunction function_qualifiers.N "emplace_back" ((Tref (Qconst Tint)) :: nil))) ((Apack ((Atype t559) :: nil)) :: nil)).
#[local] Definition t21867 : type := (Tref (Qconst Tint)).
#[local] Definition n41521 : name := (Ninst (Nscoped n431 (Nfunction function_qualifiers.N "__emplace_back_assume_capacity" ((Tref (Qconst Tint)) :: nil))) ((Apack ((Atype t559) :: nil)) :: nil)).
#[local] Definition n41522 : name := (Ninst (Nscoped n431 (Nfunction function_qualifiers.N "__emplace_back_slow_path" ((Tref (Qconst Tint)) :: nil))) ((Apack ((Atype t559) :: nil)) :: nil)).
#[local] Definition t21868 : type := (Tref (Qconst Tint)).
#[local] Definition t21869 : type := (Tptr Tint).
#[local] Definition t21870 : type := (Tref (Qconst Tint)).
#[local] Definition t21871 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t21846 :: t21869 :: t21870 :: nil)).
#[local] Definition n41523 : name := (Ninst (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t28) :: nil)) (Nfunction function_qualifiers.N "construct" (t21846 :: t21869 :: t21870 :: nil))) ((Atype Tint) :: (Apack ((Atype t559) :: nil)) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition n41525 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "__annotate_shrink" (Tulong :: nil))).
#[local] Definition t21873 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t14146 :: t14146 :: nil)).
#[local] Definition n41538 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "__annotate_new" (Tulong :: nil))).
#[local] Definition n41540 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "__recommend" (Tulong :: nil))).
#[local] Definition t21882 : type := (Tptr (Qconst Tint)).
#[local] Definition n41548 : name := (Nscoped n431 (Nfunction function_qualifiers.N "__swap_out_circular_buffer" ((Tref (Tnamed n9407)) :: nil))).
#[local] Definition t21890 : type := (Tref (Tnamed n9407)).
#[local] Definition t21891 : type := (Tref t28).
#[local] Definition t21892 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t21891 :: t9 :: t9 :: t9 :: nil)).
#[local] Definition n41549 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__uninitialized_allocator_relocate" (t21891 :: t9 :: t9 :: t9 :: nil))) ((Atype t28) :: (Atype t9) :: nil)).
#[local] Definition t21894 : type := (Tref (Qconst Tint)).
#[local] Definition n41551 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "__annotate_contiguous_container" (t2 :: t2 :: nil))).
#[local] Definition t21895 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: t2 :: t2 :: nil)).
#[local] Definition n41552 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__annotate_contiguous_container" (t2 :: t2 :: t2 :: t2 :: nil))) ((Atype t28) :: nil)).
#[local] Definition n41553 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "__annotate_increase" (Tulong :: nil))).
#[local] Definition n41554 : name := (Nscoped n431 (Nid "_ConstructTransaction")).
#[local] Definition n41555 : name := (Nscoped n41554 (Nctor (t2193 :: Tulong :: nil))).
#[local] Definition n41556 : name := (Nscoped n41554 Ndtor).
#[local] Definition t21897 : type := (Tptr Tint).
#[local] Definition t21898 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t21846 :: t21897 :: nil)).
#[local] Definition n41557 : name := (Ninst (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t28) :: nil)) (Nfunction function_qualifiers.N "destroy" (t21846 :: t21897 :: nil))) ((Atype Tint) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition n41560 : name := (Nscoped n431 (Nfunction function_qualifiers.N "__throw_length_error" nil)).
#[local] Definition n41800 : name := (Nscoped n651 (Nrecord_by_field "__cap_")).
#[local] Definition t22069 : type := (Tnamed n41800).
#[local] Definition n41806 : name := (Nscoped n651 (Nfunction function_qualifiers.N "clear" nil)).
#[local] Definition n41809 : name := (Nscoped n651 (Nfunction function_qualifiers.Nc "capacity" nil)).
#[local] Definition n41816 : name := (Nscoped n651 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition t22077 : type := (Tptr (Qconst t395)).
#[local] Definition t22084 : type := (Tptr (Qconst Tlonglong)).
#[local] Definition n41829 : name := (Nscoped n651 (Nfunction function_qualifiers.Nc "data" nil)).
#[local] Definition t22085 : type := (Tptr Tlonglong).
#[local] Definition t22086 : type :=
(Tfunction type CC_C Ar_Definite t22085 (t22085 :: nil)).
#[local] Definition n41830 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__to_address" (t22085 :: nil))) ((Atype Tlonglong) :: nil)).
#[local] Definition n41836 : name := (Nscoped n651 (Nfunction function_qualifiers.N "__base_destruct_at_end" (t1968 :: nil))).
#[local] Definition n41837 : name := (Nscoped n651 (Nfunction function_qualifiers.Nc "__annotate_shrink" (Tulong :: nil))).
#[local] Definition n41856 : name := (Nscoped n651 (Nfunction function_qualifiers.Nc "__annotate_contiguous_container" (t2 :: t2 :: nil))).
#[local] Definition n41857 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__annotate_contiguous_container" (t2 :: t2 :: t2 :: t2 :: nil))) ((Atype t56) :: nil)).
#[local] Definition t22113 : type := (Tptr Tlonglong).
#[local] Definition t22114 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t2794 :: t22113 :: nil)).
#[local] Definition n41862 : name := (Ninst (Nscoped (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t56) :: nil)) (Nfunction function_qualifiers.N "destroy" (t2794 :: t22113 :: nil))) ((Atype Tlonglong) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition n41994 : name := (Nscoped n2356 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n43173 : name := (Nscoped n7278 (Nrecord_by_field "__cap_")).
#[local] Definition t22950 : type := (Tnamed n43173).
#[local] Definition n43191 : name := (Nscoped n7278 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n43343 : name := (Nscoped n7576 (Nrecord_by_field "__cap_")).
#[local] Definition t23050 : type := (Tnamed n43343).
#[local] Definition n43360 : name := (Nscoped n7576 (Nfunction function_qualifiers.Nc "empty" nil)).
#[local] Definition n43362 : name := (Nscoped n7576 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition t25552 : type := (Tref (Qconst Tulong)).
#[local] Definition n47017 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "min" (t25552 :: t25552 :: t19677 :: nil))) ((Atype Tulong) :: (Atype t19677) :: nil)).
#[local] Definition t25554 : type := (Tref (Qconst Tulong)).
#[local] Definition n47019 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "min" (t25554 :: t25554 :: nil))) ((Atype Tulong) :: nil)).
#[local] Definition t25555 : type :=
(Tfunction type CC_C Ar_Definite t25552 (t25552 :: t25552 :: t19677 :: nil)).
#[local] Definition n49348 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t28) :: nil)).
#[local] Definition t27109 : type := (Trv_ref Tint).
#[local] Definition n49350 : name := (Ninst (Nscoped n49348 (Nfunction function_qualifiers.N "construct" (t21846 :: t21869 :: t27109 :: nil))) ((Atype Tint) :: (Apack ((Atype Tint) :: nil)) :: (Avalue (Eint 0%Z Tint)) :: nil)).
#[local] Definition n49489 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator_traits")) ((Atype t56) :: nil)).
#[local] Definition n50150 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t9) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n50155 : name := (Nscoped n50150 Ndtor).
#[local] Definition n50156 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t28) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n50338 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t231) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n50344 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t56) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n50757 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__compressed_pair_padding")) ((Atype t487) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n50758 : name := (Nscoped n50757 (Nctor nil)).
#[local] Definition n50763 : name := (Nscoped n50757 Ndtor).
#[local] Definition n51132 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__allocation_result")) ((Atype t9) :: nil)).
#[local] Definition n51138 : name := (Nscoped n51132 Ndtor).
#[local] Definition t28471 : type := (Tref t28).
#[local] Definition n51416 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__allocate_at_least" (t28471 :: Tulong :: nil))) ((Atype t28) :: nil)).
#[local] Definition t28786 : type := (Tref (Qconst Tulong)).
#[local] Definition n51745 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "max" (t28786 :: t28786 :: t19677 :: nil))) ((Atype Tulong) :: (Atype t19677) :: nil)).
#[local] Definition t28790 : type := (Tref (Qconst Tulong)).
#[local] Definition n51747 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "max" (t28790 :: t28790 :: nil))) ((Atype Tulong) :: nil)).
#[local] Definition t28791 : type :=
(Tfunction type CC_C Ar_Definite t28786 (t28786 :: t28786 :: t19677 :: nil)).
#[local] Definition t29306 : type := (Tref t28).
#[local] Definition n52416 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__allocator_destroy" (t29306 :: t9 :: t9 :: nil))) ((Atype t28) :: (Atype t9) :: (Atype t9) :: nil)).
#[local] Definition n52436 : name := (Nscoped n8927 (Nfunction function_qualifiers.N "__complete" nil)).
#[local] Definition n52573 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nfunction function_qualifiers.N "__make_exception_guard" (t1563 :: nil))) ((Atype t1563) :: nil)).
#[local] Definition t29342 : type := (Tref t28).
#[local] Definition t29343 : type := (Tref t9).
#[local] Definition n52639 : name := (Nscoped n2911 (Nctor (t29342 :: t29343 :: t29343 :: nil))).
#[local] Definition n52758 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__allocator_has_trivial_move_construct_v")) ((Atype t28) :: (Atype Tint) :: nil)).
#[local] Definition n52759 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__allocator_has_trivial_destroy_v")) ((Atype t28) :: (Atype Tint) :: nil)).
#[local] Definition t29651 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t21846 :: t21869 :: t27109 :: nil)).
#[local] Definition t29653 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t29306 :: t9 :: t9 :: nil)).
#[local] Definition t29898 : type :=
(Tfunction type CC_C Ar_Definite t25554 (t25554 :: t25554 :: nil)).
#[local] Definition n53192 : name := (Nscoped n9407 (Nrecord_by_field "__cap_")).
#[local] Definition t29967 : type := (Tnamed n53192).
#[local] Definition n53195 : name := (Nscoped n53192 Ndtor).
#[local] Definition n53196 : name := (Nscoped n9407 (Nctor (Tulong :: Tulong :: t3227 :: nil))).
#[local] Definition n53197 : name := (Nscoped n9407 Ndtor).
#[local] Definition n53198 : name := (Nscoped n9407 (Nfunction function_qualifiers.N "clear" nil)).
#[local] Definition n53199 : name := (Nscoped n9407 (Nfunction function_qualifiers.Nc "capacity" nil)).
#[local] Definition n53200 : name := (Nscoped n9407 (Nfunction function_qualifiers.N "__destruct_at_end" (t1963 :: nil))).
#[local] Definition n53201 : name := (Nscoped n9407 (Nfunction function_qualifiers.N "__destruct_at_end" (t1963 :: t4252 :: nil))).
#[local] Definition n55371 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nfunction function_qualifiers.N "sign" (Tint :: nil))).
#[local] Definition n55465 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Arena")).
#[local] Definition t31463 : type := (Tnamed n55465).
#[local] Definition n55486 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Averages")).
#[local] Definition t31495 : type := (Tnamed n55486).
#[local] Definition t31525 : type := (Tnamed n11278).
#[local] Definition t31526 : type := (Tref (Qconst t31525)).
#[local] Definition n55564 : name := (Nscoped n685 (Nfunction function_qualifiers.Nc "empty" nil)).
#[local] Definition n55565 : name := (Nscoped n685 (Nop function_qualifiers.Nc OOSubscript (Tulong :: nil))).
#[local] Definition n55618 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "heap")) ((Atype t3685) :: nil)).
#[local] Definition n55971 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Range")).
#[local] Definition t31872 : type := (Tnamed n55971).
#[local] Definition n56002 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Sange")).
#[local] Definition t31883 : type := (Tnamed n56002).
#[local] Definition n56175 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Format")).
#[local] Definition t31940 : type := (Tnamed n56175).
#[local] Definition n56240 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Limit")).
#[local] Definition t32012 : type := (Tnamed n56240).
#[local] Definition n56253 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Delay")).
#[local] Definition t32027 : type := (Tnamed n56253).
#[local] Definition n56272 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Last")).
#[local] Definition t32103 : type := (Tnamed n56272).
#[local] Definition n56348 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Inc")).
#[local] Definition t32109 : type := (Tnamed n56348).
#[local] Definition t32157 : type := (Tnamed n12112).
#[local] Definition n56409 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Phases")).
#[local] Definition t32179 : type := (Tnamed n56409).
#[local] Definition n56422 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Proof")).
#[local] Definition t32195 : type := (Tnamed n56422).
#[local] Definition n56431 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Queue")).
#[local] Definition t32203 : type := (Tnamed n56431).
#[local] Definition n56469 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Reap")).
#[local] Definition t32225 : type := (Tnamed n56469).
#[local] Definition n56477 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Reluctant")).
#[local] Definition t32231 : type := (Tnamed n56477).
#[local] Definition n56545 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Stats")).
#[local] Definition t32275 : type := (Tnamed n56545).
#[local] Definition n56581 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t32302 : type := (Tnamed n56581).
#[local] Definition t32303 : type := (Tptr t32302).
#[local] Definition t32304 : type := (Tnamed n661).
#[local] Definition t32306 : type := (Tref t32304).
#[local] Definition n56663 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition t32377 : type := (Tnamed n12259).
#[local] Definition t32378 : type := (Tptr t32377).
#[local] Definition t32379 : type := (Tnamed n12298).
#[local] Definition t32380 : type := (Tptr t32379).
#[local] Definition t32381 : type := (Tarray t32027 2).
#[local] Definition t32382 : type := (Tptr t32195).
#[local] Definition t32383 : type := (Tnamed n56663).
#[local] Definition t32384 : type := (Tptr t32383).
#[local] Definition n56664 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "External")).
#[local] Definition t32385 : type := (Tnamed n56664).
#[local] Definition t32386 : type := (Tptr t32385).
#[local] Definition n56665 : name := (Nscoped n56663 (Nid "Mode")).
#[local] Definition t32387 : type := (Tenum n56665).
#[local] Definition n56669 : name := (Nscoped n56663 (Nfunction function_qualifiers.Nc "require_mode" (t32387 :: nil))).
#[local] Definition n56675 : name := (Nscoped n56663 (Nfunction function_qualifiers.Nc "vidx" (Tint :: nil))).
#[local] Definition n56676 : name := (Nscoped n56663 (Nfunction function_qualifiers.Nc "vlit" (Tint :: nil))).
#[local] Definition n56682 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "var" (Tint :: nil))).
#[local] Definition t32390 : type :=
(Tfunction type CC_C Ar_Definite (Tref t407) (Tulong :: nil)).
#[local] Definition n56690 : name := (Nscoped n56663 (Nfunction function_qualifiers.Nc "watching" nil)).
#[local] Definition n56691 : name := (Nscoped n56663 (Nfunction function_qualifiers.Nc "get_trail_size" nil)).
#[local] Definition n56695 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "watches" (Tint :: nil))).
#[local] Definition t32406 : type :=
(Tfunction type CC_C Ar_Definite (Tref t435) (Tulong :: nil)).
#[local] Definition t32408 : type :=
(Tfunction type CC_C Ar_Definite (Tref Tschar) (Tulong :: nil)).
#[local] Definition t32410 : type :=
(Tfunction type CC_C Ar_Definite Tschar (Tint :: nil)).
#[local] Definition n56737 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "set_val" (Tint :: Tschar :: nil))).
#[local] Definition n56749 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "assignment_level" (Tint :: t4006 :: nil))).
#[local] Definition n56752 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "search_assign" (Tint :: t4006 :: nil))).
#[local] Definition n56753 : name := (Nscoped n56665 (Nid "SEARCH")).
#[local] Definition n56754 : name := (Nscoped n56663 (Nid "decision_reason")).
#[local] Definition t32422 : type :=
(Tfunction type CC_C Ar_Variadic Tvoid (t2 :: nil)).
#[local] Definition n56756 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "search_assume_decision" (Tint :: nil))).
#[local] Open Scope pstring_scope.

cpp.prog source
  abi (abi.mkT int_rank.Ilong Signed Signed Little lang_version.Cpp17)
  defns
    (Dfunction (* __builtin_memcpy(void *, const void *, __size_t) *) n1
      (Build_Func t1
        (((localname.anon 0), t1) :: ((localname.anon 1), t2) :: ((localname.anon 2), Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "__builtin_memcpy"))))
    (Dfunction (* std::forward<const int &>(__libcpp_remove_reference_t<const int &> &) *) n1391
      (Build_Func t647
        (("__t", t646) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "forward"))))
    (Dfunction (* __builtin_is_constant_evaluated() *) n1644
      (Build_Func Tbool
        nil CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "__builtin_is_constant_evaluated"))))
    (Dfunction (* std::move<int *&>(int *&) *) n2914
      (Build_Func t1569
        (("__t", t1568) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "move"))))
    (Dfunction (* __builtin_operator_new(__size_t) *) n3401
      (Build_Func t1
        (((localname.anon 0), Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Builtin "__builtin_operator_new"))))
    (Dfunction (* __builtin_operator_delete(void * ) *) n3402
      (Build_Func Tvoid
        (((localname.anon 0), t1) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "__builtin_operator_delete"))))
    (Dmethod (* CaDiCaL::Internal::notify_decision() *) n12402 false
      (Build_Method Tvoid n56663 QM nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod (* CaDiCaL::Internal::new_trail_level(int) *) n12701 false
      (Build_Method Tvoid n56663 QM (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dfunction (* __builtin_prefetch(const void * ) *) n12895
      (Build_Func Tvoid
        (((localname.anon 0), t2) :: nil) CC_C Ar_Variadic exception_spec.NoThrow
        (Some (Builtin "__builtin_prefetch"))))
    (Dvariable (* std::integral_constant<bool, true>::value *) n34058 (Qconst Tbool)
      (global_init.Init (Ebool true)))
    (Dstruct (* std::integral_constant<bool, false> *) n13069
      (Some
        (Build_Struct nil
          nil (nil) (nil) (Nscoped n13069 Ndtor) true None
          POD 1 1)))
    (Dconstructor (* std::integral_constant<bool, false>::integral_constant() *) n13070
      (Build_Ctor n13069 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Ddestructor (* std::integral_constant<bool, false>::~integral_constant() *) n13075
      (Build_Dtor n13069 CC_C exception_spec.NoThrow (Some Defaulted)))
    (Dvariable (* std::__libcpp_numeric_limits<long>::__max *) n15044 (Qconst Tlong)
      (global_init.Init
        (Eif
          (Ecast Cl2r (Eglobal (Nscoped n15042 (Nid "is_signed")) (Qconst Tbool)))
          (Efunctional_cast (Cnoop Tlong) Tlong
            (Ebinop Bxor
              (Efunctional_cast (Cnoop Tlong) Tlong
                (Ecast (Cintegral Tlong)
                  (Eunop Ubnot (Eint 0%Z Tint) Tint)))
              (Ecast Cl2r (Eglobal (Nscoped n15042 (Nid "__min")) (Qconst Tlong))) Tlong))
          (Efunctional_cast (Cnoop Tlong) Tlong
            (Ecast (Cintegral Tlong)
              (Eunop Ubnot (Eint 0%Z Tint) Tint)))Tlong)))
    (Dmethod (* std::__libcpp_numeric_limits<long>::max() *) n15043 true
      (Build_Method Tlong n15042 QM nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecast Cl2r (Eglobal n15044 (Qconst Tlong)))) :: nil))))))
    (Dmethod (* std::numeric_limits<long>::max() *) n15148 true
      (Build_Method Tlong n15147 QM nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n15043 t5468))
                    nil)) :: nil))))))
    (Dfunction (* std::swap<int *>(int *&, int *&) *) n30262
      (Build_Func Tvoid
        (("__x", t14146) :: ("__y", t14146) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sdecl (
                    (Dvar "__t" t9
                      (Some
                        (Ecast Cl2r
                          (Ecall (Ebuiltin n2914 t14147)
                            ((Evar "__x" t14146) :: nil))))) :: nil)) ::
                (Sexpr
                  (Eassign (Evar "__x" t14146)
                    (Ecast Cl2r
                      (Ecall (Ebuiltin n2914 t14147)
                        ((Evar "__y" t14146) :: nil))) t9)) ::
                (Sexpr
                  (Eassign (Evar "__y" t14146)
                    (Ecast Cl2r
                      (Ecall (Ebuiltin n2914 t14147)
                        ((Evar "__t" t9) :: nil))) t9)) :: nil))))))
    (Dfunction (* std::__libcpp_is_constant_evaluated() *) n30301
      (Build_Func Tbool
        nil CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecall (Ebuiltin n1644 t14194)
                    nil)) :: nil))))))
    (Dfunction (* operator new(std::size_t, void * ) *) n35219
      (Build_Func t1
        (((localname.anon 0), Tulong) :: ("__p", t1) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecast Cl2r (Evar "__p" t1))) :: nil))))))
    (Denum (* std::__element_count *) n35918 Tulong nil)
    (Dfunction (* std::__is_overaligned_for_new(size_t) *) n35917
      (Build_Func Tbool
        (("__align", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ebinop Bgt
                    (Ecast Cl2r (Evar "__align" Tulong)) (Eint 16%Z Tulong) Tbool)) :: nil))))))
    (Dfunction (* std::__libcpp_allocate<int>(__element_count, size_t) *) n35923
      (Build_Func t18169
        (("__n", t18155) :: ("__align", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sdecl (
                    (Dvar "__size" Tulong
                      (Some
                        (Ebinop Bmul
                          (Estatic_cast (Cintegral Tulong) Tulong
                            (Ecast Cl2r (Evar "__n" t18155))) (Esizeof (inl Tint) Tulong) Tulong))) :: nil)) ::
                (Sif None None
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n35917 t18157))
                    (
                      (Ecast Cl2r (Evar "__align" Tulong)) :: nil))
                  (Sreturn_val
                    (Estatic_cast (Cbitcast t18170) t18170
                      (Ecall (Ebuiltin n3401 t18160)
                        (
                          (Ecast Cl2r (Evar "__size" Tulong)) ::
                          (Estatic_cast (Cintegral t18161) t18161
                            (Ecast Cl2r (Evar "__align" Tulong))) :: nil)))) Sskip) ::
                (Sreturn_val
                  (Estatic_cast (Cbitcast t18170) t18170
                    (Ecall (Ebuiltin n3401 t18162)
                      (
                        (Ecast Cl2r (Evar "__size" Tulong)) :: nil)))) :: nil))))))
    (Dfunction (* std::__libcpp_deallocate<int>(__type_identity_t<int> *, __element_count, size_t) *) n35973
      (Build_Func Tvoid
        (("__ptr", t18267) :: ("__n", t18155) :: ("__align", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sdecl (
                    (Dvar "__size" Tulong
                      (Some
                        (Ebinop Bmul
                          (Estatic_cast (Cintegral Tulong) Tulong
                            (Ecast Cl2r (Evar "__n" t18155))) (Esizeof (inl Tint) Tulong) Tulong))) :: nil)) ::
                (Sif None None
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n35917 t18157))
                    (
                      (Ecast Cl2r (Evar "__align" Tulong)) :: nil))
                  (Sreturn_val
                    (Ecall (Ebuiltin n3402 t18262)
                      (
                        (Ecast (Cbitcast t1)
                          (Ecast Cl2r (Evar "__ptr" t18267))) ::
                        (Estatic_cast (Cintegral t18161) t18161
                          (Ecast Cl2r (Evar "__align" Tulong))) :: nil))) Sskip) ::
                (Sreturn_val
                  (Ecall (Ebuiltin n3402 t18263)
                    (
                      (Ecast (Cbitcast t1)
                        (Ecast Cl2r (Evar "__ptr" t18267))) :: nil))) :: nil))))))
    (Dstruct (* std::allocator<int> *) n324
      (Some
        (Build_Struct (
            (mkBase n36215
              (Build_LayoutInfo 0)) :: nil)
          nil (nil) (nil) (Nscoped n324 Ndtor) true None
          Standard 1 1)))
    (Dmethod (* std::allocator<int>::allocate(size_t) *) n36180 false
      (Build_Method t1963 n324 QM (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (nil)) ::
                (Sif None None
                  (Ebinop Bgt
                    (Ecast Cl2r (Evar "__n" Tulong))
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n36181 t18442))
                      (
                        (Ecast (Cnoop (Tref (Qconst t28)))
                          (Ederef (Ethis t18444) t28)) :: nil)) Tbool)
                  (Sexpr
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n35910 t18360))
                      nil)) Sskip) ::
                (Sif None None
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30301 t14194))
                    nil)
                  (Sseq (
                      (Sreturn_val
                        (Estatic_cast (Cbitcast t1963) t1963
                          (Ecall
                            (Ecast Cfun2ptr (Eglobal n36072 t18162))
                            (
                              (Ebinop Bmul
                                (Ecast Cl2r (Evar "__n" Tulong)) (Esizeof (inl Tint) Tulong) Tulong) :: nil)))) :: nil))
                  (Sseq (
                      (Sreturn_val
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n35923 t18445))
                          (
                            (Efunctional_cast (Cintegral t18155) t18155
                              (Ecast Cl2r (Evar "__n" Tulong))) ::
                            (Eimplicit (Ealignof (inl Tint) Tulong)) :: nil))) :: nil))) :: nil))))))
    (Dmethod (* std::allocator<int>::deallocate(int *, size_t) *) n36182 false
      (Build_Method Tvoid n324 QM (("__p", t1963) :: ("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30301 t14194))
                    nil)
                  (Sseq (
                      (Sexpr
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n36074 t18263))
                          (
                            (Ecast (Cbitcast t1)
                              (Ecast Cl2r (Evar "__p" t1963))) :: nil))) :: nil))
                  (Sseq (
                      (Sexpr
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n35973 t18447))
                          (
                            (Ecast Cl2r (Evar "__p" t1963)) ::
                            (Efunctional_cast (Cintegral t18155) t18155
                              (Ecast Cl2r (Evar "__n" Tulong))) ::
                            (Eimplicit (Ealignof (inl Tint) Tulong)) :: nil))) :: nil))) :: nil))))))
    (Dmethod (* std::allocator<int>::max_size() const *) n36204 false
      (Build_Method Tulong n324 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Bdiv
                    (Efunctional_cast (Cnoop Tulong) Tulong
                      (Ecast (Cintegral Tulong)
                        (Eunop Ubnot (Eint 0%Z Tint) Tint))) (Esizeof (inl Tint) Tulong) Tulong)) :: nil))))))
    (Dmethod (* std::allocator<int>::construct<int, const int &>(int *, const int &) *) n36207 false
      (Build_Method Tvoid n324 QM (("__p", t18461) :: ("__args", t18465) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Enew (n35219,
                    (Tfunction type CC_C Ar_Definite t1 (Tulong :: t1 :: nil))) (
                      (Ecstyle_cast (Cnoop t1) t1
                        (Ecast (Cbitcast t1)
                          (Ecast Cl2r (Evar "__p" t18461)))) :: nil) new_form.NonAllocating Tint None
                    (Some
                      (Ecast Cl2r
                        (Ecall (Ebuiltin n1391 t14954)
                          ((Evar "__args" t18465) :: nil)))))) :: nil))))))
    (Dstruct (* std::allocator<long long> *) n352
      (Some
        (Build_Struct (
            (mkBase n36353
              (Build_LayoutInfo 0)) :: nil)
          nil (nil) (nil) (Nscoped n352 Ndtor) true None
          Standard 1 1)))
    (Dmethod (* std::allocator<long long>::destroy(pointer) *) n36346 false
      (Build_Method Tvoid n352 QM (("__p", t1968) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Epseudo_destructor true Tlonglong
                    (Ecast Cl2r (Evar "__p" t1968)))) :: nil))))))
    (Dstruct (* std::__less<> *) n37721
      (Some
        (Build_Struct nil
          nil (nil) (nil) (Nscoped n37721 Ndtor) true None
          POD 1 1)))
    (Dmethod (* std::__less<>::operator()<unsigned long, unsigned long>(const unsigned long &, const unsigned long &) const *) n37722 false
      (Build_Method Tbool n37721 QC (("__lhs", t19670) :: ("__rhs", t19671) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Blt
                    (Ecast Cl2r (Evar "__lhs" t19670))
                    (Ecast Cl2r (Evar "__rhs" t19671)) Tbool)) :: nil))))))
    (Dconstructor (* std::__less<>::__less() *) n37724
      (Build_Ctor n37721 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Ddestructor (* std::__less<>::~__less() *) n37729
      (Build_Dtor n37721 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct (* std::vector<int> *) n431
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t1963 false
              (Some
                (Ecast (Cnull2ptr t1963) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t1963 false
              (Some
                (Ecast (Cnull2ptr t1963) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t21845 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n431 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<int>::size() const *) n41495 false
      (Build_Method Tulong n431 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember true (Ethis t21854) (Field (field_name.Id "__end_") false t1963)))
                        (Ecast Cl2r
                          (Emember true (Ethis t21854) (Field (field_name.Id "__begin_") false t1963))) Tlong)))) :: nil))))))
    (Dmethod (* std::vector<int>::capacity() const *) n41489 false
      (Build_Method Tulong n431 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis t21854) (Field (Nrecord_by_field "__cap_") false t21845)) (Field (field_name.Id "__cap_") false t1963)))
                        (Ecast Cl2r
                          (Emember true (Ethis t21854) (Field (field_name.Id "__begin_") false t1963))) Tlong)))) :: nil))))))
    (Dmethod (* std::vector<int>::max_size() const *) n41514 false
      (Build_Method Tulong n431 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Eandclean
                    (Ecast Cl2r
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n47019 t29898))
                        (
                          (Ematerialize_temp
                            (Ecast (Cnoop (Qconst Tulong))
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n36181 t18442))
                                (
                                  (Emember false
                                    (Emember true (Ethis t21854) (Field (Nrecord_by_field "__cap_") false t21845)) (Field (field_name.Id "__alloc_") false t28)) :: nil))) Lvalue) ::
                          (Ematerialize_temp
                            (Ecast (Cintegral (Qconst Tulong))
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n15148
                                    (Tfunction type CC_C Ar_Definite Tlong nil)))
                                nil)) Lvalue) :: nil))))) :: nil))))))
    (Dmethod (* std::vector<int>::data() const *) n41517 false
      (Build_Method t21863 n431 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecast (Cnoop t21863)
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n41518 t21865))
                      (
                        (Ecast Cl2r
                          (Emember true (Ethis t21854) (Field (field_name.Id "__begin_") false t1963))) :: nil)))) :: nil))))))
    (Dmethod (* std::vector<int>::push_back(const_reference) *) n41519 false
      (Build_Method Tvoid n431 QM (("__x", t2189) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n41520, Direct,
                        (Tfunction type CC_C Ar_Definite (Tref Tint) (t21867 :: nil)))) (Ethis t140) ((Evar "__x" t2189) :: nil))) :: nil))))))
    (Dmethod (* std::vector<int>::emplace_back<const int &>(const int &) *) n41520 false
      (Build_Method (Tref Tint) n431 QM (("__args", t21867) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "__end" t1963
                      (Some
                        (Ecast Cl2r
                          (Emember true (Ethis t140) (Field (field_name.Id "__end_") false t1963))))) :: nil)) ::
                (Sif None None
                  (Ebinop Blt
                    (Ecast Cl2r (Evar "__end" t1963))
                    (Ecast Cl2r
                      (Emember false
                        (Emember true (Ethis t140) (Field (Nrecord_by_field "__cap_") false t21845)) (Field (field_name.Id "__cap_") false t1963))) Tbool)
                  (Sseq (
                      (Sexpr
                        (Emember_call true
                          (inl (n41521, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid (t21868 :: nil)))) (Ethis t140) (
                            (Ecall (Ebuiltin n1391 t14954)
                              ((Evar "__args" t21867) :: nil)) :: nil))) ::
                      (Sexpr
                        (Epreinc (Evar "__end" t1963) t1963)) :: nil))
                  (Sseq (
                      (Sexpr
                        (Eassign (Evar "__end" t1963)
                          (Emember_call true
                            (inl (n41522, Direct,
                                (Tfunction type CC_C Ar_Definite t1963 (t21894 :: nil)))) (Ethis t140) (
                              (Ecall (Ebuiltin n1391 t14954)
                                ((Evar "__args" t21867) :: nil)) :: nil)) t1963)) :: nil))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t140) (Field (field_name.Id "__end_") false t1963))
                    (Ecast Cl2r (Evar "__end" t1963)) t1963)) ::
                (Sreturn_val
                  (Ederef
                    (Ebinop Bsub
                      (Ecast Cl2r (Evar "__end" t1963)) (Eint 1%Z Tint) t1963) Tint)) :: nil))))))
    (Dmethod (* std::vector<int>::__emplace_back_assume_capacity<const int &>(const int &) *) n41521 false
      (Build_Method Tvoid n431 QM (("__args", t21868) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "__tx" (Tnamed n41554)
                      (Some
                        (Econstructor n41555 (
                            (Ederef (Ethis t140) t139) ::
                            (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) :: nil) (Tnamed n41554)))) :: nil)) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n41523 t21871))
                    (
                      (Emember false
                        (Emember true (Ethis t140) (Field (Nrecord_by_field "__cap_") false t21845)) (Field (field_name.Id "__alloc_") false t28)) ::
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n41518 t21865))
                        (
                          (Ecast Cl2r
                            (Emember false (Evar "__tx" (Tnamed n41554)) (Field (field_name.Id "__pos_") false t1963))) :: nil)) ::
                      (Ecall (Ebuiltin n1391 t14954)
                        ((Evar "__args" t21868) :: nil)) :: nil))) ::
                (Sexpr
                  (Epreinc
                    (Emember false (Evar "__tx" (Tnamed n41554)) (Field (field_name.Id "__pos_") false t1963)) t1963)) :: nil))))))
    (Dstruct (* std::vector<int>::(anonymous struct) *) n41480
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__cap_") t1963 false
              (Some
                (Ecast (Cnull2ptr t1963) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__padding1_562_") (Tnamed n50150) false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__alloc_") t28 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__padding2_562_") (Tnamed n50156) false None
              (Build_LayoutInfo 0)) :: nil) (nil) (nil) (Nscoped n41480 Ndtor) true None
          Standard 8 8)))
    (Dmethod (* std::vector<int>::__recommend(size_type) const *) n41540 false
      (Build_Method Tulong n431 QC (("__new_size", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "__ms" (Qconst Tulong)
                      (Some
                        (Emember_call true
                          (inl (n41514, Direct,
                              (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21854) nil))) :: nil)) ::
                (Sif None None
                  (Ebinop Bgt
                    (Ecast Cl2r (Evar "__new_size" Tulong))
                    (Ecast Cl2r (Evar "__ms" (Qconst Tulong))) Tbool)
                  (Sexpr
                    (Ecall
                      (Ecast Cfun2ptr
                        (Emember true (Ethis t21854) (Static n41560 t18360)))
                      nil)) Sskip) ::
                (Sdecl (
                    (Dvar "__cap" (Qconst Tulong)
                      (Some
                        (Emember_call true
                          (inl (n41489, Direct,
                              (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21854) nil))) :: nil)) ::
                (Sif None None
                  (Ebinop Bge
                    (Ecast Cl2r (Evar "__cap" (Qconst Tulong)))
                    (Ebinop Bdiv
                      (Ecast Cl2r (Evar "__ms" (Qconst Tulong)))
                      (Ecast (Cintegral Tulong) (Eint 2%Z Tint)) Tulong) Tbool)
                  (Sreturn_val
                    (Ecast Cl2r (Evar "__ms" (Qconst Tulong)))) Sskip) ::
                (Sreturn_val
                  (Eandclean
                    (Ecast Cl2r
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n51747
                            (Tfunction type CC_C Ar_Definite t28790 (t28790 :: t28790 :: nil))))
                        (
                          (Ematerialize_temp
                            (Ecast (Cnoop (Qconst Tulong))
                              (Ebinop Bmul
                                (Ecast (Cintegral Tulong) (Eint 2%Z Tint))
                                (Ecast Cl2r (Evar "__cap" (Qconst Tulong))) Tulong)) Lvalue) ::
                          (Ecast (Cnoop (Tref (Qconst Tulong))) (Evar "__new_size" Tulong)) :: nil))))) :: nil))))))
    (Dmethod (* std::vector<int>::__swap_out_circular_buffer(__split_buffer<value_type, allocator_type &> &) *) n41548 false
      (Build_Method Tvoid n431 QM (("__v", t21890) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n41487, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid nil)))
                    (Ecast (Cnoop t21854) (Ethis t140)) nil)) ::
                (Sdecl (
                    (Dvar "__new_begin" t1963
                      (Some
                        (Ebinop Bsub
                          (Ecast Cl2r
                            (Emember false (Evar "__v" t21890) (Field (field_name.Id "__begin_") false t1963)))
                          (Ebinop Bsub
                            (Ecast Cl2r
                              (Emember true (Ethis t140) (Field (field_name.Id "__end_") false t1963)))
                            (Ecast Cl2r
                              (Emember true (Ethis t140) (Field (field_name.Id "__begin_") false t1963))) Tlong) t1963))) :: nil)) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n41549 t21892))
                    (
                      (Emember false
                        (Emember true (Ethis t140) (Field (Nrecord_by_field "__cap_") false t21845)) (Field (field_name.Id "__alloc_") false t28)) ::
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n41518 t21865))
                        (
                          (Ecast Cl2r
                            (Emember true (Ethis t140) (Field (field_name.Id "__begin_") false t1963))) :: nil)) ::
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n41518 t21865))
                        (
                          (Ecast Cl2r
                            (Emember true (Ethis t140) (Field (field_name.Id "__end_") false t1963))) :: nil)) ::
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n41518 t21865))
                        (
                          (Ecast Cl2r (Evar "__new_begin" t1963)) :: nil)) :: nil))) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "__v" t21890) (Field (field_name.Id "__begin_") false t1963))
                    (Ecast Cl2r (Evar "__new_begin" t1963)) t1963)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t140) (Field (field_name.Id "__end_") false t1963))
                    (Ecast Cl2r
                      (Emember true (Ethis t140) (Field (field_name.Id "__begin_") false t1963))) t1963)) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30262 t21873))
                    (
                      (Emember true (Ethis t140) (Field (field_name.Id "__begin_") false t1963)) ::
                      (Emember false (Evar "__v" t21890) (Field (field_name.Id "__begin_") false t1963)) :: nil))) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30262 t21873))
                    (
                      (Emember true (Ethis t140) (Field (field_name.Id "__end_") false t1963)) ::
                      (Emember false (Evar "__v" t21890) (Field (field_name.Id "__end_") false t1963)) :: nil))) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n30262 t21873))
                    (
                      (Emember false
                        (Emember true (Ethis t140) (Field (Nrecord_by_field "__cap_") false t21845)) (Field (field_name.Id "__cap_") false t1963)) ::
                      (Emember false
                        (Emember false (Evar "__v" t21890) (Field (Nrecord_by_field "__cap_") false t29967)) (Field (field_name.Id "__cap_") false t1963)) :: nil))) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "__v" t21890) (Field (field_name.Id "__first_") false t1963))
                    (Ecast Cl2r
                      (Emember false (Evar "__v" t21890) (Field (field_name.Id "__begin_") false t1963))) t1963)) ::
                (Sexpr
                  (Emember_call true
                    (inl (n41538, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil))))
                    (Ecast (Cnoop t21854) (Ethis t140)) (
                      (Emember_call true
                        (inl (n41495, Direct,
                            (Tfunction type CC_C Ar_Definite Tulong nil)))
                        (Ecast (Cnoop t21854) (Ethis t140)) nil) :: nil))) :: nil))))))
    (Dmethod (* std::vector<int>::__emplace_back_slow_path<const int &>(const int &) *) n41522 false
      (Build_Method t1963 n431 QM (("__args", t21894) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "__v" (Tnamed n9407)
                      (Some
                        (Econstructor n53196 (
                            (Emember_call true
                              (inl (n41540, Direct,
                                  (Tfunction type CC_C Ar_Definite Tulong (Tulong :: nil))))
                              (Ecast (Cnoop t21854) (Ethis t140)) (
                                (Ebinop Badd
                                  (Emember_call true
                                    (inl (n41495, Direct,
                                        (Tfunction type CC_C Ar_Definite Tulong nil)))
                                    (Ecast (Cnoop t21854) (Ethis t140)) nil)
                                  (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) Tulong) :: nil)) ::
                            (Emember_call true
                              (inl (n41495, Direct,
                                  (Tfunction type CC_C Ar_Definite Tulong nil)))
                              (Ecast (Cnoop t21854) (Ethis t140)) nil) ::
                            (Emember false
                              (Emember true (Ethis t140) (Field (Nrecord_by_field "__cap_") false t21845)) (Field (field_name.Id "__alloc_") false t28)) :: nil) (Tnamed n9407)))) :: nil)) ::
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n41523 t21871))
                    (
                      (Emember false
                        (Emember true (Ethis t140) (Field (Nrecord_by_field "__cap_") false t21845)) (Field (field_name.Id "__alloc_") false t28)) ::
                      (Ecall
                        (Ecast Cfun2ptr (Eglobal n41518 t21865))
                        (
                          (Ecast Cl2r
                            (Emember false (Evar "__v" (Tnamed n9407)) (Field (field_name.Id "__end_") false t1963))) :: nil)) ::
                      (Ecall (Ebuiltin n1391 t14954)
                        ((Evar "__args" t21894) :: nil)) :: nil))) ::
                (Sexpr
                  (Epostinc
                    (Emember false (Evar "__v" (Tnamed n9407)) (Field (field_name.Id "__end_") false t1963)) t1963)) ::
                (Sexpr
                  (Emember_call true
                    (inl (n41548, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t21890 :: nil)))) (Ethis t140) ((Evar "__v" (Tnamed n9407)) :: nil))) ::
                (Sreturn_val
                  (Ecast Cl2r
                    (Emember true (Ethis t140) (Field (field_name.Id "__end_") false t1963)))) :: nil))))))
    (Dmethod (* std::vector<int>::__annotate_contiguous_container(const void *, const void * ) const *) n41551 false
      (Build_Method Tvoid n431 QC (("__old_mid", t2) :: ("__new_mid", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n41552 t21895))
                    (
                      (Ecast (Cbitcast t2)
                        (Emember_call true
                          (inl (n41517, Direct,
                              (Tfunction type CC_C Ar_Definite t21863 nil))) (Ethis t21854) nil)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41517, Direct,
                                (Tfunction type CC_C Ar_Definite t21863 nil))) (Ethis t21854) nil)
                          (Emember_call true
                            (inl (n41489, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21854) nil) t21863)) ::
                      (Ecast Cl2r (Evar "__old_mid" t2)) ::
                      (Ecast Cl2r (Evar "__new_mid" t2)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<int>::__annotate_new(size_type) const *) n41538 false
      (Build_Method Tvoid n431 QC (("__current_size", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n41551, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: nil)))) (Ethis t21854) (
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41517, Direct,
                                (Tfunction type CC_C Ar_Definite t21863 nil))) (Ethis t21854) nil)
                          (Emember_call true
                            (inl (n41489, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21854) nil) t21863)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41517, Direct,
                                (Tfunction type CC_C Ar_Definite t21863 nil))) (Ethis t21854) nil)
                          (Ecast Cl2r (Evar "__current_size" Tulong)) t21863)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<int>::__annotate_delete() const *) n41487 false
      (Build_Method Tvoid n431 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n41551, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: nil)))) (Ethis t21854) (
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41517, Direct,
                                (Tfunction type CC_C Ar_Definite t21863 nil))) (Ethis t21854) nil)
                          (Emember_call true
                            (inl (n41495, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21854) nil) t21863)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41517, Direct,
                                (Tfunction type CC_C Ar_Definite t21863 nil))) (Ethis t21854) nil)
                          (Emember_call true
                            (inl (n41489, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21854) nil) t21863)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<int>::__annotate_increase(size_type) const *) n41553 false
      (Build_Method Tvoid n431 QC (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n41551, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: nil)))) (Ethis t21854) (
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41517, Direct,
                                (Tfunction type CC_C Ar_Definite t21863 nil))) (Ethis t21854) nil)
                          (Emember_call true
                            (inl (n41495, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21854) nil) t21863)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Ebinop Badd
                            (Emember_call true
                              (inl (n41517, Direct,
                                  (Tfunction type CC_C Ar_Definite t21863 nil))) (Ethis t21854) nil)
                            (Emember_call true
                              (inl (n41495, Direct,
                                  (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21854) nil) t21863)
                          (Ecast Cl2r (Evar "__n" Tulong)) t21863)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<int>::__annotate_shrink(size_type) const *) n41525 false
      (Build_Method Tvoid n431 QC (("__old_size", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n41551, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: nil)))) (Ethis t21854) (
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41517, Direct,
                                (Tfunction type CC_C Ar_Definite t21863 nil))) (Ethis t21854) nil)
                          (Ecast Cl2r (Evar "__old_size" Tulong)) t21863)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41517, Direct,
                                (Tfunction type CC_C Ar_Definite t21863 nil))) (Ethis t21854) nil)
                          (Emember_call true
                            (inl (n41495, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t21854) nil) t21863)) :: nil))) :: nil))))))
    (Dstruct (* std::vector<int>::_ConstructTransaction *) n41554
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__v_") t2193 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__pos_") t1963 false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "__new_end_") (Qconst t21882) false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n41554 Ndtor) false None
          Unspecified 24 8)))
    (Dconstructor (* std::vector<int>::_ConstructTransaction::_ConstructTransaction(vector<int> &, size_type) *) n41555
      (Build_Ctor n41554 (("__v", t2193) :: ("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined ((
              (Build_Initializer (InitField (field_name.Id "__v_")) (Evar "__v" t2193)) ::
              (Build_Initializer (InitField (field_name.Id "__pos_"))
                (Ecast Cl2r
                  (Emember false (Evar "__v" t2193) (Field (field_name.Id "__end_") false t1963)))) ::
              (Build_Initializer (InitField (field_name.Id "__new_end_"))
                (Ecast (Cnoop t21882)
                  (Ebinop Badd
                    (Ecast Cl2r
                      (Emember false (Evar "__v" t2193) (Field (field_name.Id "__end_") false t1963)))
                    (Ecast Cl2r (Evar "__n" Tulong)) t1963))) :: nil),
            (Sseq (
                (Sexpr
                  (Emember_call false
                    (inl (n41553, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil))))
                    (Ecast (Cnoop (Tref (Qconst t139)))
                      (Emember true (Ethis (Tptr (Tnamed n41554))) (Field (field_name.Id "__v_") false t2193))) (
                      (Ecast Cl2r (Evar "__n" Tulong)) :: nil))) :: nil)))))))
    (Ddestructor (* std::vector<int>::_ConstructTransaction::~_ConstructTransaction() *) n41556
      (Build_Dtor n41554 CC_C exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember false
                      (Emember true (Ethis (Tptr (Tnamed n41554))) (Field (field_name.Id "__v_") false t2193)) (Field (field_name.Id "__end_") false t1963))
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n41554))) (Field (field_name.Id "__pos_") false t1963))) t1963)) ::
                (Sif None None
                  (Ebinop Bneq
                    (Ecast (Cnoop t21882)
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n41554))) (Field (field_name.Id "__pos_") false t1963))))
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n41554))) (Field (field_name.Id "__new_end_") false (Qconst t21882)))) Tbool)
                  (Sseq (
                      (Sexpr
                        (Emember_call false
                          (inl (n41525, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil))))
                          (Ecast (Cnoop (Tref (Qconst t139)))
                            (Emember true (Ethis (Tptr (Tnamed n41554))) (Field (field_name.Id "__v_") false t2193))) (
                            (Ecast (Cintegral Tulong)
                              (Ebinop Bsub
                                (Ecast Cl2r
                                  (Emember true (Ethis (Tptr (Tnamed n41554))) (Field (field_name.Id "__new_end_") false (Qconst t21882))))
                                (Ecast Cl2r
                                  (Emember false
                                    (Emember true (Ethis (Tptr (Tnamed n41554))) (Field (field_name.Id "__v_") false t2193)) (Field (field_name.Id "__begin_") false t1963))) Tlong)) :: nil))) :: nil)) Sskip) :: nil))))))
    (Dstruct (* std::vector<long long> *) n651
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t1968 false
              (Some
                (Ecast (Cnull2ptr t1968) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t1968 false
              (Some
                (Ecast (Cnull2ptr t1968) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t22069 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n651 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<long long>::size() const *) n41816 false
      (Build_Method Tulong n651 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember true (Ethis t22077) (Field (field_name.Id "__end_") false t1968)))
                        (Ecast Cl2r
                          (Emember true (Ethis t22077) (Field (field_name.Id "__begin_") false t1968))) Tlong)))) :: nil))))))
    (Dmethod (* std::vector<long long>::capacity() const *) n41809 false
      (Build_Method Tulong n651 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis t22077) (Field (Nrecord_by_field "__cap_") false t22069)) (Field (field_name.Id "__cap_") false t1968)))
                        (Ecast Cl2r
                          (Emember true (Ethis t22077) (Field (field_name.Id "__begin_") false t1968))) Tlong)))) :: nil))))))
    (Dmethod (* std::vector<long long>::data() const *) n41829 false
      (Build_Method t22084 n651 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecast (Cnoop t22084)
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n41830 t22086))
                      (
                        (Ecast Cl2r
                          (Emember true (Ethis t22077) (Field (field_name.Id "__begin_") false t1968))) :: nil)))) :: nil))))))
    (Dmethod (* std::vector<long long>::clear() *) n41806 false
      (Build_Method Tvoid n651 QM nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "__old_size" Tulong
                      (Some
                        (Emember_call true
                          (inl (n41816, Direct,
                              (Tfunction type CC_C Ar_Definite Tulong nil)))
                          (Ecast (Cnoop t22077) (Ethis t396)) nil))) :: nil)) ::
                (Sexpr
                  (Emember_call true
                    (inl (n41836, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t1968 :: nil)))) (Ethis t396) (
                      (Ecast Cl2r
                        (Emember true (Ethis t396) (Field (field_name.Id "__begin_") false t1968))) :: nil))) ::
                (Sexpr
                  (Emember_call true
                    (inl (n41837, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil))))
                    (Ecast (Cnoop t22077) (Ethis t396)) (
                      (Ecast Cl2r (Evar "__old_size" Tulong)) :: nil))) :: nil))))))
    (Dstruct (* std::vector<long long>::(anonymous struct) *) n41800
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__cap_") t1968 false
              (Some
                (Ecast (Cnull2ptr t1968) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__padding1_562_") (Tnamed n50338) false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__alloc_") t56 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__padding2_562_") (Tnamed n50344) false None
              (Build_LayoutInfo 0)) :: nil) (nil) (nil) (Nscoped n41800 Ndtor) true None
          Standard 8 8)))
    (Dmethod (* std::vector<long long>::__annotate_contiguous_container(const void *, const void * ) const *) n41856 false
      (Build_Method Tvoid n651 QC (("__old_mid", t2) :: ("__new_mid", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n41857 t21895))
                    (
                      (Ecast (Cbitcast t2)
                        (Emember_call true
                          (inl (n41829, Direct,
                              (Tfunction type CC_C Ar_Definite t22084 nil))) (Ethis t22077) nil)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41829, Direct,
                                (Tfunction type CC_C Ar_Definite t22084 nil))) (Ethis t22077) nil)
                          (Emember_call true
                            (inl (n41809, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t22077) nil) t22084)) ::
                      (Ecast Cl2r (Evar "__old_mid" t2)) ::
                      (Ecast Cl2r (Evar "__new_mid" t2)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<long long>::__annotate_shrink(size_type) const *) n41837 false
      (Build_Method Tvoid n651 QC (("__old_size", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n41856, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2 :: t2 :: nil)))) (Ethis t22077) (
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41829, Direct,
                                (Tfunction type CC_C Ar_Definite t22084 nil))) (Ethis t22077) nil)
                          (Ecast Cl2r (Evar "__old_size" Tulong)) t22084)) ::
                      (Ecast (Cbitcast t2)
                        (Ebinop Badd
                          (Emember_call true
                            (inl (n41829, Direct,
                                (Tfunction type CC_C Ar_Definite t22084 nil))) (Ethis t22077) nil)
                          (Emember_call true
                            (inl (n41816, Direct,
                                (Tfunction type CC_C Ar_Definite Tulong nil))) (Ethis t22077) nil) t22084)) :: nil))) :: nil))))))
    (Dmethod (* std::vector<long long>::__base_destruct_at_end(pointer) *) n41836 false
      (Build_Method Tvoid n651 QM (("__new_last", t1968) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "__soon_to_be_end" t1968
                      (Some
                        (Ecast Cl2r
                          (Emember true (Ethis t396) (Field (field_name.Id "__end_") false t1968))))) :: nil)) ::
                (Swhile None
                  (Ebinop Bneq
                    (Ecast Cl2r (Evar "__new_last" t1968))
                    (Ecast Cl2r (Evar "__soon_to_be_end" t1968)) Tbool)
                  (Sexpr
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n41862 t22114))
                      (
                        (Emember false
                          (Emember true (Ethis t396) (Field (Nrecord_by_field "__cap_") false t22069)) (Field (field_name.Id "__alloc_") false t56)) ::
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n41830 t22086))
                          (
                            (Ecast Cl2r
                              (Epredec (Evar "__soon_to_be_end" t1968) t1968)) :: nil)) :: nil)))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t396) (Field (field_name.Id "__end_") false t1968))
                    (Ecast Cl2r (Evar "__new_last" t1968)) t1968)) :: nil))))))
    (Dstruct (* std::vector<CaDiCaL::Var> *) n7278
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t2010 false
              (Some
                (Ecast (Cnull2ptr t2010) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t2010 false
              (Some
                (Ecast (Cnull2ptr t2010) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t22950 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n7278 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<CaDiCaL::Var>::operator[](size_type) *) n43191 false
      (Build_Method (Tref t407) n7278 QM (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Esubscript
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n7278))) (Field (field_name.Id "__begin_") false t2010)))
                    (Ecast Cl2r (Evar "__n" Tulong)) t407)) :: nil))))))
    (Dstruct (* std::vector<CaDiCaL::Vec<CaDiCaL::Watch>> *) n7576
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__begin_") t2014 false
              (Some
                (Ecast (Cnull2ptr t2014) Enull))
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__end_") t2014 false
              (Some
                (Ecast (Cnull2ptr t2014) Enull))
              (Build_LayoutInfo 64)) ::
            (mkMember (Nrecord_by_field "__cap_") t23050 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n7576 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* std::vector<CaDiCaL::Vec<CaDiCaL::Watch>>::empty() const *) n43360 false
      (Build_Method Tbool n7576 QC nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Beq
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Qconst (Tnamed n7576)))) (Field (field_name.Id "__begin_") false t2014)))
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Qconst (Tnamed n7576)))) (Field (field_name.Id "__end_") false t2014))) Tbool)) :: nil))))))
    (Dmethod (* std::vector<CaDiCaL::Vec<CaDiCaL::Watch>>::operator[](size_type) *) n43362 false
      (Build_Method (Tref t435) n7576 QM (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Esubscript
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n7576))) (Field (field_name.Id "__begin_") false t2014)))
                    (Ecast Cl2r (Evar "__n" Tulong)) t435)) :: nil))))))
    (Dfunction (* std::__to_address<int>(int * ) *) n41518
      (Build_Func t21864
        (("__p", t21864) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sdecl (nil)) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "__p" t21864))) :: nil))))))
    (Dfunction (* std::__to_address<long long>(long long * ) *) n41830
      (Build_Func t22085
        (("__p", t22085) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sdecl (nil)) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "__p" t22085))) :: nil))))))
    (Dfunction (* std::min<unsigned long, std::__less<void, void>>(const unsigned long &, const unsigned long &, std::__less<void, void>) *) n47017
      (Build_Func t25552
        (("__a", t25552) :: ("__b", t25552) :: ("__comp", t19677) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Eif
                    (Eoperator_member_call OOCall n37722 Direct
                      (Tfunction type CC_C Ar_Definite Tbool (t19670 :: t19671 :: nil)) (
                        (Ecast (Cnoop (Tref (Qconst t19677))) (Evar "__comp" t19677)) :: (Evar "__b" t25552) :: (Evar "__a" t25552) :: nil)) (Evar "__b" t25552) (Evar "__a" t25552)(Tref (Qconst Tulong)))) :: nil))))))
    (Dfunction (* std::min<unsigned long>(const unsigned long &, const unsigned long &) *) n47019
      (Build_Func t25554
        (("__a", t25554) :: ("__b", t25554) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n47017 t25555))
                    ((Evar "__a" t25554) :: (Evar "__b" t25554) ::
                      (Econstructor n37724 nil t19677) :: nil))) :: nil))))))
    (Dmethod (* std::allocator_traits<std::allocator<int>>::deallocate(allocator_type &, pointer, size_type) *) n41488 true
      (Build_Method Tvoid n49348 QM (("__a", t21846) :: ("__p", t1963) :: ("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call false
                    (inl (n36182, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t1963 :: Tulong :: nil)))) (Evar "__a" t21846) (
                      (Ecast Cl2r (Evar "__p" t1963)) ::
                      (Ecast Cl2r (Evar "__n" Tulong)) :: nil))) :: nil))))))
    (Dmethod (* std::allocator_traits<std::allocator<int>>::construct<int, const int &, 0>(allocator_type &, int *, const int &) *) n41523 true
      (Build_Method Tvoid n49348 QM (("__a", t21846) :: ("__p", t21869) :: ("__args", t21870) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call false
                    (inl (n36207, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t18461 :: t18465 :: nil)))) (Evar "__a" t21846) (
                      (Ecast Cl2r (Evar "__p" t21869)) ::
                      (Ecall (Ebuiltin n1391 t14954)
                        ((Evar "__args" t21870) :: nil)) :: nil))) :: nil))))))
    (Dmethod (* std::allocator_traits<std::allocator<int>>::max_size<std::allocator<int>, 0>(const allocator_type &) *) n36181 true
      (Build_Method Tulong n49348 QM (("__a", t18441) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Emember_call false
                    (inl (n36204, Direct,
                        (Tfunction type CC_C Ar_Definite Tulong nil))) (Evar "__a" t18441) nil)) :: nil))))))
    (Dmethod (* std::allocator_traits<std::allocator<long long>>::destroy<long long, 0>(allocator_type &, long long * ) *) n41862 true
      (Build_Method Tvoid n49489 QM (("__a", t2794) :: ("__p", t22113) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call false
                    (inl (n36346, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t1968 :: nil)))) (Evar "__a" t2794) (
                      (Ecast Cl2r (Evar "__p" t22113)) :: nil))) :: nil))))))
    (Dstruct (* std::__compressed_pair_padding<int *> *) n50150
      (Some
        (Build_Struct nil
          nil (nil) (nil) (Nscoped n50150 Ndtor) true None
          POD 1 1)))
    (Dconstructor (* std::__compressed_pair_padding<int *>::__compressed_pair_padding() *) n41481
      (Build_Ctor n50150 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Ddestructor (* std::__compressed_pair_padding<int *>::~__compressed_pair_padding() *) n50155
      (Build_Dtor n50150 CC_C exception_spec.NoThrow (Some Defaulted)))
    (Dstruct (* std::__compressed_pair_padding<std::allocator<int> &> *) n50757
      (Some
        (Build_Struct nil
          nil (nil) (nil) (Nscoped n50757 Ndtor) true None
          POD 1 1)))
    (Dconstructor (* std::__compressed_pair_padding<std::allocator<int> &>::__compressed_pair_padding() *) n50758
      (Build_Ctor n50757 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Ddestructor (* std::__compressed_pair_padding<std::allocator<int> &>::~__compressed_pair_padding() *) n50763
      (Build_Dtor n50757 CC_C exception_spec.NoThrow (Some Defaulted)))
    (Dstruct (* std::__allocation_result<int *> *) n51132
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "ptr") t9 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "count") Tulong false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n51132 Ndtor) true None
          POD 16 8)))
    (Ddestructor (* std::__allocation_result<int *>::~__allocation_result() *) n51138
      (Build_Dtor n51132 CC_C exception_spec.NoThrow (Some Defaulted)))
    (Dfunction (* std::__allocate_at_least<std::allocator<int>>(std::allocator<int> &, size_t) *) n51416
      (Build_Func (Tnamed n51132)
        (("__alloc", t28471) :: ("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Einitlist (
                      (Emember_call false
                        (inl (n36180, Direct,
                            (Tfunction type CC_C Ar_Definite t1963 (Tulong :: nil)))) (Evar "__alloc" t28471) (
                          (Ecast Cl2r (Evar "__n" Tulong)) :: nil)) ::
                      (Ecast Cl2r (Evar "__n" Tulong)) :: nil) None (Tnamed n51132))) :: nil))))))
    (Dfunction (* std::max<unsigned long, std::__less<void, void>>(const unsigned long &, const unsigned long &, std::__less<void, void>) *) n51745
      (Build_Func t28786
        (("__a", t28786) :: ("__b", t28786) :: ("__comp", t19677) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Eif
                    (Eoperator_member_call OOCall n37722 Direct
                      (Tfunction type CC_C Ar_Definite Tbool (t19670 :: t19671 :: nil)) (
                        (Ecast (Cnoop (Tref (Qconst t19677))) (Evar "__comp" t19677)) :: (Evar "__a" t28786) :: (Evar "__b" t28786) :: nil)) (Evar "__b" t28786) (Evar "__a" t28786)(Tref (Qconst Tulong)))) :: nil))))))
    (Dfunction (* std::max<unsigned long>(const unsigned long &, const unsigned long &) *) n51747
      (Build_Func t28790
        (("__a", t28790) :: ("__b", t28790) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecall
                    (Ecast Cfun2ptr (Eglobal n51745 t28791))
                    ((Evar "__a" t28790) :: (Evar "__b" t28790) ::
                      (Econstructor n37724 nil t19677) :: nil))) :: nil))))))
    (Dvariable (* std::__allocator_has_trivial_move_construct_v<std::allocator<int>, int> *) n52758 (Qconst Tbool)
      (global_init.Init (Ebool true)))
    (Dvariable (* std::__allocator_has_trivial_destroy_v<std::allocator<int>, int> *) n52759 (Qconst Tbool)
      (global_init.Init (Ebool true)))
    (Dfunction (* std::__uninitialized_allocator_relocate<std::allocator<int>, int *>(std::allocator<int> &, int *, int *, int * ) *) n41549
      (Build_Func Tvoid
        (("__alloc", t21891) :: ("__first", t9) :: ("__last", t9) :: ("__result", t9) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sdecl (nil)) ::
                (Sdecl (nil)) ::
                (Sdecl (nil)) ::
                (Sif None None
                  (Eseqor
                    (Eseqor
                      (Eseqor
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n30301 t14194))
                          nil)
                        (Eunop Unot
                          (Ecast Cl2r (Eglobal n34058 (Qconst Tbool))) Tbool))
                      (Eunop Unot
                        (Ecast Cl2r (Eglobal n52758 (Qconst Tbool))) Tbool))
                    (Eunop Unot
                      (Ecast Cl2r (Eglobal n52759 (Qconst Tbool))) Tbool))
                  (Sseq (
                      (Sdecl (
                          (Dvar "__destruct_first" t9
                            (Some
                              (Ecast Cl2r (Evar "__result" t9)))) :: nil)) ::
                      (Sdecl (
                          (Dvar "__guard" (Tnamed n8927)
                            (Some
                              (Eandclean
                                (Ecall
                                  (Ecast Cfun2ptr (Eglobal n52573
                                      (Tfunction type CC_C Ar_Definite (Tnamed n8927) (t1563 :: nil))))
                                  (
                                    (Econstructor n52639 ((Evar "__alloc" t21891) :: (Evar "__destruct_first" t9) :: (Evar "__result" t9) :: nil) t1563) :: nil))))) :: nil)) ::
                      (Sdecl (
                          (Dvar "__iter" t9
                            (Some
                              (Ecast Cl2r (Evar "__first" t9)))) :: nil)) ::
                      (Swhile None
                        (Ebinop Bneq
                          (Ecast Cl2r (Evar "__iter" t9))
                          (Ecast Cl2r (Evar "__last" t9)) Tbool)
                        (Sseq (
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n49350 t29651))
                                ((Evar "__alloc" t21891) ::
                                  (Ecall
                                    (Ecast Cfun2ptr (Eglobal n41518 t21865))
                                    (
                                      (Ecast Cl2r (Evar "__result" t9)) :: nil)) ::
                                  (Ecall (Ebuiltin n2913 t14138)
                                    (
                                      (Ederef
                                        (Ecast Cl2r (Evar "__iter" t9)) Tint) :: nil)) :: nil))) ::
                            (Sexpr
                              (Epreinc (Evar "__iter" t9) t9)) ::
                            (Sexpr
                              (Epreinc (Evar "__result" t9) t9)) :: nil))) ::
                      (Sexpr
                        (Emember_call false
                          (inl (n52436, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid nil))) (Evar "__guard" (Tnamed n8927)) nil)) ::
                      (Sexpr
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n52416 t29653))
                          ((Evar "__alloc" t21891) ::
                            (Ecast Cl2r (Evar "__first" t9)) ::
                            (Ecast Cl2r (Evar "__last" t9)) :: nil))) :: nil))
                  (Sseq (
                      (Sexpr
                        (Ecall (Ebuiltin n1 t4107)
                          (
                            (Estatic_cast (Cnoop t1) t1
                              (Ecast (Cbitcast t1)
                                (Ecall
                                  (Ecast Cfun2ptr (Eglobal n41518 t21865))
                                  (
                                    (Ecast Cl2r (Evar "__result" t9)) :: nil)))) ::
                            (Ecast (Cbitcast t2)
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n41518 t21865))
                                (
                                  (Ecast Cl2r (Evar "__first" t9)) :: nil))) ::
                            (Ebinop Bmul (Esizeof (inl (@Tunary_xform "remove_cv"%bs Tint Tint)) Tulong)
                              (Ecast (Cintegral Tulong)
                                (Ebinop Bsub
                                  (Ecast Cl2r (Evar "__last" t9))
                                  (Ecast Cl2r (Evar "__first" t9)) Tlong)) Tulong) :: nil))) :: nil))) :: nil))))))
    (Dfunction (* std::__annotate_contiguous_container<std::allocator<int>>(const void *, const void *, const void *, const void * ) *) n41552
      (Build_Func Tvoid
        (("__first_storage", t2) :: ("__last_storage", t2) :: ("__old_last_contained", t2) :: ("__new_last_contained", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__first_storage" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__last_storage" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__old_last_contained" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__new_last_contained" t2))) :: nil))))))
    (Dfunction (* std::__annotate_contiguous_container<std::allocator<long long>>(const void *, const void *, const void *, const void * ) *) n41857
      (Build_Func Tvoid
        (("__first_storage", t2) :: ("__last_storage", t2) :: ("__old_last_contained", t2) :: ("__new_last_contained", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__first_storage" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__last_storage" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__old_last_contained" t2))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Evar "__new_last_contained" t2))) :: nil))))))
    (Dstruct (* std::__split_buffer<int, std::allocator<int> &> *) n9407
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__first_") t1963 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__begin_") t1963 false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "__end_") t1963 false None
              (Build_LayoutInfo 128)) ::
            (mkMember (Nrecord_by_field "__cap_") t29967 false None
              (Build_LayoutInfo 192)) :: nil) (nil) (nil) (Nscoped n9407 Ndtor) false None
          Unspecified 40 8)))
    (Dstruct (* std::__split_buffer<int, std::allocator<int> &>::(anonymous struct) *) n53192
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__cap_") t1963 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__padding1_84_") (Tnamed n50150) false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__alloc_") t487 false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "__padding2_84_") (Tnamed n50757) false None
              (Build_LayoutInfo 0)) :: nil) (nil) (nil) (Nscoped n53192 Ndtor) true None
          Unspecified 16 8)))
    (Ddestructor (* std::__split_buffer<int, std::allocator<int> &>::(anonymous struct)::~(anonymous struct)() *) n53195
      (Build_Dtor n53192 CC_C exception_spec.NoThrow (Some Defaulted)))
    (Dconstructor (* std::__split_buffer<int, std::allocator<int> &>::__split_buffer(size_type, size_type, __alloc_rr &) *) n53196
      (Build_Ctor n9407 (("__cap", Tulong) :: ("__start", Tulong) :: ("__a", t3227) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined ((
              (Build_Initializer (@InitIndirect (((Nrecord_by_field "__cap_"), n53192) :: nil) (field_name.Id "__cap_"))
                (Ecast (Cnull2ptr t1963) Enull)) ::
              (Build_Initializer (@InitIndirect (((Nrecord_by_field "__cap_"), n53192) :: nil) (field_name.Id "__padding1_84_"))
                (Econstructor n41481 nil (Tnamed n50150))) ::
              (Build_Initializer (@InitIndirect (((Nrecord_by_field "__cap_"), n53192) :: nil) (field_name.Id "__alloc_")) (Evar "__a" t3227)) ::
              (Build_Initializer (@InitIndirect (((Nrecord_by_field "__cap_"), n53192) :: nil) (field_name.Id "__padding2_84_"))
                (Econstructor n50758 nil (Tnamed n50757))) :: nil),
            (Sseq (
                (Sif None None
                  (Ebinop Beq
                    (Ecast Cl2r (Evar "__cap" Tulong))
                    (Ecast (Cintegral Tulong) (Eint 0%Z Tint)) Tbool)
                  (Sseq (
                      (Sexpr
                        (Eassign
                          (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__first_") false t1963))
                          (Ecast (Cnull2ptr t1963) Enull) t1963)) :: nil))
                  (Sseq (
                      (Sdecl (
                          (Dvar "__allocation" (Tnamed n51132)
                            (Some
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n51416
                                    (Tfunction type CC_C Ar_Definite (Tnamed n51132) (t28471 :: Tulong :: nil))))
                                (
                                  (Emember false
                                    (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (Nrecord_by_field "__cap_") false t29967)) (Field (field_name.Id "__alloc_") false t487)) ::
                                  (Ecast Cl2r (Evar "__cap" Tulong)) :: nil)))) :: nil)) ::
                      (Sexpr
                        (Eassign
                          (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__first_") false t1963))
                          (Ecast Cl2r
                            (Emember false (Evar "__allocation" (Tnamed n51132)) (Field (field_name.Id "ptr") false t9))) t1963)) ::
                      (Sexpr
                        (Eassign (Evar "__cap" Tulong)
                          (Ecast Cl2r
                            (Emember false (Evar "__allocation" (Tnamed n51132)) (Field (field_name.Id "count") false Tulong))) Tulong)) :: nil))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__begin_") false t1963))
                    (Ecast Cl2r
                      (Eassign
                        (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__end_") false t1963))
                        (Ebinop Badd
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__first_") false t1963)))
                          (Ecast Cl2r (Evar "__start" Tulong)) t1963) t1963)) t1963)) ::
                (Sexpr
                  (Eassign
                    (Emember false
                      (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (Nrecord_by_field "__cap_") false t29967)) (Field (field_name.Id "__cap_") false t1963))
                    (Ebinop Badd
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__first_") false t1963)))
                      (Ecast Cl2r (Evar "__cap" Tulong)) t1963) t1963)) :: nil)))))))
    (Ddestructor (* std::__split_buffer<int, std::allocator<int> &>::~__split_buffer() *) n53197
      (Build_Dtor n9407 CC_C exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n53198, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid nil))) (Ethis (Tptr (Tnamed n9407))) nil)) ::
                (Sif None None
                  (Ecast Cptr2bool
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__first_") false t1963))))
                  (Sexpr
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n41488 t21847))
                      (
                        (Emember false
                          (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (Nrecord_by_field "__cap_") false t29967)) (Field (field_name.Id "__alloc_") false t487)) ::
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__first_") false t1963))) ::
                        (Emember_call true
                          (inl (n53199, Direct,
                              (Tfunction type CC_C Ar_Definite Tulong nil)))
                          (Ecast (Cnoop (Tptr (Qconst (Tnamed n9407)))) (Ethis (Tptr (Tnamed n9407)))) nil) :: nil))) Sskip) :: nil))))))
    (Dmethod (* std::__split_buffer<int, std::allocator<int> &>::clear() *) n53198 false
      (Build_Method Tvoid n9407 QM nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n53200, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t1963 :: nil)))) (Ethis (Tptr (Tnamed n9407))) (
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__begin_") false t1963))) :: nil))) :: nil))))))
    (Dmethod (* std::__split_buffer<int, std::allocator<int> &>::capacity() const *) n53199 false
      (Build_Method Tulong n9407 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cnoop Tulong) Tulong
                    (Ecast (Cintegral Tulong)
                      (Ebinop Bsub
                        (Ecast Cl2r
                          (Emember false
                            (Emember true (Ethis (Tptr (Qconst (Tnamed n9407)))) (Field (Nrecord_by_field "__cap_") false t29967)) (Field (field_name.Id "__cap_") false t1963)))
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Qconst (Tnamed n9407)))) (Field (field_name.Id "__first_") false t1963))) Tlong)))) :: nil))))))
    (Dmethod (* std::__split_buffer<int, std::allocator<int> &>::__destruct_at_end(pointer) *) n53200 false
      (Build_Method Tvoid n9407 QM (("__new_last", t1963) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n53201, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t1963 :: t4252 :: nil)))) (Ethis (Tptr (Tnamed n9407))) (
                      (Ecast Cl2r (Evar "__new_last" t1963)) ::
                      (Econstructor n13070 nil t4252) :: nil))) :: nil))))))
    (Dmethod (* std::__split_buffer<int, std::allocator<int> &>::__destruct_at_end(pointer, false_type) *) n53201 false
      (Build_Method Tvoid n9407 QM (("__new_last", t1963) :: ((localname.anon 1), t4252) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Swhile None
                  (Ebinop Bneq
                    (Ecast Cl2r (Evar "__new_last" t1963))
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__end_") false t1963))) Tbool)
                  (Sexpr
                    (Ecall
                      (Ecast Cfun2ptr (Eglobal n41557 t21898))
                      (
                        (Emember false
                          (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (Nrecord_by_field "__cap_") false t29967)) (Field (field_name.Id "__alloc_") false t487)) ::
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n41518 t21865))
                          (
                            (Ecast Cl2r
                              (Epredec
                                (Emember true (Ethis (Tptr (Tnamed n9407))) (Field (field_name.Id "__end_") false t1963)) t1963)) :: nil)) :: nil)))) :: nil))))))
    (Dfunction (* CaDiCaL::sign(int) *) n55371
      (Build_Func Tschar
        (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Ecast (Cintegral Tschar)
                    (Ebinop Bsub
                      (Ecast (Cintegral Tint)
                        (Ebinop Bgt
                          (Ecast Cl2r (Evar "lit" Tint)) (Eint 0%Z Tint) Tbool))
                      (Ecast (Cintegral Tint)
                        (Ebinop Blt
                          (Ecast Cl2r (Evar "lit" Tint)) (Eint 0%Z Tint) Tbool)) Tint))) :: nil))))))
    (Dstruct (* CaDiCaL::Vec<CaDiCaL::Watch> *) n685
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "buf") t3678 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "len") Tulong false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "cap") Tulong false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n685 Ndtor) false None
          Standard 24 8)))
    (Dmethod (* CaDiCaL::Vec<CaDiCaL::Watch>::empty() const *) n55564 false
      (Build_Method Tbool n685 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Beq
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Qconst t435))) (Field (field_name.Id "len") false Tulong)))
                    (Ecast (Cintegral Tulong) (Eint 0%Z Tint)) Tbool)) :: nil))))))
    (Dmethod (* CaDiCaL::Vec<CaDiCaL::Watch>::operator[](size_t) const *) n55565 false
      (Build_Method t3673 n685 QC (("i", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast (Cnoop (Tref (Qconst t3672)))
                    (Esubscript
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Qconst t435))) (Field (field_name.Id "buf") false t3678)))
                      (Ecast Cl2r (Evar "i" Tulong)) t3672))) :: nil))))))
    (Dstruct (* CaDiCaL::Var *) n661
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "level") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "trail") Tint false None
              (Build_LayoutInfo 32)) ::
            (mkMember (field_name.Id "reason") t32303 false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n661 Ndtor) true None
          POD 16 8)))
    (Dstruct (* CaDiCaL::Watch *) n11278
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "clause") t4006 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "blit") Tint false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "size") Tint false None
              (Build_LayoutInfo 96)) :: nil) (nil) (nil) (Nscoped n11278 Ndtor) true None
          Standard 16 8)))
    (Dstruct (* CaDiCaL::Internal *) n56663
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "mode") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "tier1") t2102 false
              (Some
                (Einitlist ((Eint 2%Z Tint) :: (Eint 2%Z Tint) :: nil) None t2102))
              (Build_LayoutInfo 32)) ::
            (mkMember (field_name.Id "tier2") t2102 false
              (Some
                (Einitlist ((Eint 6%Z Tint) :: (Eint 6%Z Tint) :: nil) None t2102))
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
            (mkMember (field_name.Id "reluctant") t32231 false None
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
            (mkMember (field_name.Id "probehbr_chains") (Tnamed n7127) false None
              (Build_LayoutInfo 4032)) ::
            (mkMember (field_name.Id "lrat") Tbool false None
              (Build_LayoutInfo 4224)) ::
            (mkMember (field_name.Id "frat") Tbool false None
              (Build_LayoutInfo 4232)) ::
            (mkMember (field_name.Id "new_binary_since_dedup") Tbool false None
              (Build_LayoutInfo 4240)) ::
            (mkMember (field_name.Id "level") Tint false None
              (Build_LayoutInfo 4256)) ::
            (mkMember (field_name.Id "phases") t32179 false None
              (Build_LayoutInfo 4288)) ::
            (mkMember (field_name.Id "vals") t161 false None
              (Build_LayoutInfo 5248)) ::
            (mkMember (field_name.Id "marks") t1049 false None
              (Build_LayoutInfo 5312)) ::
            (mkMember (field_name.Id "frozentab") t1038 false None
              (Build_LayoutInfo 5504)) ::
            (mkMember (field_name.Id "i2e") t139 false None
              (Build_LayoutInfo 5696)) ::
            (mkMember (field_name.Id "relevanttab") t1038 false None
              (Build_LayoutInfo 5888)) ::
            (mkMember (field_name.Id "queue") t32203 false None
              (Build_LayoutInfo 6080)) ::
            (mkMember (field_name.Id "links") (Tnamed n11248) false None
              (Build_LayoutInfo 6272)) ::
            (mkMember (field_name.Id "score_inc") Tdouble false None
              (Build_LayoutInfo 6464)) ::
            (mkMember (field_name.Id "scores") (Tnamed n55618) false None
              (Build_LayoutInfo 6528)) ::
            (mkMember (field_name.Id "stab") (Tnamed n7203) false None
              (Build_LayoutInfo 6976)) ::
            (mkMember (field_name.Id "vtab") (Tnamed n7278) false None
              (Build_LayoutInfo 7168)) ::
            (mkMember (field_name.Id "parents") t139 false None
              (Build_LayoutInfo 7360)) ::
            (mkMember (field_name.Id "ftab") (Tnamed n7353) false None
              (Build_LayoutInfo 7552)) ::
            (mkMember (field_name.Id "btab") t395 false None
              (Build_LayoutInfo 7744)) ::
            (mkMember (field_name.Id "gtab") t395 false None
              (Build_LayoutInfo 7936)) ::
            (mkMember (field_name.Id "otab") (Tnamed n7427) false None
              (Build_LayoutInfo 8128)) ::
            (mkMember (field_name.Id "ptab") t139 false None
              (Build_LayoutInfo 8320)) ::
            (mkMember (field_name.Id "ntab") t1104 false None
              (Build_LayoutInfo 8512)) ::
            (mkMember (field_name.Id "big") (Tnamed n7501) false None
              (Build_LayoutInfo 8704)) ::
            (mkMember (field_name.Id "wtab") (Tnamed n7576) false None
              (Build_LayoutInfo 8896)) ::
            (mkMember (field_name.Id "conflict") t4006 false None
              (Build_LayoutInfo 9088)) ::
            (mkMember (field_name.Id "ignore") t4006 false None
              (Build_LayoutInfo 9152)) ::
            (mkMember (field_name.Id "dummy_binary") t4006 false None
              (Build_LayoutInfo 9216)) ::
            (mkMember (field_name.Id "external_reason") t4006 false None
              (Build_LayoutInfo 9280)) ::
            (mkMember (field_name.Id "newest_clause") t4006 false None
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
            (mkMember (field_name.Id "probe_reason") t4006 false None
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
            (mkMember (field_name.Id "reap") t32225 false None
              (Build_LayoutInfo 12224)) ::
            (mkMember (field_name.Id "sweep_schedule") t139 false None
              (Build_LayoutInfo 18752)) ::
            (mkMember (field_name.Id "randomized_deciding") Tulonglong false None
              (Build_LayoutInfo 18944)) ::
            (mkMember (field_name.Id "imports") t139 false None
              (Build_LayoutInfo 19008)) ::
            (mkMember (field_name.Id "citten") t32378 false None
              (Build_LayoutInfo 19200)) ::
            (mkMember (field_name.Id "verified_inc") t32380 false None
              (Build_LayoutInfo 19264)) ::
            (mkMember (field_name.Id "verified_inc_active") Tbool false None
              (Build_LayoutInfo 19328)) ::
            (mkMember (field_name.Id "verified_inc_cached_sat") Tbool false
              (Some (Ebool false))
              (Build_LayoutInfo 19336)) ::
            (mkMember (field_name.Id "verified_inc_add_signs") t1049 false None
              (Build_LayoutInfo 19392)) ::
            (mkMember (field_name.Id "num_assigned") Tulong false None
              (Build_LayoutInfo 19584)) ::
            (mkMember (field_name.Id "probes") t139 false None
              (Build_LayoutInfo 19648)) ::
            (mkMember (field_name.Id "control") (Tnamed n7650) false None
              (Build_LayoutInfo 19840)) ::
            (mkMember (field_name.Id "clauses") t419 false None
              (Build_LayoutInfo 20032)) ::
            (mkMember (field_name.Id "averages") t31495 false None
              (Build_LayoutInfo 20224)) ::
            (mkMember (field_name.Id "delay") t32381 false None
              (Build_LayoutInfo 25408)) ::
            (mkMember (field_name.Id "congruence_delay") t32027 false None
              (Build_LayoutInfo 25792)) ::
            (mkMember (field_name.Id "lim") t32012 false None
              (Build_LayoutInfo 25984)) ::
            (mkMember (field_name.Id "last") t32103 false None
              (Build_LayoutInfo 27584)) ::
            (mkMember (field_name.Id "inc") t32109 false None
              (Build_LayoutInfo 28928)) ::
            (mkMember (field_name.Id "delaying_vivify_irredundant") t32027 false None
              (Build_LayoutInfo 29376)) ::
            (mkMember (field_name.Id "delaying_sweep") t32027 false None
              (Build_LayoutInfo 29568)) ::
            (mkMember (field_name.Id "proof") t32382 false None
              (Build_LayoutInfo 29760)) ::
            (mkMember (field_name.Id "tracers") t1098 false None
              (Build_LayoutInfo 29824)) ::
            (mkMember (field_name.Id "file_tracers") t1101 false None
              (Build_LayoutInfo 30016)) ::
            (mkMember (field_name.Id "stat_tracers") (Tnamed n7725) false None
              (Build_LayoutInfo 30208)) ::
            (mkMember (field_name.Id "opts") t32157 false None
              (Build_LayoutInfo 30400)) ::
            (mkMember (field_name.Id "stats") t32275 false None
              (Build_LayoutInfo 39680)) ::
            (mkMember (field_name.Id "arena") t31463 false None
              (Build_LayoutInfo 66752)) ::
            (mkMember (field_name.Id "gc_moved") (Tnamed n9897) false None
              (Build_LayoutInfo 67584)) ::
            (mkMember (field_name.Id "error_message") t31940 false None
              (Build_LayoutInfo 67904)) ::
            (mkMember (field_name.Id "prefix") t2959 false None
              (Build_LayoutInfo 68096)) ::
            (mkMember (field_name.Id "internal") t32384 false None
              (Build_LayoutInfo 68288)) ::
            (mkMember (field_name.Id "external") t32386 false None
              (Build_LayoutInfo 68352)) ::
            (mkMember (field_name.Id "termination_forced") (Qvolatile Tbool) false None
              (Build_LayoutInfo 68416)) ::
            (mkMember (field_name.Id "vars") (Qconst t31872) false None
              (Build_LayoutInfo 68480)) ::
            (mkMember (field_name.Id "lits") (Qconst t31883) false None
              (Build_LayoutInfo 68544)) :: nil) (nil) (nil) (Nscoped n56663 Ndtor) false None
          Unspecified 8576 8)))
    (Denum (* CaDiCaL::Internal::Mode *) n56665 Tuint ("BLOCK" :: "CONDITION" :: "CONGRUENCE" :: "COVER" :: "DECOMP" :: "DEDUP" :: "ELIM" :: "FACTOR" :: "LUCKY" :: "PROBE" :: "SEARCH" :: "SIMPLIFY" :: "SUBSUME" :: "SWEEP" :: "TERNARY" :: "TRANSRED" :: "VIVIFY" :: "WALK" :: "BACKBONE" :: nil))
    (Denum_constant (* CaDiCaL::Internal::SEARCH *) n56753 n56665 Tuint (inr 1024%Z)
      (Some
        (Ecast (Cintegral Tuint)
          (Ebinop Bshl (Eint 1%Z Tint) (Eint 10%Z Tint) Tint))))
    (Dmethod (* CaDiCaL::Internal::require_mode(Mode) const *) n56669 false
      (Build_Method Tvoid n56663 QC (("m", t32387) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecomma
                    (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))
                    (Ecstyle_cast C2void Tvoid (Evar "m" t32387)))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::vidx(int) const *) n56675 false
      (Build_Method Tint n56663 QC (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "idx" Tint
                      (Some
                        (Eif
                          (Ebinop Blt
                            (Ecast Cl2r (Evar "lit" Tint)) (Eint 0%Z Tint) Tbool)
                          (Eunop Uminus
                            (Ecast Cl2r (Evar "lit" Tint)) Tint)
                          (Ecast Cl2r (Evar "lit" Tint))Tint))) :: nil)) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "idx" Tint))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::vlit(int) const *) n56676 false
      (Build_Method Tuint n56663 QC (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Badd
                    (Ecast (Cintegral Tuint)
                      (Ebinop Blt
                        (Ecast Cl2r (Evar "lit" Tint)) (Eint 0%Z Tint) Tbool))
                    (Ebinop Bmul (Eint 2%Z Tuint)
                      (Ecstyle_cast (Cnoop Tuint) Tuint
                        (Ecast (Cintegral Tuint)
                          (Emember_call true
                            (inl (n56675, Direct,
                                (Tfunction type CC_C Ar_Definite Tint (Tint :: nil)))) (Ethis (Tptr (Qconst (Tnamed n11232)))) (
                              (Ecast Cl2r (Evar "lit" Tint)) :: nil)))) Tuint) Tuint)) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::var(int) *) n56682 false
      (Build_Method t32306 n56663 QM (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Eoperator_member_call OOSubscript n43191 Direct t32390 (
                      (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "vtab") false (Tnamed n7278))) ::
                      (Ecast (Cintegral Tulong)
                        (Emember_call true
                          (inl (n56675, Direct,
                              (Tfunction type CC_C Ar_Definite Tint (Tint :: nil))))
                          (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) (
                            (Ecast Cl2r (Evar "lit" Tint)) :: nil))) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::watching() const *) n56690 false
      (Build_Method Tbool n56663 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Eunop Unot
                    (Emember_call false
                      (inl (n43360, Direct,
                          (Tfunction type CC_C Ar_Definite Tbool nil)))
                      (Emember true (Ethis (Tptr (Qconst (Tnamed n11232)))) (Field (field_name.Id "wtab") false (Tnamed n7576))) nil) Tbool)) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::get_trail_size() const *) n56691 false
      (Build_Method Tint n56663 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Estatic_cast (Cnoop Tint) Tint
                    (Ecast (Cintegral Tint)
                      (Emember_call false
                        (inl (n41495, Direct,
                            (Tfunction type CC_C Ar_Definite Tulong nil)))
                        (Emember true (Ethis (Tptr (Qconst (Tnamed n11232)))) (Field (field_name.Id "trail") false t139)) nil)))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::watches(int) *) n56695 false
      (Build_Method t4023 n56663 QM (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Eoperator_member_call OOSubscript n43362 Direct t32406 (
                      (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "wtab") false (Tnamed n7576))) ::
                      (Ecast (Cintegral Tulong)
                        (Emember_call true
                          (inl (n56676, Direct,
                              (Tfunction type CC_C Ar_Definite Tuint (Tint :: nil))))
                          (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) (
                            (Ecast Cl2r (Evar "lit" Tint)) :: nil))) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::set_val(int, signed char) *) n56737 false
      (Build_Method Tvoid n56663 QM (("lit", Tint) :: ("val", Tschar) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Eassign
                    (Esubscript
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "vals") false t161)))
                      (Ecast Cl2r (Evar "lit" Tint)) Tschar)
                    (Ecast Cl2r (Evar "val" Tschar)) Tschar)) ::
                (Sexpr
                  (Eassign
                    (Esubscript
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "vals") false t161)))
                      (Eunop Uminus
                        (Ecast Cl2r (Evar "lit" Tint)) Tint) Tschar)
                    (Ecast (Cintegral Tschar)
                      (Eunop Uminus
                        (Ecast (Cintegral Tint)
                          (Ecast Cl2r (Evar "val" Tschar))) Tint)) Tschar)) :: nil))))))
    (Dvariable (* CaDiCaL::Internal::decision_reason *) n56754 t4006
      (global_init.Init
        (Eaddrof (Eglobal (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "decision_reason_clause")) t4005))))
    (Dmethod (* CaDiCaL::Internal::search_assign(int, Clause * ) *) n56752 false
      (Build_Method Tvoid n56663 QM (("lit", Tint) :: ("reason", t4006) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "level") false Tint))))
                  (Sexpr
                    (Emember_call true
                      (inl (n56669, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (t32387 :: nil))))
                      (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232))))
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "internal") false t32384)))) ((Eenum_const n56665 "SEARCH") :: nil))) Sskip) :: Sskip ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "idx" (Qconst Tint)
                      (Some
                        (Emember_call true
                          (inl (n56675, Direct,
                              (Tfunction type CC_C Ar_Definite Tint (Tint :: nil))))
                          (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) (
                            (Ecast Cl2r (Evar "lit" Tint)) :: nil)))) :: nil)) ::
                (Sdecl (
                    (Dvar "from_external" (Qconst Tbool)
                      (Some
                        (Ebinop Beq
                          (Ecast Cl2r (Evar "reason" t4006))
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "external_reason") false t4006))) Tbool))) :: nil)) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "v" t32306
                      (Some
                        (Emember_call true
                          (inl (n56682, Direct,
                              (Tfunction type CC_C Ar_Definite t32306 (Tint :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                            (Ecast Cl2r (Evar "idx" (Qconst Tint))) :: nil)))) :: nil)) ::
                (Sdecl (
                    (Dvar "lit_level" Tint None) :: nil)) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cptr2bool
                      (Ecast Cl2r (Evar "reason" t4006))) Tbool)
                  (Sexpr
                    (Eassign (Evar "lit_level" Tint) (Eint 0%Z Tint) Tint))
                  (Sif None None
                    (Ebinop Beq
                      (Ecast Cl2r (Evar "reason" t4006))
                      (Ecast Cl2r (Eglobal n56754 t4006)) Tbool)
                    (Sexpr
                      (Ecomma
                        (Eassign (Evar "lit_level" Tint)
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "level") false Tint))) Tint)
                        (Eassign (Evar "reason" t4006)
                          (Ecast (Cnull2ptr t4006) (Eint 0%Z Tint)) t4006)))
                    (Sexpr
                      (Eassign (Evar "lit_level" Tint)
                        (Emember_call true
                          (inl (n56749, Direct,
                              (Tfunction type CC_C Ar_Definite Tint (Tint :: t4006 :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                            (Ecast Cl2r (Evar "lit" Tint)) ::
                            (Ecast Cl2r (Evar "reason" t4006)) :: nil)) Tint)))) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r (Evar "lit_level" Tint))) Tbool)
                  (Sexpr
                    (Eassign (Evar "reason" t4006)
                      (Ecast (Cnull2ptr t4006) (Eint 0%Z Tint)) t4006)) Sskip) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "v" t32306) (Field (field_name.Id "level") false Tint))
                    (Ecast Cl2r (Evar "lit_level" Tint)) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "v" t32306) (Field (field_name.Id "trail") false Tint))
                    (Emember_call true
                      (inl (n56691, Direct,
                          (Tfunction type CC_C Ar_Definite Tint nil)))
                      (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) nil) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "v" t32306) (Field (field_name.Id "reason") false t32303))
                    (Ecast Cl2r (Evar "reason" t4006)) t32303)) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Epostinc
                    (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "num_assigned") false Tulong)) Tulong)) ::
                (Sif None None
                  (Eseqand
                    (Eunop Unot
                      (Ecast Cint2bool
                        (Ecast Cl2r (Evar "lit_level" Tint))) Tbool)
                    (Eunop Unot
                      (Ecast Cl2r (Evar "from_external" (Qconst Tbool))) Tbool))
                  (Sexpr
                    (Emember_call true
                      (inl (n12367, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                        (Ecast Cl2r (Evar "lit" Tint)) :: nil))) Sskip) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "tmp" (Qconst Tschar)
                      (Some
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n55371 t32410))
                          (
                            (Ecast Cl2r (Evar "lit" Tint)) :: nil)))) :: nil)) ::
                (Sexpr
                  (Emember_call true
                    (inl (n56737, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tint :: Tschar :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                      (Ecast Cl2r (Evar "idx" (Qconst Tint))) ::
                      (Ecast Cl2r (Evar "tmp" (Qconst Tschar))) :: nil))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "searching_lucky_phases") false Tbool))) Tbool)
                  (Sexpr
                    (Eassign
                      (Eoperator_member_call OOSubscript n41994 Direct t32408 (
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "phases") false t32179)) (Field (field_name.Id "saved") false t1049)) ::
                          (Ecast (Cintegral Tulong)
                            (Ecast Cl2r (Evar "idx" (Qconst Tint)))) :: nil))
                      (Ecast Cl2r (Evar "tmp" (Qconst Tschar))) Tschar)) Sskip) ::
                (Sexpr
                  (Emember_call false
                    (inl (n41519, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2189 :: nil))))
                    (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "trail") false t139)) (
                      (Ecast (Cnoop (Tref (Qconst Tint))) (Evar "lit" Tint)) :: nil))) ::
                (Sif None None
                  (Emember_call true
                    (inl (n56690, Direct,
                        (Tfunction type CC_C Ar_Definite Tbool nil)))
                    (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) nil)
                  (Sseq (
                      (Sdecl (
                          (Dvar "ws" (Tref (Qconst t435))
                            (Some
                              (Ecast (Cnoop (Tref (Qconst t435)))
                                (Emember_call true
                                  (inl (n56695, Direct,
                                      (Tfunction type CC_C Ar_Definite t4023 (Tint :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                    (Eunop Uminus
                                      (Ecast Cl2r (Evar "lit" Tint)) Tint) :: nil))))) :: nil)) ::
                      (Sif None None
                        (Eunop Unot
                          (Emember_call false
                            (inl (n55564, Direct,
                                (Tfunction type CC_C Ar_Definite Tbool nil))) (Evar "ws" (Tref (Qconst t435))) nil) Tbool)
                        (Sseq (
                            (Sdecl (
                                (Dvar "w" t31526
                                  (Some
                                    (Eoperator_member_call OOSubscript n55565 Direct
                                      (Tfunction type CC_C Ar_Definite t3673 (Tulong :: nil)) ((Evar "ws" (Tref (Qconst t435))) ::
                                        (Ecast (Cintegral Tulong) (Eint 0%Z Tint)) :: nil)))) :: nil)) ::
                            (Sexpr
                              (Ecall (Ebuiltin n12895 t32422)
                                (
                                  (Ecast (Cbitcast t2)
                                    (Eaddrof (Evar "w" t31526))) :: (Eint 0%Z Tint) :: (Eint 1%Z Tint) :: nil))) :: nil)) Sskip) :: nil)) Sskip) ::
                (Sexpr
                  (Emember_call false
                    (inl (n41806, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid nil)))
                    (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "lrat_chain") false t395)) nil)) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::search_assume_decision(int) *) n56756 false
      (Build_Method Tvoid n56663 QM (("lit", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Emember_call true
                    (inl (n56669, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t32387 :: nil))))
                    (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232))))
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "internal") false t32384)))) ((Eenum_const n56665 "SEARCH") :: nil))) :: Sskip ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Emember_call true
                    (inl (n12701, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tint :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                      (Ecast Cl2r (Evar "lit" Tint)) :: nil))) ::
                (Sexpr
                  (Emember_call true
                    (inl (n12402, Direct, t18360)) (Ethis (Tptr (Tnamed n11232))) nil)) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sexpr
                  (Emember_call true
                    (inl (n56752, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (Tint :: t4006 :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                      (Ecast Cl2r (Evar "lit" Tint)) ::
                      (Ecast Cl2r (Eglobal n56754 t4006)) :: nil))) :: nil)))))).
End Propagation.

Module External.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Import skylabs.lang.cpp.parser.

#[local] Definition t2 : type := (Tptr (Qconst Tchar)).
#[local] Definition n322 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tchar) :: nil)).
#[local] Definition t20 : type := (Tnamed n322).
#[local] Definition n330 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tint) :: nil)).
#[local] Definition t28 : type := (Tnamed n330).
#[local] Definition n332 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")))) :: nil)).
#[local] Definition t30 : type := (Tnamed n332).
#[local] Definition n334 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tuint) :: nil)).
#[local] Definition t32 : type := (Tnamed n334).
#[local] Definition n336 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause"))))) :: nil)).
#[local] Definition t34 : type := (Tnamed n336).
#[local] Definition n342 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tschar) :: nil)).
#[local] Definition t40 : type := (Tnamed n342).
#[local] Definition n350 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tulonglong) :: nil)).
#[local] Definition t48 : type := (Tnamed n350).
#[local] Definition n358 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tlonglong) :: nil)).
#[local] Definition t56 : type := (Tnamed n358).
#[local] Definition n372 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Tracer"))))) :: nil)).
#[local] Definition t70 : type := (Tnamed n372).
#[local] Definition n374 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "FileTracer"))))) :: nil)).
#[local] Definition t72 : type := (Tnamed n374).
#[local] Definition n384 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: nil)))) :: nil)))) :: nil)).
#[local] Definition t82 : type := (Tnamed n384).
#[local] Definition n386 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tdouble) :: nil)).
#[local] Definition t84 : type := (Tnamed n386).
#[local] Definition n388 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Var")))) :: nil)).
#[local] Definition t86 : type := (Tnamed n388).
#[local] Definition n390 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Flags")))) :: nil)).
#[local] Definition t88 : type := (Tnamed n390).
#[local] Definition n392 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause"))))) :: (Atype t34) :: nil)))) :: nil)).
#[local] Definition t90 : type := (Tnamed n392).
#[local] Definition n394 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")))) :: (Atype t30) :: nil)))) :: nil)).
#[local] Definition t92 : type := (Tnamed n394).
#[local] Definition n396 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")))) :: nil)))) :: nil)).
#[local] Definition t94 : type := (Tnamed n396).
#[local] Definition n398 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Level")))) :: nil)).
#[local] Definition t96 : type := (Tnamed n398).
#[local] Definition n400 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tptr (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "StatTracer"))))) :: nil)).
#[local] Definition t98 : type := (Tnamed n400).
#[local] Definition n420 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Bin")).
#[local] Definition t118 : type := (Tnamed n420).
#[local] Definition n425 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t124 : type := (Tnamed n425).
#[local] Definition t125 : type := (Tptr t124).
#[local] Definition n437 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tint) :: (Atype t28) :: nil)).
#[local] Definition t139 : type := (Tnamed n437).
#[local] Definition t161 : type := (Tptr Tschar).
#[local] Definition n607 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Tracer")).
#[local] Definition t336 : type := (Tnamed n607).
#[local] Definition t337 : type := (Tptr t336).
#[local] Definition n617 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "FileTracer")).
#[local] Definition t348 : type := (Tnamed n617).
#[local] Definition t349 : type := (Tptr t348).
#[local] Definition n648 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: nil)).
#[local] Definition t385 : type := (Tnamed n648).
#[local] Definition n651 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)))) :: (Atype t385) :: nil)).
#[local] Definition t388 : type := (Tnamed n651).
#[local] Definition n657 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)).
#[local] Definition t395 : type := (Tnamed n657).
#[local] Definition n667 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Var")).
#[local] Definition t407 : type := (Tnamed n667).
#[local] Definition n672 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Flags")).
#[local] Definition t413 : type := (Tnamed n672).
#[local] Definition n677 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t125) :: (Atype t34) :: nil)).
#[local] Definition t419 : type := (Tnamed n677).
#[local] Definition n683 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t118) :: (Atype t30) :: nil)).
#[local] Definition t426 : type := (Tnamed n683).
#[local] Definition n691 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")))) :: nil)).
#[local] Definition t435 : type := (Tnamed n691).
#[local] Definition n697 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Level")).
#[local] Definition t442 : type := (Tnamed n697).
#[local] Definition n702 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "StatTracer")).
#[local] Definition t448 : type := (Tnamed n702).
#[local] Definition t449 : type := (Tptr t448).
#[local] Definition n710 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "pair")) ((Atype (Qconst (Tptr (Qconst t124)))) :: (Atype t125) :: nil)).
#[local] Definition t458 : type := (Tnamed n710).
#[local] Definition n722 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "hash")) ((Atype (Tptr (Qconst t124))) :: nil)).
#[local] Definition t472 : type := (Tnamed n722).
#[local] Definition t474 : type := (Tptr (Qconst t124)).
#[local] Definition n725 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "equal_to")) ((Atype t474) :: nil)).
#[local] Definition t476 : type := (Tnamed n725).
#[local] Definition t976 : type := (Tptr (Tnamed (Nglobal (Nid "__sFILE")))).
#[local] Definition n2093 : name := (Nglobal (Nid "fflush")).
#[local] Definition n2098 : name := (Nglobal (Nid "fprintf")).
#[local] Definition n2099 : name := (Nglobal (Nid "fputc")).
#[local] Definition n2208 : name := (Nglobal (Nid "abort")).
#[local] Definition n2209 : name := (Nglobal (Nid "abs")).
#[local] Definition n2410 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tuint) :: (Atype t32) :: nil)).
#[local] Definition t1052 : type := (Tnamed n2410).
#[local] Definition n2417 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tschar) :: (Atype t40) :: nil)).
#[local] Definition t1063 : type := (Tnamed n2417).
#[local] Definition n2446 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t337) :: (Atype t70) :: nil)).
#[local] Definition t1112 : type := (Tnamed n2446).
#[local] Definition n2448 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t349) :: (Atype t72) :: nil)).
#[local] Definition t1115 : type := (Tnamed n2448).
#[local] Definition n2450 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tulonglong) :: (Atype t48) :: nil)).
#[local] Definition t1118 : type := (Tnamed n2450).
#[local] Definition n2452 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tbool) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tbool) :: nil)))) :: nil)).
#[local] Definition t1121 : type := (Tnamed n2452).
#[local] Definition n3741 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "basic_string")) ((Atype Tchar) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "char_traits")) ((Atype Tchar) :: nil)))) :: (Atype t20) :: nil)).
#[local] Definition t2132 : type := (Tarray Tint 2).
#[local] Definition n7215 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t388) :: (Atype t82) :: nil)).
#[local] Definition n7291 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tdouble) :: (Atype t84) :: nil)).
#[local] Definition n7366 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t407) :: (Atype t86) :: nil)).
#[local] Definition n7441 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t413) :: (Atype t88) :: nil)).
#[local] Definition n7515 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t419) :: (Atype t90) :: nil)).
#[local] Definition n7589 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t426) :: (Atype t92) :: nil)).
#[local] Definition n7664 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t435) :: (Atype t94) :: nil)).
#[local] Definition n7738 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t442) :: (Atype t96) :: nil)).
#[local] Definition n7812 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t449) :: (Atype t98) :: nil)).
#[local] Definition t2997 : type := (Tnamed n3741).
#[local] Definition n9945 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "unordered_map")) ((Atype t474) :: (Atype t125) :: (Atype t472) :: (Atype t476) :: (Atype (Tnamed (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype t458) :: nil)))) :: nil)).
#[local] Definition n10395 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "__bit_reference")) ((Atype t1121) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n11277 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition n11291 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Link")).
#[local] Definition t3694 : type := (Tnamed n11291).
#[local] Definition n11293 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype t3694) :: nil)).
#[local] Definition n11444 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "score_smaller")).
#[local] Definition t3716 : type := (Tnamed n11444).
#[local] Definition n11596 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "ExternalPropagator")) (Nfunction function_qualifiers.N "notify_new_decision_level" nil)).
#[local] Definition n12159 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Options")).
#[local] Definition n12306 : name := (Nglobal (Nid "citten")).
#[local] Definition n12345 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "IncrementalKernel")).
#[local] Definition n12366 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t4036 : type := (Tnamed n12366).
#[local] Definition t4037 : type := (Tptr t4036).
#[local] Definition n12413 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "propagate" nil)).
#[local] Definition n12921 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nfunction function_qualifiers.N "fatal_message_start" nil)).
#[local] Definition t18350 : type :=
(Tfunction type CC_C Ar_Definite Tvoid nil).
#[local] Definition t18573 : type :=
(Tfunction type CC_C Ar_Definite Tvoid nil).
#[local] Definition n41882 : name := (Nscoped n437 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition n42831 : name := (Nscoped n2452 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition n42852 : name := (Nscoped n2452 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition t29490 : type :=
(Tfunction type CC_C Ar_Definite Tint nil).
#[local] Definition n54827 : name := (Nscoped n10395 (Nop_conv function_qualifiers.Nc Tbool)).
#[local] Definition t31115 : type := (Tnamed n10395).
#[local] Definition n55927 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Arena")).
#[local] Definition t31756 : type := (Tnamed n55927).
#[local] Definition n55948 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Averages")).
#[local] Definition t31788 : type := (Tnamed n55948).
#[local] Definition n56077 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "heap")) ((Atype t3716) :: nil)).
#[local] Definition n56128 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "ExternalPropagator")).
#[local] Definition n56130 : name := (Nscoped n56128 (Nfunction function_qualifiers.N "cb_decide" nil)).
#[local] Definition t32083 : type :=
(Tfunction type CC_C Ar_Definite Tint (Tint :: t976 :: nil)).
#[local] Definition n56416 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "ExtToInt")).
#[local] Definition n56419 : name := (Nscoped n56416 (Nop function_qualifiers.N OOSubscript (Tint :: nil))).
#[local] Definition t32143 : type := (Tnamed n56416).
#[local] Definition n56430 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Range")).
#[local] Definition t32165 : type := (Tnamed n56430).
#[local] Definition n56461 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Sange")).
#[local] Definition t32176 : type := (Tnamed n56461).
#[local] Definition n56482 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "ExternalPropagator")).
#[local] Definition t32185 : type := (Tnamed n56482).
#[local] Definition t32186 : type := (Tptr t32185).
#[local] Definition n56634 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Format")).
#[local] Definition t32233 : type := (Tnamed n56634).
#[local] Definition n56699 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Limit")).
#[local] Definition t32305 : type := (Tnamed n56699).
#[local] Definition n56712 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Delay")).
#[local] Definition t32320 : type := (Tnamed n56712).
#[local] Definition n56731 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Last")).
#[local] Definition t32396 : type := (Tnamed n56731).
#[local] Definition n56807 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Inc")).
#[local] Definition t32402 : type := (Tnamed n56807).
#[local] Definition t32450 : type := (Tnamed n12159).
#[local] Definition n56868 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Phases")).
#[local] Definition t32472 : type := (Tnamed n56868).
#[local] Definition n56881 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Proof")).
#[local] Definition t32488 : type := (Tnamed n56881).
#[local] Definition n56890 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Queue")).
#[local] Definition t32496 : type := (Tnamed n56890).
#[local] Definition n56928 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Reap")).
#[local] Definition t32518 : type := (Tnamed n56928).
#[local] Definition n56936 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Reluctant")).
#[local] Definition t32524 : type := (Tnamed n56936).
#[local] Definition t32540 : type :=
(Tfunction type CC_C Ar_Variadic Tint (t976 :: t2 :: nil)).
#[local] Definition t32543 : type :=
(Tfunction type CC_C Ar_Definite Tint (t976 :: nil)).
#[local] Definition n57004 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Stats")).
#[local] Definition t32568 : type := (Tnamed n57004).
#[local] Definition n57122 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition t32670 : type := (Tnamed n12306).
#[local] Definition t32671 : type := (Tptr t32670).
#[local] Definition t32672 : type := (Tnamed n12345).
#[local] Definition t32673 : type := (Tptr t32672).
#[local] Definition t32674 : type := (Tarray t32320 2).
#[local] Definition t32675 : type := (Tptr t32488).
#[local] Definition t32676 : type := (Tnamed n57122).
#[local] Definition t32677 : type := (Tptr t32676).
#[local] Definition n57123 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "External")).
#[local] Definition t32678 : type := (Tnamed n57123).
#[local] Definition t32679 : type := (Tptr t32678).
#[local] Definition n57195 : name := (Nscoped n57122 (Nfunction function_qualifiers.Nc "val" (Tint :: nil))).
#[local] Definition n57197 : name := (Nscoped n57122 (Nfunction function_qualifiers.N "fixed" (Tint :: nil))).
#[local] Definition t32712 : type := (Tnamed n57122).
#[local] Definition t32714 : type := (Tptr t32712).
#[local] Definition n57208 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nfunction function_qualifiers.N "trace_api_call" (t976 :: t32714 :: t2 :: Tint :: nil))).
#[local] Definition n57211 : name := (Nglobal (Nid "__stderrp")).
#[local] Definition t32726 : type :=
(Tfunction type CC_C Ar_Definite Tvoid (t976 :: t32714 :: t2 :: Tint :: nil)).
#[local] Definition t32728 : type := (Tnamed n11277).
#[local] Definition t32729 : type := (Tptr t32728).
#[local] Definition n57237 : name := (Nscoped n57122 (Nfunction function_qualifiers.N "notify_assignments" nil)).
#[local] Definition n57239 : name := (Nscoped n57122 (Nfunction function_qualifiers.N "notify_decision" nil)).
#[local] Definition n57241 : name := (Nscoped n57122 (Nfunction function_qualifiers.N "ask_decision" nil)).
#[local] Open Scope pstring_scope.

cpp.prog source
  abi (abi.mkT int_rank.Ilong Signed Signed Little lang_version.Cpp17)
  defns
    (Dstruct (* CaDiCaL::Internal *) n57122
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "mode") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "tier1") t2132 false
              (Some
                (Einitlist ((Eint 2%Z Tint) :: (Eint 2%Z Tint) :: nil) None t2132))
              (Build_LayoutInfo 32)) ::
            (mkMember (field_name.Id "tier2") t2132 false
              (Some
                (Einitlist ((Eint 6%Z Tint) :: (Eint 6%Z Tint) :: nil) None t2132))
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
            (mkMember (field_name.Id "reluctant") t32524 false None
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
            (mkMember (field_name.Id "probehbr_chains") (Tnamed n7215) false None
              (Build_LayoutInfo 4032)) ::
            (mkMember (field_name.Id "lrat") Tbool false None
              (Build_LayoutInfo 4224)) ::
            (mkMember (field_name.Id "frat") Tbool false None
              (Build_LayoutInfo 4232)) ::
            (mkMember (field_name.Id "new_binary_since_dedup") Tbool false None
              (Build_LayoutInfo 4240)) ::
            (mkMember (field_name.Id "level") Tint false None
              (Build_LayoutInfo 4256)) ::
            (mkMember (field_name.Id "phases") t32472 false None
              (Build_LayoutInfo 4288)) ::
            (mkMember (field_name.Id "vals") t161 false None
              (Build_LayoutInfo 5248)) ::
            (mkMember (field_name.Id "marks") t1063 false None
              (Build_LayoutInfo 5312)) ::
            (mkMember (field_name.Id "frozentab") t1052 false None
              (Build_LayoutInfo 5504)) ::
            (mkMember (field_name.Id "i2e") t139 false None
              (Build_LayoutInfo 5696)) ::
            (mkMember (field_name.Id "relevanttab") t1052 false None
              (Build_LayoutInfo 5888)) ::
            (mkMember (field_name.Id "queue") t32496 false None
              (Build_LayoutInfo 6080)) ::
            (mkMember (field_name.Id "links") (Tnamed n11293) false None
              (Build_LayoutInfo 6272)) ::
            (mkMember (field_name.Id "score_inc") Tdouble false None
              (Build_LayoutInfo 6464)) ::
            (mkMember (field_name.Id "scores") (Tnamed n56077) false None
              (Build_LayoutInfo 6528)) ::
            (mkMember (field_name.Id "stab") (Tnamed n7291) false None
              (Build_LayoutInfo 6976)) ::
            (mkMember (field_name.Id "vtab") (Tnamed n7366) false None
              (Build_LayoutInfo 7168)) ::
            (mkMember (field_name.Id "parents") t139 false None
              (Build_LayoutInfo 7360)) ::
            (mkMember (field_name.Id "ftab") (Tnamed n7441) false None
              (Build_LayoutInfo 7552)) ::
            (mkMember (field_name.Id "btab") t395 false None
              (Build_LayoutInfo 7744)) ::
            (mkMember (field_name.Id "gtab") t395 false None
              (Build_LayoutInfo 7936)) ::
            (mkMember (field_name.Id "otab") (Tnamed n7515) false None
              (Build_LayoutInfo 8128)) ::
            (mkMember (field_name.Id "ptab") t139 false None
              (Build_LayoutInfo 8320)) ::
            (mkMember (field_name.Id "ntab") t1118 false None
              (Build_LayoutInfo 8512)) ::
            (mkMember (field_name.Id "big") (Tnamed n7589) false None
              (Build_LayoutInfo 8704)) ::
            (mkMember (field_name.Id "wtab") (Tnamed n7664) false None
              (Build_LayoutInfo 8896)) ::
            (mkMember (field_name.Id "conflict") t4037 false None
              (Build_LayoutInfo 9088)) ::
            (mkMember (field_name.Id "ignore") t4037 false None
              (Build_LayoutInfo 9152)) ::
            (mkMember (field_name.Id "dummy_binary") t4037 false None
              (Build_LayoutInfo 9216)) ::
            (mkMember (field_name.Id "external_reason") t4037 false None
              (Build_LayoutInfo 9280)) ::
            (mkMember (field_name.Id "newest_clause") t4037 false None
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
            (mkMember (field_name.Id "probe_reason") t4037 false None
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
            (mkMember (field_name.Id "reap") t32518 false None
              (Build_LayoutInfo 12224)) ::
            (mkMember (field_name.Id "sweep_schedule") t139 false None
              (Build_LayoutInfo 18752)) ::
            (mkMember (field_name.Id "randomized_deciding") Tulonglong false None
              (Build_LayoutInfo 18944)) ::
            (mkMember (field_name.Id "imports") t139 false None
              (Build_LayoutInfo 19008)) ::
            (mkMember (field_name.Id "citten") t32671 false None
              (Build_LayoutInfo 19200)) ::
            (mkMember (field_name.Id "verified_inc") t32673 false None
              (Build_LayoutInfo 19264)) ::
            (mkMember (field_name.Id "verified_inc_active") Tbool false None
              (Build_LayoutInfo 19328)) ::
            (mkMember (field_name.Id "verified_inc_cached_sat") Tbool false
              (Some (Ebool false))
              (Build_LayoutInfo 19336)) ::
            (mkMember (field_name.Id "verified_inc_add_signs") t1063 false None
              (Build_LayoutInfo 19392)) ::
            (mkMember (field_name.Id "num_assigned") Tulong false None
              (Build_LayoutInfo 19584)) ::
            (mkMember (field_name.Id "probes") t139 false None
              (Build_LayoutInfo 19648)) ::
            (mkMember (field_name.Id "control") (Tnamed n7738) false None
              (Build_LayoutInfo 19840)) ::
            (mkMember (field_name.Id "clauses") t419 false None
              (Build_LayoutInfo 20032)) ::
            (mkMember (field_name.Id "averages") t31788 false None
              (Build_LayoutInfo 20224)) ::
            (mkMember (field_name.Id "delay") t32674 false None
              (Build_LayoutInfo 25408)) ::
            (mkMember (field_name.Id "congruence_delay") t32320 false None
              (Build_LayoutInfo 25792)) ::
            (mkMember (field_name.Id "lim") t32305 false None
              (Build_LayoutInfo 25984)) ::
            (mkMember (field_name.Id "last") t32396 false None
              (Build_LayoutInfo 27584)) ::
            (mkMember (field_name.Id "inc") t32402 false None
              (Build_LayoutInfo 28928)) ::
            (mkMember (field_name.Id "delaying_vivify_irredundant") t32320 false None
              (Build_LayoutInfo 29376)) ::
            (mkMember (field_name.Id "delaying_sweep") t32320 false None
              (Build_LayoutInfo 29568)) ::
            (mkMember (field_name.Id "proof") t32675 false None
              (Build_LayoutInfo 29760)) ::
            (mkMember (field_name.Id "tracers") t1112 false None
              (Build_LayoutInfo 29824)) ::
            (mkMember (field_name.Id "file_tracers") t1115 false None
              (Build_LayoutInfo 30016)) ::
            (mkMember (field_name.Id "stat_tracers") (Tnamed n7812) false None
              (Build_LayoutInfo 30208)) ::
            (mkMember (field_name.Id "opts") t32450 false None
              (Build_LayoutInfo 30400)) ::
            (mkMember (field_name.Id "stats") t32568 false None
              (Build_LayoutInfo 39680)) ::
            (mkMember (field_name.Id "arena") t31756 false None
              (Build_LayoutInfo 66752)) ::
            (mkMember (field_name.Id "gc_moved") (Tnamed n9945) false None
              (Build_LayoutInfo 67584)) ::
            (mkMember (field_name.Id "error_message") t32233 false None
              (Build_LayoutInfo 67904)) ::
            (mkMember (field_name.Id "prefix") t2997 false None
              (Build_LayoutInfo 68096)) ::
            (mkMember (field_name.Id "internal") t32677 false None
              (Build_LayoutInfo 68288)) ::
            (mkMember (field_name.Id "external") t32679 false None
              (Build_LayoutInfo 68352)) ::
            (mkMember (field_name.Id "termination_forced") (Qvolatile Tbool) false None
              (Build_LayoutInfo 68416)) ::
            (mkMember (field_name.Id "vars") (Qconst t32165) false None
              (Build_LayoutInfo 68480)) ::
            (mkMember (field_name.Id "lits") (Qconst t32176) false None
              (Build_LayoutInfo 68544)) :: nil) (nil) (nil) (Nscoped n57122 Ndtor) false None
          Unspecified 8576 8)))
    (Dmethod (* CaDiCaL::Internal::notify_decision() *) n57239 false
      (Build_Method Tvoid n57122 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Eseqor
                    (Eseqor
                      (Eunop Unot
                        (Ecast Cl2r
                          (Emember true (Ethis t32729) (Field (field_name.Id "external_prop") false Tbool))) Tbool)
                      (Ecast Cl2r
                        (Emember true (Ethis t32729) (Field (field_name.Id "external_prop_is_lazy") false Tbool))))
                    (Ecast Cl2r
                      (Emember true (Ethis t32729) (Field (field_name.Id "private_steps") false Tbool)))) Sreturn_void Sskip) ::
                (Sexpr
                  (Emember_call true
                    (inl (n57237, Direct, t18573)) (Ethis t32729) nil)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t32729) (Field (field_name.Id "notified_level") false Tint))
                    (Ecast Cl2r
                      (Emember true (Ethis t32729) (Field (field_name.Id "level") false Tint))) Tint)) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sexpr
                  (Emember_call true
                    (inl (n11596, Virtual, t18573))
                    (Ecast Cl2r
                      (Emember true
                        (Ecast Cl2r
                          (Emember true (Ethis t32729) (Field (field_name.Id "external") false t32679))) (Field (field_name.Id "propagator") false t32186))) nil)) ::
                (Sdo
                  (Sseq (
                      (Sdo
                        (Sseq (nil))
                        (Ecast Cint2bool (Eint 0%Z Tint))) ::
                      (Sif None None
                        (Eunop Unot
                          (Ecast Cint2bool
                            (Ecast Cl2r
                              (Emember false
                                (Emember true (Ethis t32729) (Field (field_name.Id "opts") false t32450)) (Field (field_name.Id "exttracecalls") false Tint)))) Tbool) Sbreak Sskip) ::
                      (Sif None None
                        (Eunop Unot
                          (Ecast Cptr2bool
                            (Ecast Cl2r
                              (Emember true
                                (Ecast Cl2r
                                  (Emember true (Ethis t32729) (Field (field_name.Id "external") false t32679))) (Field (field_name.Id "trace_api_file") false t976)))) Tbool) Sbreak Sskip) ::
                      (Sexpr
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n57208 t32726))
                          (
                            (Ecast Cl2r
                              (Emember true
                                (Ecast Cl2r
                                  (Emember true (Ethis t32729) (Field (field_name.Id "external") false t32679))) (Field (field_name.Id "trace_api_file") false t976))) :: (Ethis t32729) ::
                            (Ecast Carray2ptr (Estring (110%N :: 111%N :: 116%N :: 105%N :: 102%N :: 121%N :: 95%N :: 110%N :: 101%N :: 119%N :: 95%N :: 100%N :: 101%N :: 99%N :: 105%N :: 115%N :: 105%N :: 111%N :: 110%N :: 95%N :: 108%N :: 101%N :: 118%N :: 101%N :: 108%N :: nil) Tchar)) ::
                            (Ecast Cl2r
                              (Emember true (Ethis t32729) (Field (field_name.Id "level") false Tint))) :: nil))) :: nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::ask_decision() *) n57241 false
      (Build_Method Tint n57122 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Eseqor
                    (Eseqor
                      (Eunop Unot
                        (Ecast Cl2r
                          (Emember true (Ethis t32729) (Field (field_name.Id "external_prop") false Tbool))) Tbool)
                      (Ecast Cl2r
                        (Emember true (Ethis t32729) (Field (field_name.Id "external_prop_is_lazy") false Tbool))))
                    (Ecast Cl2r
                      (Emember true (Ethis t32729) (Field (field_name.Id "private_steps") false Tbool))))
                  (Sreturn_val (Eint 0%Z Tint)) Sskip) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sexpr
                  (Emember_call true
                    (inl (n57237, Direct, t18573)) (Ethis t32729) nil)) ::
                (Sdecl (
                    (Dvar "level_before" Tint
                      (Some
                        (Ecast Cl2r
                          (Emember true (Ethis t32729) (Field (field_name.Id "level") false Tint))))) :: nil)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t32729) (Field (field_name.Id "forced_backt_allowed") false Tbool)) (Ebool true) Tbool)) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) :: Sskip ::
                (Sdecl (
                    (Dvar "elit" Tint
                      (Some
                        (Emember_call true
                          (inl (n56130, Virtual, t29490))
                          (Ecast Cl2r
                            (Emember true
                              (Ecast Cl2r
                                (Emember true (Ethis t32729) (Field (field_name.Id "external") false t32679))) (Field (field_name.Id "propagator") false t32186))) nil))) :: nil)) ::
                (Sdo
                  (Sseq (
                      (Sdo
                        (Sseq (nil))
                        (Ecast Cint2bool (Eint 0%Z Tint))) ::
                      (Sif None None
                        (Eunop Unot
                          (Ecast Cint2bool
                            (Ecast Cl2r
                              (Emember false
                                (Emember true (Ethis t32729) (Field (field_name.Id "opts") false t32450)) (Field (field_name.Id "exttracecalls") false Tint)))) Tbool) Sbreak Sskip) ::
                      (Sif None None
                        (Eunop Unot
                          (Ecast Cptr2bool
                            (Ecast Cl2r
                              (Emember true
                                (Ecast Cl2r
                                  (Emember true (Ethis t32729) (Field (field_name.Id "external") false t32679))) (Field (field_name.Id "trace_api_file") false t976)))) Tbool) Sbreak Sskip) ::
                      (Sexpr
                        (Ecall
                          (Ecast Cfun2ptr (Eglobal n57208 t32726))
                          (
                            (Ecast Cl2r
                              (Emember true
                                (Ecast Cl2r
                                  (Emember true (Ethis t32729) (Field (field_name.Id "external") false t32679))) (Field (field_name.Id "trace_api_file") false t976))) :: (Ethis t32729) ::
                            (Ecast Carray2ptr (Estring (99%N :: 98%N :: 95%N :: 100%N :: 101%N :: 99%N :: 105%N :: 100%N :: 101%N :: nil) Tchar)) ::
                            (Ecast Cl2r (Evar "elit" Tint)) :: nil))) :: nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t32729) (Field (field_name.Id "forced_backt_allowed") false Tbool)) (Ebool false) Tbool)) ::
                (Sexpr
                  (Epostinc
                    (Emember false
                      (Emember true (Ethis t32729) (Field (field_name.Id "stats") false t32568)) (Field (field_name.Id "up_cb") false Tlonglong)) Tlonglong)) ::
                (Sexpr
                  (Epostinc
                    (Emember false
                      (Emember true (Ethis t32729) (Field (field_name.Id "stats") false t32568)) (Field (field_name.Id "up_cb_decide") false Tlonglong)) Tlonglong)) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r (Evar "elit" Tint)))
                  (Sexpr
                    (Epostinc
                      (Emember false
                        (Emember true (Ethis t32729) (Field (field_name.Id "stats") false t32568)) (Field (field_name.Id "up_cb_decided") false Tlonglong)) Tlonglong)) Sskip) ::
                (Sif None None
                  (Ebinop Bneq
                    (Ecast Cl2r (Evar "level_before" Tint))
                    (Ecast Cl2r
                      (Emember true (Ethis t32729) (Field (field_name.Id "level") false Tint))) Tbool)
                  (Sseq (
                      (Sexpr
                        (Epostinc
                          (Emember false
                            (Emember true (Ethis t32729) (Field (field_name.Id "stats") false t32568)) (Field (field_name.Id "up_cb_decide_force_bt") false Tlonglong)) Tlonglong)) ::
                      (Sexpr
                        (Emember_call true
                          (inl (n12413, Direct,
                              (Tfunction type CC_C Ar_Definite Tbool nil))) (Ethis t32729) nil)) ::
                      (Sexpr
                        (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                      (Sexpr
                        (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                      (Sexpr
                        (Emember_call true
                          (inl (n57237, Direct, t18573)) (Ethis t32729) nil)) ::
                      (Sif None None
                        (Eseqor
                          (Ebinop Blt
                            (Ecstyle_cast (Cnoop Tulong) Tulong
                              (Ecast (Cintegral Tulong)
                                (Ecast Cl2r
                                  (Emember true (Ethis t32729) (Field (field_name.Id "level") false Tint)))))
                            (Emember_call false
                              (inl (n41882, Direct,
                                  (Tfunction type CC_C Ar_Definite Tulong nil)))
                              (Ecast (Cnoop (Tref (Qconst t139)))
                                (Emember true (Ethis t32729) (Field (field_name.Id "assumptions") false t139))) nil) Tbool)
                          (Eseqand
                            (Ebinop Beq
                              (Ecstyle_cast (Cnoop Tulong) Tulong
                                (Ecast (Cintegral Tulong)
                                  (Ecast Cl2r
                                    (Emember true (Ethis t32729) (Field (field_name.Id "level") false Tint)))))
                              (Emember_call false
                                (inl (n41882, Direct,
                                    (Tfunction type CC_C Ar_Definite Tulong nil)))
                                (Ecast (Cnoop (Tref (Qconst t139)))
                                  (Emember true (Ethis t32729) (Field (field_name.Id "assumptions") false t139))) nil) Tbool)
                            (Ecast Cint2bool
                              (Emember_call false
                                (inl (n41882, Direct,
                                    (Tfunction type CC_C Ar_Definite Tulong nil)))
                                (Ecast (Cnoop (Tref (Qconst t139)))
                                  (Emember true (Ethis t32729) (Field (field_name.Id "constraint") false t139))) nil))))
                        (Sseq (
                            (Sreturn_val (Eint 0%Z Tint)) :: nil)) Sskip) ::
                      (Sreturn_val
                        (Emember_call true
                          (inl (n57241, Direct, t29490)) (Ethis t32729) nil)) :: nil)) Sskip) ::
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r (Evar "elit" Tint))) Tbool)
                  (Sreturn_val (Eint 0%Z Tint)) Sskip) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sdo
                  (Sseq (
                      (Sif None None
                        (Eandclean
                          (Eseqand
                            (Ebinop Blt
                              (Ecstyle_cast (Cnoop Tulong) Tulong
                                (Ecast (Cintegral Tulong)
                                  (Ecall
                                    (Ecast Cfun2ptr (Eglobal n2209
                                        (Tfunction type CC_C Ar_Definite Tint (Tint :: nil))))
                                    (
                                      (Ecast Cl2r (Evar "elit" Tint)) :: nil))))
                              (Emember_call false
                                (inl (n42831, Direct,
                                    (Tfunction type CC_C Ar_Definite Tulong nil)))
                                (Ecast (Cnoop (Tref (Qconst t1121)))
                                  (Emember true
                                    (Ecast Cl2r
                                      (Emember true (Ethis t32729) (Field (field_name.Id "external") false t32679))) (Field (field_name.Id "is_observed") false t1121))) nil) Tbool)
                            (Ecast Cuser
                              (Emember_call false
                                (inl (n54827, Direct,
                                    (Tfunction type CC_C Ar_Definite Tbool nil)))
                                (Ecast (Cnoop (Tref (Qconst t31115)))
                                  (Ematerialize_temp
                                    (Eoperator_member_call OOSubscript n42852 Direct
                                      (Tfunction type CC_C Ar_Definite t31115 (Tulong :: nil)) (
                                        (Emember true
                                          (Ecast Cl2r
                                            (Emember true (Ethis t32729) (Field (field_name.Id "external") false t32679))) (Field (field_name.Id "is_observed") false t1121)) ::
                                        (Ecast (Cintegral Tulong)
                                          (Ecall
                                            (Ecast Cfun2ptr (Eglobal n2209
                                                (Tfunction type CC_C Ar_Definite Tint (Tint :: nil))))
                                            (
                                              (Ecast Cl2r (Evar "elit" Tint)) :: nil))) :: nil)) Lvalue)) nil)))) Sbreak Sskip) ::
                      (Sdo
                        (Sseq (
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n12921 t18573))
                                nil)) ::
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n2098 t32540))
                                (
                                  (Ecast Cl2r (Eglobal n57211 t976)) ::
                                  (Ecast Carray2ptr (Estring (105%N :: 110%N :: 118%N :: 97%N :: 108%N :: 105%N :: 100%N :: 32%N :: 114%N :: 101%N :: 116%N :: 117%N :: 114%N :: 110%N :: 32%N :: 118%N :: 97%N :: 108%N :: 117%N :: 101%N :: 32%N :: 37%N :: 100%N :: 32%N :: 116%N :: 111%N :: 32%N :: 99%N :: 97%N :: 108%N :: 108%N :: 98%N :: 97%N :: 99%N :: 107%N :: 32%N :: 39%N :: 37%N :: 115%N :: 39%N :: 58%N :: 32%N :: nil) Tchar)) ::
                                  (Ecast Cl2r (Evar "elit" Tint)) ::
                                  (Ecast Carray2ptr (Estring (99%N :: 98%N :: 95%N :: 100%N :: 101%N :: 99%N :: 105%N :: 100%N :: 101%N :: nil) Tchar)) :: nil))) ::
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n2098 t32540))
                                (
                                  (Ecast Cl2r (Eglobal n57211 t976)) ::
                                  (Ecast Carray2ptr (Estring (101%N :: 120%N :: 116%N :: 101%N :: 114%N :: 110%N :: 97%N :: 108%N :: 32%N :: 100%N :: 101%N :: 99%N :: 105%N :: 115%N :: 105%N :: 111%N :: 110%N :: 115%N :: 32%N :: 97%N :: 114%N :: 101%N :: 32%N :: 111%N :: 110%N :: 108%N :: 121%N :: 32%N :: 97%N :: 108%N :: 108%N :: 111%N :: 119%N :: 101%N :: 100%N :: 32%N :: 111%N :: 118%N :: 101%N :: 114%N :: 32%N :: 111%N :: 98%N :: 115%N :: 101%N :: 114%N :: 118%N :: 101%N :: 100%N :: 32%N :: 118%N :: 97%N :: 114%N :: 105%N :: 97%N :: 98%N :: 108%N :: 101%N :: 115%N :: 46%N :: nil) Tchar)) :: nil))) ::
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n2099 t32083))
                                (
                                  (Ecast (Cintegral Tint) (Echar 10%N Tchar)) ::
                                  (Ecast Cl2r (Eglobal n57211 t976)) :: nil))) ::
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n2093 t32543))
                                (
                                  (Ecast Cl2r (Eglobal n57211 t976)) :: nil))) ::
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n2208 t18350))
                                nil)) :: nil))
                        (Ecast Cint2bool (Eint 0%Z Tint))) :: nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "ilit" Tint
                      (Some
                        (Eoperator_member_call OOSubscript n56419 Direct
                          (Tfunction type CC_C Ar_Definite Tint (Tint :: nil)) (
                            (Emember true
                              (Ecast Cl2r
                                (Emember true (Ethis t32729) (Field (field_name.Id "external") false t32679))) (Field (field_name.Id "e2i") false t32143)) ::
                            (Ecall
                              (Ecast Cfun2ptr (Eglobal n2209
                                  (Tfunction type CC_C Ar_Definite Tint (Tint :: nil))))
                              (
                                (Ecast Cl2r (Evar "elit" Tint)) :: nil)) :: nil)))) :: nil)) ::
                (Sif None None
                  (Ebinop Blt
                    (Ecast Cl2r (Evar "elit" Tint)) (Eint 0%Z Tint) Tbool)
                  (Sexpr
                    (Eassign (Evar "ilit" Tint)
                      (Eunop Uminus
                        (Ecast Cl2r (Evar "ilit" Tint)) Tint) Tint)) Sskip) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sdo
                  (Sseq (
                      (Sif None None
                        (Eseqand
                          (Eunop Unot
                            (Ecast Cint2bool
                              (Emember_call true
                                (inl (n57197, Direct,
                                    (Tfunction type CC_C Ar_Definite Tint (Tint :: nil)))) (Ethis t32729) (
                                  (Ecast Cl2r (Evar "ilit" Tint)) :: nil))) Tbool)
                          (Eunop Unot
                            (Ecast Cint2bool
                              (Emember_call true
                                (inl (n57195, Direct,
                                    (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                                (Ecast (Cnoop (Tptr (Qconst t32728))) (Ethis t32729)) (
                                  (Ecast Cl2r (Evar "ilit" Tint)) :: nil))) Tbool)) Sbreak Sskip) ::
                      (Sdo
                        (Sseq (
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n12921 t18573))
                                nil)) ::
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n2098 t32540))
                                (
                                  (Ecast Cl2r (Eglobal n57211 t976)) ::
                                  (Ecast Carray2ptr (Estring (105%N :: 110%N :: 118%N :: 97%N :: 108%N :: 105%N :: 100%N :: 32%N :: 114%N :: 101%N :: 116%N :: 117%N :: 114%N :: 110%N :: 32%N :: 118%N :: 97%N :: 108%N :: 117%N :: 101%N :: 32%N :: 37%N :: 100%N :: 32%N :: 116%N :: 111%N :: 32%N :: 99%N :: 97%N :: 108%N :: 108%N :: 98%N :: 97%N :: 99%N :: 107%N :: 32%N :: 39%N :: 37%N :: 115%N :: 39%N :: 58%N :: 32%N :: nil) Tchar)) ::
                                  (Ecast Cl2r (Evar "elit" Tint)) ::
                                  (Ecast Carray2ptr (Estring (99%N :: 98%N :: 95%N :: 100%N :: 101%N :: 99%N :: 105%N :: 100%N :: 101%N :: nil) Tchar)) :: nil))) ::
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n2098 t32540))
                                (
                                  (Ecast Cl2r (Eglobal n57211 t976)) ::
                                  (Ecast Carray2ptr (Estring (101%N :: 120%N :: 116%N :: 101%N :: 114%N :: 110%N :: 97%N :: 108%N :: 32%N :: 100%N :: 101%N :: 99%N :: 105%N :: 115%N :: 105%N :: 111%N :: 110%N :: 115%N :: 32%N :: 97%N :: 114%N :: 101%N :: 32%N :: 111%N :: 110%N :: 108%N :: 121%N :: 32%N :: 97%N :: 108%N :: 108%N :: 111%N :: 119%N :: 101%N :: 100%N :: 32%N :: 111%N :: 118%N :: 101%N :: 114%N :: 32%N :: 117%N :: 110%N :: 97%N :: 115%N :: 115%N :: 105%N :: 103%N :: 110%N :: 101%N :: 100%N :: 32%N :: 118%N :: 97%N :: 114%N :: 105%N :: 97%N :: 98%N :: 108%N :: 101%N :: 115%N :: 46%N :: nil) Tchar)) :: nil))) ::
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n2099 t32083))
                                (
                                  (Ecast (Cintegral Tint) (Echar 10%N Tchar)) ::
                                  (Ecast Cl2r (Eglobal n57211 t976)) :: nil))) ::
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n2093 t32543))
                                (
                                  (Ecast Cl2r (Eglobal n57211 t976)) :: nil))) ::
                            (Sexpr
                              (Ecall
                                (Ecast Cfun2ptr (Eglobal n2208 t18350))
                                nil)) :: nil))
                        (Ecast Cint2bool (Eint 0%Z Tint))) :: nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "ilit" Tint))) :: nil)))))).
End External.

Module Variables.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Import skylabs.lang.cpp.parser.

#[local] Definition n56536 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition n56623 : name := (Nscoped n56536 (Nfunction function_qualifiers.N "check_var_stats" nil)).
#[local] Open Scope pstring_scope.

cpp.prog source
  abi (abi.mkT int_rank.Ilong Signed Signed Little lang_version.Cpp17)
  defns
    (Dmethod (* CaDiCaL::Internal::check_var_stats() *) n56623 false
      (Build_Method Tvoid n56536 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (nil)))))).
End Variables.
