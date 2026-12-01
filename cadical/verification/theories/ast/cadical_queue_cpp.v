Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Import skylabs.lang.cpp.parser.

#[local] Definition n1 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "integral_constant")) ((Atype Tbool) :: (Avalue (Eint 1%Z Tbool)) :: nil)).
#[local] Definition n2 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "integral_constant")) ((Atype Tbool) :: (Avalue (Eint 0%Z Tbool)) :: nil)).
#[local] Definition n3 : name := (Nscoped (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Link")))) :: nil)) (Nfunction function_qualifiers.N "grow" (Tulong :: nil))).
#[local] Definition n4 : name := (Nscoped (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Link")))) :: nil)) (Nctor nil)).
#[local] Definition n5 : name := (Nscoped (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Link")))) :: nil)) (Nctor (Tulong :: nil))).
#[local] Definition n6 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Link")).
#[local] Definition t1 : type := (Tnamed n6).
#[local] Definition t2 : type := (Tref (Qconst t1)).
#[local] Definition n7 : name := (Nscoped (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype t1) :: nil)) (Nctor (Tulong :: t2 :: nil))).
#[local] Definition n8 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype t1) :: nil)).
#[local] Definition t3 : type := (Tnamed n8).
#[local] Definition t4 : type := (Tref (Qconst t3)).
#[local] Definition n9 : name := (Nscoped n8 (Nctor (t4 :: nil))).
#[local] Definition t5 : type := (Trv_ref t3).
#[local] Definition n10 : name := (Nscoped n8 (Nctor (t5 :: nil))).
#[local] Definition t6 : type := (Tref t3).
#[local] Definition n11 : name := (Nscoped n8 (Nop function_qualifiers.N OOEqual (t4 :: nil))).
#[local] Definition n12 : name := (Nscoped n8 (Nop function_qualifiers.N OOEqual (t5 :: nil))).
#[local] Definition n13 : name := (Nscoped n8 Ndtor).
#[local] Definition n14 : name := (Nscoped n8 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition n15 : name := (Nscoped n8 (Nfunction function_qualifiers.Nc "capacity" nil)).
#[local] Definition n16 : name := (Nscoped n8 (Nfunction function_qualifiers.Nc "empty" nil)).
#[local] Definition t7 : type := (Tptr t1).
#[local] Definition n17 : name := (Nscoped n8 (Nfunction function_qualifiers.N "data" nil)).
#[local] Definition t8 : type := (Tptr (Qconst t1)).
#[local] Definition n18 : name := (Nscoped n8 (Nfunction function_qualifiers.Nc "data" nil)).
#[local] Definition n19 : name := (Nscoped n8 (Nop function_qualifiers.Nc OOSubscript (Tulong :: nil))).
#[local] Definition t9 : type := (Tref t1).
#[local] Definition n20 : name := (Nscoped n8 (Nfunction function_qualifiers.N "front" nil)).
#[local] Definition n21 : name := (Nscoped n8 (Nfunction function_qualifiers.Nc "front" nil)).
#[local] Definition n22 : name := (Nscoped n8 (Nfunction function_qualifiers.N "back" nil)).
#[local] Definition n23 : name := (Nscoped n8 (Nfunction function_qualifiers.Nc "back" nil)).
#[local] Definition n24 : name := (Nscoped n8 (Nfunction function_qualifiers.N "begin" nil)).
#[local] Definition n25 : name := (Nscoped n8 (Nfunction function_qualifiers.N "end" nil)).
#[local] Definition n26 : name := (Nscoped n8 (Nfunction function_qualifiers.Nc "begin" nil)).
#[local] Definition n27 : name := (Nscoped n8 (Nfunction function_qualifiers.Nc "end" nil)).
#[local] Definition n28 : name := (Nscoped n8 (Nfunction function_qualifiers.Nc "cbegin" nil)).
#[local] Definition n29 : name := (Nscoped n8 (Nfunction function_qualifiers.Nc "cend" nil)).
#[local] Definition n30 : name := (Nscoped n8 (Nfunction function_qualifiers.N "reserve" (Tulong :: nil))).
#[local] Definition n31 : name := (Nscoped n8 (Nfunction function_qualifiers.N "push_back" (t2 :: nil))).
#[local] Definition n32 : name := (Nscoped n8 (Nfunction function_qualifiers.N "pop_back" nil)).
#[local] Definition n33 : name := (Nscoped n8 (Nfunction function_qualifiers.N "clear" nil)).
#[local] Definition n34 : name := (Nscoped n8 (Nfunction function_qualifiers.N "resize" (Tulong :: nil))).
#[local] Definition n35 : name := (Nscoped n8 (Nfunction function_qualifiers.N "resize" (Tulong :: t2 :: nil))).
#[local] Definition n36 : name := (Nscoped n8 (Nfunction function_qualifiers.N "shrink_to_fit" nil)).
#[local] Definition n37 : name := (Nscoped n8 (Nfunction function_qualifiers.N "swap" (t6 :: nil))).
#[local] Definition t10 : type := (Tptr Tvoid).
#[local] Definition t11 : type := (Tptr (Qconst Tvoid)).
#[local] Definition n38 : name := (Nglobal (Nid "__builtin_memcpy")).
#[local] Definition n39 : name := (Nscoped (Nglobal (Nid "std")) (Nid "byte")).
#[local] Definition t12 : type := (Tenum (Nscoped (Nglobal (Nid "std")) (Nid "byte"))).
#[local] Definition n40 : name := (Nscoped (Nglobal (Nid "std")) (Nop function_qualifiers.N OOPipe (t12 :: t12 :: nil))).
#[local] Definition t13 : type := (Tref t12).
#[local] Definition n41 : name := (Nscoped (Nglobal (Nid "std")) (Nop function_qualifiers.N OOPipeEqual (t13 :: t12 :: nil))).
#[local] Definition t14 : type := 
(Tfunction type CC_C Ar_Definite t12 (t12 :: t12 :: nil)).
#[local] Definition t15 : type := (Tptr t14).
#[local] Definition n42 : name := (Nscoped (Nglobal (Nid "std")) (Nop function_qualifiers.N OOAmp (t12 :: t12 :: nil))).
#[local] Definition n43 : name := (Nscoped (Nglobal (Nid "std")) (Nop function_qualifiers.N OOAmpEqual (t13 :: t12 :: nil))).
#[local] Definition n44 : name := (Nscoped (Nglobal (Nid "std")) (Nop function_qualifiers.N OOCaret (t12 :: t12 :: nil))).
#[local] Definition n45 : name := (Nscoped (Nglobal (Nid "std")) (Nop function_qualifiers.N OOCaretEqual (t13 :: t12 :: nil))).
#[local] Definition n46 : name := (Nscoped (Nglobal (Nid "std")) (Nop function_qualifiers.N OOTilde (t12 :: nil))).
#[local] Definition n47 : name := (Nscoped n8 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n48 : name := (Nglobal (Nid "__mbstate_t")).
#[local] Definition t16 : type := (Tarray Tchar 128).
#[local] Definition n49 : name := (Nscoped n48 (Nctor nil)).
#[local] Definition t17 : type := (Tnamed n48).
#[local] Definition t18 : type := (Tref (Qconst t17)).
#[local] Definition n50 : name := (Nscoped n48 (Nctor (t18 :: nil))).
#[local] Definition t19 : type := (Tref t17).
#[local] Definition n51 : name := (Nscoped n48 (Nop function_qualifiers.N OOEqual (t18 :: nil))).
#[local] Definition t20 : type := (Tnamed n48).
#[local] Definition t21 : type := (Tptr t20).
#[local] Definition t22 : type := (Trv_ref t17).
#[local] Definition n52 : name := (Nscoped n48 (Nctor (t22 :: nil))).
#[local] Definition n53 : name := (Nscoped n48 (Nop function_qualifiers.N OOEqual (t22 :: nil))).
#[local] Definition n54 : name := (Nscoped n48 Ndtor).
#[local] Definition n55 : name := (Nglobal (Nid "__darwin_pthread_handler_rec")).
#[local] Definition t23 : type := (Tptr
  (Tfunction type CC_C Ar_Definite Tvoid (t10 :: nil))).
#[local] Definition t24 : type := (Tnamed n55).
#[local] Definition t25 : type := (Tptr t24).
#[local] Definition n56 : name := (Nscoped n55 (Nctor nil)).
#[local] Definition t26 : type := (Tnamed n55).
#[local] Definition t27 : type := (Tref (Qconst t26)).
#[local] Definition n57 : name := (Nscoped n55 (Nctor (t27 :: nil))).
#[local] Definition t28 : type := (Tref t26).
#[local] Definition n58 : name := (Nscoped n55 (Nop function_qualifiers.N OOEqual (t27 :: nil))).
#[local] Definition t29 : type := (Tnamed n55).
#[local] Definition t30 : type := (Tptr t29).
#[local] Definition t31 : type := (Trv_ref t26).
#[local] Definition n59 : name := (Nscoped n55 (Nctor (t31 :: nil))).
#[local] Definition n60 : name := (Nscoped n55 (Nop function_qualifiers.N OOEqual (t31 :: nil))).
#[local] Definition n61 : name := (Nscoped n55 Ndtor).
#[local] Definition n62 : name := (Nglobal (Nid "_opaque_pthread_attr_t")).
#[local] Definition t32 : type := (Tarray Tchar 56).
#[local] Definition n63 : name := (Nscoped n62 (Nctor nil)).
#[local] Definition t33 : type := (Tnamed n62).
#[local] Definition t34 : type := (Tref (Qconst t33)).
#[local] Definition n64 : name := (Nscoped n62 (Nctor (t34 :: nil))).
#[local] Definition t35 : type := (Tref t33).
#[local] Definition n65 : name := (Nscoped n62 (Nop function_qualifiers.N OOEqual (t34 :: nil))).
#[local] Definition t36 : type := 
(Tfunction type CC_C Ar_Definite t10 (t10 :: t11 :: Tulong :: nil)).
#[local] Definition t37 : type := (Tptr t36).
#[local] Definition t38 : type := (Tptr t32).
#[local] Definition t39 : type := (Tptr (Qconst t32)).
#[local] Definition t40 : type := (Tnamed n62).
#[local] Definition t41 : type := (Tptr t40).
#[local] Definition t42 : type := (Trv_ref t33).
#[local] Definition n66 : name := (Nscoped n62 (Nctor (t42 :: nil))).
#[local] Definition n67 : name := (Nscoped n62 (Nop function_qualifiers.N OOEqual (t42 :: nil))).
#[local] Definition n68 : name := (Nscoped n62 Ndtor).
#[local] Definition n69 : name := (Nglobal (Nid "_opaque_pthread_cond_t")).
#[local] Definition t43 : type := (Tarray Tchar 40).
#[local] Definition n70 : name := (Nscoped n69 (Nctor nil)).
#[local] Definition t44 : type := (Tnamed n69).
#[local] Definition t45 : type := (Tref (Qconst t44)).
#[local] Definition n71 : name := (Nscoped n69 (Nctor (t45 :: nil))).
#[local] Definition t46 : type := (Tref t44).
#[local] Definition n72 : name := (Nscoped n69 (Nop function_qualifiers.N OOEqual (t45 :: nil))).
#[local] Definition t47 : type := (Tptr t43).
#[local] Definition t48 : type := (Tptr (Qconst t43)).
#[local] Definition t49 : type := (Tnamed n69).
#[local] Definition t50 : type := (Tptr t49).
#[local] Definition t51 : type := (Trv_ref t44).
#[local] Definition n73 : name := (Nscoped n69 (Nctor (t51 :: nil))).
#[local] Definition n74 : name := (Nscoped n69 (Nop function_qualifiers.N OOEqual (t51 :: nil))).
#[local] Definition n75 : name := (Nscoped n69 Ndtor).
#[local] Definition n76 : name := (Nglobal (Nid "_opaque_pthread_condattr_t")).
#[local] Definition t52 : type := (Tarray Tchar 8).
#[local] Definition n77 : name := (Nscoped n76 (Nctor nil)).
#[local] Definition t53 : type := (Tnamed n76).
#[local] Definition t54 : type := (Tref (Qconst t53)).
#[local] Definition n78 : name := (Nscoped n76 (Nctor (t54 :: nil))).
#[local] Definition t55 : type := (Tref t53).
#[local] Definition n79 : name := (Nscoped n76 (Nop function_qualifiers.N OOEqual (t54 :: nil))).
#[local] Definition t56 : type := (Tptr t52).
#[local] Definition t57 : type := (Tptr (Qconst t52)).
#[local] Definition t58 : type := (Tnamed n76).
#[local] Definition t59 : type := (Tptr t58).
#[local] Definition t60 : type := (Trv_ref t53).
#[local] Definition n80 : name := (Nscoped n76 (Nctor (t60 :: nil))).
#[local] Definition n81 : name := (Nscoped n76 (Nop function_qualifiers.N OOEqual (t60 :: nil))).
#[local] Definition n82 : name := (Nscoped n76 Ndtor).
#[local] Definition n83 : name := (Nglobal (Nid "_opaque_pthread_mutex_t")).
#[local] Definition n84 : name := (Nscoped n83 (Nctor nil)).
#[local] Definition t61 : type := (Tnamed n83).
#[local] Definition t62 : type := (Tref (Qconst t61)).
#[local] Definition n85 : name := (Nscoped n83 (Nctor (t62 :: nil))).
#[local] Definition t63 : type := (Tref t61).
#[local] Definition n86 : name := (Nscoped n83 (Nop function_qualifiers.N OOEqual (t62 :: nil))).
#[local] Definition t64 : type := (Tnamed n83).
#[local] Definition t65 : type := (Tptr t64).
#[local] Definition t66 : type := (Trv_ref t61).
#[local] Definition n87 : name := (Nscoped n83 (Nctor (t66 :: nil))).
#[local] Definition n88 : name := (Nscoped n83 (Nop function_qualifiers.N OOEqual (t66 :: nil))).
#[local] Definition n89 : name := (Nscoped n83 Ndtor).
#[local] Definition n90 : name := (Nglobal (Nid "_opaque_pthread_mutexattr_t")).
#[local] Definition n91 : name := (Nscoped n90 (Nctor nil)).
#[local] Definition t67 : type := (Tnamed n90).
#[local] Definition t68 : type := (Tref (Qconst t67)).
#[local] Definition n92 : name := (Nscoped n90 (Nctor (t68 :: nil))).
#[local] Definition t69 : type := (Tref t67).
#[local] Definition n93 : name := (Nscoped n90 (Nop function_qualifiers.N OOEqual (t68 :: nil))).
#[local] Definition t70 : type := (Tnamed n90).
#[local] Definition t71 : type := (Tptr t70).
#[local] Definition t72 : type := (Trv_ref t67).
#[local] Definition n94 : name := (Nscoped n90 (Nctor (t72 :: nil))).
#[local] Definition n95 : name := (Nscoped n90 (Nop function_qualifiers.N OOEqual (t72 :: nil))).
#[local] Definition n96 : name := (Nscoped n90 Ndtor).
#[local] Definition n97 : name := (Nglobal (Nid "_opaque_pthread_once_t")).
#[local] Definition n98 : name := (Nscoped n97 (Nctor nil)).
#[local] Definition t73 : type := (Tnamed n97).
#[local] Definition t74 : type := (Tref (Qconst t73)).
#[local] Definition n99 : name := (Nscoped n97 (Nctor (t74 :: nil))).
#[local] Definition t75 : type := (Tref t73).
#[local] Definition n100 : name := (Nscoped n97 (Nop function_qualifiers.N OOEqual (t74 :: nil))).
#[local] Definition t76 : type := (Tnamed n97).
#[local] Definition t77 : type := (Tptr t76).
#[local] Definition t78 : type := (Trv_ref t73).
#[local] Definition n101 : name := (Nscoped n97 (Nctor (t78 :: nil))).
#[local] Definition n102 : name := (Nscoped n97 (Nop function_qualifiers.N OOEqual (t78 :: nil))).
#[local] Definition n103 : name := (Nscoped n97 Ndtor).
#[local] Definition n104 : name := (Nglobal (Nid "_opaque_pthread_rwlock_t")).
#[local] Definition t79 : type := (Tarray Tchar 192).
#[local] Definition n105 : name := (Nscoped n104 (Nctor nil)).
#[local] Definition t80 : type := (Tnamed n104).
#[local] Definition t81 : type := (Tref (Qconst t80)).
#[local] Definition n106 : name := (Nscoped n104 (Nctor (t81 :: nil))).
#[local] Definition t82 : type := (Tref t80).
#[local] Definition n107 : name := (Nscoped n104 (Nop function_qualifiers.N OOEqual (t81 :: nil))).
#[local] Definition t83 : type := (Tptr t79).
#[local] Definition t84 : type := (Tptr (Qconst t79)).
#[local] Definition t85 : type := (Tnamed n104).
#[local] Definition t86 : type := (Tptr t85).
#[local] Definition t87 : type := (Trv_ref t80).
#[local] Definition n108 : name := (Nscoped n104 (Nctor (t87 :: nil))).
#[local] Definition n109 : name := (Nscoped n104 (Nop function_qualifiers.N OOEqual (t87 :: nil))).
#[local] Definition n110 : name := (Nscoped n104 Ndtor).
#[local] Definition n111 : name := (Nglobal (Nid "_opaque_pthread_rwlockattr_t")).
#[local] Definition t88 : type := (Tarray Tchar 16).
#[local] Definition n112 : name := (Nscoped n111 (Nctor nil)).
#[local] Definition t89 : type := (Tnamed n111).
#[local] Definition t90 : type := (Tref (Qconst t89)).
#[local] Definition n113 : name := (Nscoped n111 (Nctor (t90 :: nil))).
#[local] Definition t91 : type := (Tref t89).
#[local] Definition n114 : name := (Nscoped n111 (Nop function_qualifiers.N OOEqual (t90 :: nil))).
#[local] Definition t92 : type := (Tptr t88).
#[local] Definition t93 : type := (Tptr (Qconst t88)).
#[local] Definition t94 : type := (Tnamed n111).
#[local] Definition t95 : type := (Tptr t94).
#[local] Definition t96 : type := (Trv_ref t89).
#[local] Definition n115 : name := (Nscoped n111 (Nctor (t96 :: nil))).
#[local] Definition n116 : name := (Nscoped n111 (Nop function_qualifiers.N OOEqual (t96 :: nil))).
#[local] Definition n117 : name := (Nscoped n111 Ndtor).
#[local] Definition n118 : name := (Nglobal (Nid "_opaque_pthread_t")).
#[local] Definition t97 : type := (Tarray Tchar 8176).
#[local] Definition n119 : name := (Nscoped n118 (Nctor nil)).
#[local] Definition t98 : type := (Tnamed n118).
#[local] Definition t99 : type := (Tref (Qconst t98)).
#[local] Definition n120 : name := (Nscoped n118 (Nctor (t99 :: nil))).
#[local] Definition t100 : type := (Tref t98).
#[local] Definition n121 : name := (Nscoped n118 (Nop function_qualifiers.N OOEqual (t99 :: nil))).
#[local] Definition t101 : type := (Tptr t97).
#[local] Definition t102 : type := (Tptr (Qconst t97)).
#[local] Definition t103 : type := (Tnamed n118).
#[local] Definition t104 : type := (Tptr t103).
#[local] Definition t105 : type := (Trv_ref t98).
#[local] Definition n122 : name := (Nscoped n118 (Nctor (t105 :: nil))).
#[local] Definition n123 : name := (Nscoped n118 (Nop function_qualifiers.N OOEqual (t105 :: nil))).
#[local] Definition n124 : name := (Nscoped n118 Ndtor).
#[local] Definition n125 : name := (Nscoped n6 (Nctor nil)).
#[local] Definition t106 : type := (Tnamed n6).
#[local] Definition t107 : type := (Tref (Qconst t106)).
#[local] Definition n126 : name := (Nscoped n6 (Nctor (t107 :: nil))).
#[local] Definition t108 : type := (Tref t106).
#[local] Definition n127 : name := (Nscoped n6 (Nop function_qualifiers.N OOEqual (t107 :: nil))).
#[local] Definition t109 : type := (Tptr t1).
#[local] Definition t110 : type := (Trv_ref t106).
#[local] Definition n128 : name := (Nscoped n6 (Nctor (t110 :: nil))).
#[local] Definition n129 : name := (Nscoped n6 (Nop function_qualifiers.N OOEqual (t110 :: nil))).
#[local] Definition n130 : name := (Nscoped n6 Ndtor).
#[local] Definition n131 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Queue")).
#[local] Definition n132 : name := (Nscoped n131 (Nctor nil)).
#[local] Definition t111 : type := (Tref (Tnamed n8)).
#[local] Definition n133 : name := (Nscoped n131 (Nfunction function_qualifiers.N "dequeue" (t111 :: Tint :: nil))).
#[local] Definition n134 : name := (Nscoped n131 (Nfunction function_qualifiers.N "enqueue" (t111 :: Tint :: nil))).
#[local] Definition n135 : name := (Nscoped n131 (Nfunction function_qualifiers.N "bury" (t111 :: Tint :: nil))).
#[local] Definition n136 : name := (Nscoped n131 (Nfunction function_qualifiers.N "insert_after" (t111 :: Tint :: Tint :: nil))).
#[local] Definition t112 : type := (Tnamed n131).
#[local] Definition t113 : type := (Tref (Qconst t112)).
#[local] Definition n137 : name := (Nscoped n131 (Nctor (t113 :: nil))).
#[local] Definition t114 : type := (Tref t112).
#[local] Definition n138 : name := (Nscoped n131 (Nop function_qualifiers.N OOEqual (t113 :: nil))).
#[local] Definition t115 : type := (Tnamed n131).
#[local] Definition t116 : type := (Tptr t115).
#[local] Definition t117 : type := (Trv_ref t112).
#[local] Definition n139 : name := (Nscoped n131 (Nctor (t117 :: nil))).
#[local] Definition n140 : name := (Nscoped n131 (Nop function_qualifiers.N OOEqual (t117 :: nil))).
#[local] Definition n141 : name := (Nscoped n131 Ndtor).
#[local] Definition t118 : type := (Tptr (Qconst Tschar)).
#[local] Definition t119 : type := (Tptr (Qconst t106)).
#[local] Definition t120 : type := (Tref Tlonglong).
#[local] Definition n142 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nfunction function_qualifiers.N "queue_search" (t118 :: t119 :: Tint :: Tint :: t120 :: nil))).

Import skylabs.lang.cpp.parser.
#[local] Open Scope pstring_scope.

cpp.prog source
  abi (abi.mkT int_rank.Ilong Signed Signed Little lang_version.Cpp17)
  defns
    (Dtype n1)
    (Dtype n2)
    (Dmethod n3 false
      (Build_Method Tvoid n8 QM (("min_cap", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dconstructor n4
      (Build_Ctor n8 nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dconstructor n5
      (Build_Ctor n8 (("n", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dconstructor n7
      (Build_Ctor n8 (("n", Tulong) :: ("val", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dconstructor n9
      (Build_Ctor n8 (("other", t4) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dconstructor n10
      (Build_Ctor n8 (("other", t5) :: nil) CC_C Ar_Definite exception_spec.NoThrow None))
    (Dmethod n11 false
      (Build_Method t6 n8 QM (("other", t4) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n12 false
      (Build_Method t6 n8 QM (("other", t5) :: nil) CC_C Ar_Definite exception_spec.NoThrow None))
    (Ddestructor n13
      (Build_Dtor n8 CC_C exception_spec.NoThrow None))
    (Dmethod n14 false
      (Build_Method Tulong n8 QC nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n15 false
      (Build_Method Tulong n8 QC nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n16 false
      (Build_Method Tbool n8 QC nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n17 false
      (Build_Method t7 n8 QM nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n18 false
      (Build_Method t8 n8 QC nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n19 false
      (Build_Method t2 n8 QC (("i", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n20 false
      (Build_Method t9 n8 QM nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n21 false
      (Build_Method t2 n8 QC nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n22 false
      (Build_Method t9 n8 QM nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n23 false
      (Build_Method t2 n8 QC nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n24 false
      (Build_Method t7 n8 QM nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n25 false
      (Build_Method t7 n8 QM nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n26 false
      (Build_Method t8 n8 QC nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n27 false
      (Build_Method t8 n8 QC nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n28 false
      (Build_Method t8 n8 QC nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n29 false
      (Build_Method t8 n8 QC nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n30 false
      (Build_Method Tvoid n8 QM (("new_cap", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n31 false
      (Build_Method Tvoid n8 QM (("val", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n32 false
      (Build_Method Tvoid n8 QM nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n33 false
      (Build_Method Tvoid n8 QM nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n34 false
      (Build_Method Tvoid n8 QM (("new_len", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n35 false
      (Build_Method Tvoid n8 QM (("new_len", Tulong) :: ("val", t2) :: nil) CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n36 false
      (Build_Method Tvoid n8 QM nil CC_C Ar_Definite exception_spec.MayThrow None))
    (Dmethod n37 false
      (Build_Method Tvoid n8 QM (("other", t6) :: nil) CC_C Ar_Definite exception_spec.NoThrow None))
    (Dfunction n38
      (Build_Func t10
        (((localname.anon 0), t10) :: ((localname.anon 1), t11) :: ((localname.anon 2), Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Builtin "__builtin_memcpy"))))
    (Dtypedef (Nglobal (Nid "__int128_t")) Tint128_t)
    (Dtypedef (Nglobal (Nid "__uint128_t")) Tuint128_t)
    (Dtypedef (Nglobal (Nid "__NSConstantString")) (Tnamed (Nglobal (Nid "__NSConstantString_tag"))))
    (Dtypedef (Nglobal (Nid "__Int8x8_t")) (Tunsupported "Vector __attribute__((neon_vector_type(8))) signed char"))
    (Dtypedef (Nglobal (Nid "__Int16x4_t")) (Tunsupported "Vector __attribute__((neon_vector_type(4))) short"))
    (Dtypedef (Nglobal (Nid "__Int32x2_t")) (Tunsupported "Vector __attribute__((neon_vector_type(2))) int"))
    (Dtypedef (Nglobal (Nid "__Uint8x8_t")) (Tunsupported "Vector __attribute__((neon_vector_type(8))) unsigned char"))
    (Dtypedef (Nglobal (Nid "__Uint16x4_t")) (Tunsupported "Vector __attribute__((neon_vector_type(4))) unsigned short"))
    (Dtypedef (Nglobal (Nid "__Uint32x2_t")) (Tunsupported "Vector __attribute__((neon_vector_type(2))) unsigned int"))
    (Dtypedef (Nglobal (Nid "__Float16x4_t")) (Tunsupported "Vector __attribute__((neon_vector_type(4))) __fp16"))
    (Dtypedef (Nglobal (Nid "__Float32x2_t")) (Tunsupported "Vector __attribute__((neon_vector_type(2))) float"))
    (Dtypedef (Nglobal (Nid "__Poly8x8_t")) (Tunsupported "Vector __attribute__((neon_polyvector_type(8))) unsigned char"))
    (Dtypedef (Nglobal (Nid "__Poly16x4_t")) (Tunsupported "Vector __attribute__((neon_polyvector_type(4))) unsigned short"))
    (Dtypedef (Nglobal (Nid "__Bfloat16x4_t")) (Tunsupported "Vector __attribute__((neon_vector_type(4))) __bf16"))
    (Dtypedef (Nglobal (Nid "__Int8x16_t")) (Tunsupported "Vector __attribute__((neon_vector_type(16))) signed char"))
    (Dtypedef (Nglobal (Nid "__Int16x8_t")) (Tunsupported "Vector __attribute__((neon_vector_type(8))) short"))
    (Dtypedef (Nglobal (Nid "__Int32x4_t")) (Tunsupported "Vector __attribute__((neon_vector_type(4))) int"))
    (Dtypedef (Nglobal (Nid "__Int64x2_t")) (Tunsupported "Vector __attribute__((neon_vector_type(2))) long"))
    (Dtypedef (Nglobal (Nid "__Uint8x16_t")) (Tunsupported "Vector __attribute__((neon_vector_type(16))) unsigned char"))
    (Dtypedef (Nglobal (Nid "__Uint16x8_t")) (Tunsupported "Vector __attribute__((neon_vector_type(8))) unsigned short"))
    (Dtypedef (Nglobal (Nid "__Uint32x4_t")) (Tunsupported "Vector __attribute__((neon_vector_type(4))) unsigned int"))
    (Dtypedef (Nglobal (Nid "__Uint64x2_t")) (Tunsupported "Vector __attribute__((neon_vector_type(2))) unsigned long"))
    (Dtypedef (Nglobal (Nid "__Float16x8_t")) (Tunsupported "Vector __attribute__((neon_vector_type(8))) __fp16"))
    (Dtypedef (Nglobal (Nid "__Float32x4_t")) (Tunsupported "Vector __attribute__((neon_vector_type(4))) float"))
    (Dtypedef (Nglobal (Nid "__Float64x2_t")) (Tunsupported "Vector __attribute__((neon_vector_type(2))) double"))
    (Dtypedef (Nglobal (Nid "__Poly8x16_t")) (Tunsupported "Vector __attribute__((neon_polyvector_type(16))) unsigned char"))
    (Dtypedef (Nglobal (Nid "__Poly16x8_t")) (Tunsupported "Vector __attribute__((neon_polyvector_type(8))) unsigned short"))
    (Dtypedef (Nglobal (Nid "__Poly64x2_t")) (Tunsupported "Vector __attribute__((neon_polyvector_type(2))) unsigned long"))
    (Dtypedef (Nglobal (Nid "__Bfloat16x8_t")) (Tunsupported "Vector __attribute__((neon_vector_type(8))) __bf16"))
    (Dtypedef (Nglobal (Nid "__Mfloat8x8_t")) (Tunsupported "Vector __attribute__((neon_vector_type(8))) __mfp8"))
    (Dtypedef (Nglobal (Nid "__Mfloat8x16_t")) (Tunsupported "Vector __attribute__((neon_vector_type(16))) __mfp8"))
    (Dtypedef (Nglobal (Nid "__SVInt8_t")) (Tarch None "__SVInt8_t"))
    (Dtypedef (Nglobal (Nid "__SVInt16_t")) (Tarch None "__SVInt16_t"))
    (Dtypedef (Nglobal (Nid "__SVInt32_t")) (Tarch None "__SVInt32_t"))
    (Dtypedef (Nglobal (Nid "__SVInt64_t")) (Tarch None "__SVInt64_t"))
    (Dtypedef (Nglobal (Nid "__SVUint8_t")) (Tarch None "__SVUint8_t"))
    (Dtypedef (Nglobal (Nid "__SVUint16_t")) (Tarch None "__SVUint16_t"))
    (Dtypedef (Nglobal (Nid "__SVUint32_t")) (Tarch None "__SVUint32_t"))
    (Dtypedef (Nglobal (Nid "__SVUint64_t")) (Tarch None "__SVUint64_t"))
    (Dtypedef (Nglobal (Nid "__SVFloat16_t")) (Tarch None "__SVFloat16_t"))
    (Dtypedef (Nglobal (Nid "__SVFloat32_t")) (Tarch None "__SVFloat32_t"))
    (Dtypedef (Nglobal (Nid "__SVFloat64_t")) (Tarch None "__SVFloat64_t"))
    (Dtypedef (Nglobal (Nid "__SVBfloat16_t")) (Tarch None "__SVBfloat16_t"))
    (Dtypedef (Nglobal (Nid "__SVMfloat8_t")) (Tarch None "__SVMfloat8_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint8x2_t")) (Tarch None "__clang_svint8x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint16x2_t")) (Tarch None "__clang_svint16x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint32x2_t")) (Tarch None "__clang_svint32x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint64x2_t")) (Tarch None "__clang_svint64x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint8x2_t")) (Tarch None "__clang_svuint8x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint16x2_t")) (Tarch None "__clang_svuint16x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint32x2_t")) (Tarch None "__clang_svuint32x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint64x2_t")) (Tarch None "__clang_svuint64x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svfloat16x2_t")) (Tarch None "__clang_svfloat16x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svfloat32x2_t")) (Tarch None "__clang_svfloat32x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svfloat64x2_t")) (Tarch None "__clang_svfloat64x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svbfloat16x2_t")) (Tarch None "__clang_svbfloat16x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svmfloat8x2_t")) (Tarch None "__clang_svmfloat8x2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint8x3_t")) (Tarch None "__clang_svint8x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint16x3_t")) (Tarch None "__clang_svint16x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint32x3_t")) (Tarch None "__clang_svint32x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint64x3_t")) (Tarch None "__clang_svint64x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint8x3_t")) (Tarch None "__clang_svuint8x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint16x3_t")) (Tarch None "__clang_svuint16x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint32x3_t")) (Tarch None "__clang_svuint32x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint64x3_t")) (Tarch None "__clang_svuint64x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svfloat16x3_t")) (Tarch None "__clang_svfloat16x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svfloat32x3_t")) (Tarch None "__clang_svfloat32x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svfloat64x3_t")) (Tarch None "__clang_svfloat64x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svbfloat16x3_t")) (Tarch None "__clang_svbfloat16x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svmfloat8x3_t")) (Tarch None "__clang_svmfloat8x3_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint8x4_t")) (Tarch None "__clang_svint8x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint16x4_t")) (Tarch None "__clang_svint16x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint32x4_t")) (Tarch None "__clang_svint32x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svint64x4_t")) (Tarch None "__clang_svint64x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint8x4_t")) (Tarch None "__clang_svuint8x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint16x4_t")) (Tarch None "__clang_svuint16x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint32x4_t")) (Tarch None "__clang_svuint32x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svuint64x4_t")) (Tarch None "__clang_svuint64x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svfloat16x4_t")) (Tarch None "__clang_svfloat16x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svfloat32x4_t")) (Tarch None "__clang_svfloat32x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svfloat64x4_t")) (Tarch None "__clang_svfloat64x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svbfloat16x4_t")) (Tarch None "__clang_svbfloat16x4_t"))
    (Dtypedef (Nglobal (Nid "__clang_svmfloat8x4_t")) (Tarch None "__clang_svmfloat8x4_t"))
    (Dtypedef (Nglobal (Nid "__SVBool_t")) (Tarch None "__SVBool_t"))
    (Dtypedef (Nglobal (Nid "__clang_svboolx2_t")) (Tarch None "__clang_svboolx2_t"))
    (Dtypedef (Nglobal (Nid "__clang_svboolx4_t")) (Tarch None "__clang_svboolx4_t"))
    (Dtypedef (Nglobal (Nid "__SVCount_t")) (Tarch None "__SVCount_t"))
    (Dtypedef (Nglobal (Nid "__mfp8")) (Tunsupported "Builtin __mfp8"))
    (Dtypedef (Nglobal (Nid "__builtin_ms_va_list")) (Tptr Tchar))
    (Dtypedef (Nglobal (Nid "__builtin_va_list")) (Tptr Tchar))
    (Dtypedef (Nglobal (Nid "ptrdiff_t")) Tlong)
    (Dtypedef (Nglobal (Nid "size_t")) Tulong)
    (Dtypedef (Nglobal (Nid "max_align_t")) (Tunsupported "Builtin long double"))
    (Dtypedef (Nglobal (Nid "nullptr_t")) Tnullptr)
    (Denum (Nscoped (Nglobal (Nid "std")) (Nid "byte")) Tuchar nil)
    (Dtypedef (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "true_type")) (Tnamed n1))
    (Dtypedef (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "false_type")) (Tnamed n2))
    (Dfunction n40
      (Build_Func t12
        (("__lhs", t12) :: ("__rhs", t12) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cintegral t12) t12
                    (Estatic_cast (Cnoop Tuchar) Tuchar
                      (Ecast (Cintegral Tuchar)
                        (Ebinop Bor
                          (Estatic_cast (Cintegral Tuint) Tuint
                            (Ecast Cl2r (Evar "__lhs" t12)))
                          (Estatic_cast (Cintegral Tuint) Tuint
                            (Ecast Cl2r (Evar "__rhs" t12))) Tuint))))) :: nil))))))
    (Dfunction n41
      (Build_Func t13
        (("__lhs", t13) :: ("__rhs", t12) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Eassign (Evar "__lhs" t13)
                    (Eoperator_call OOPipe n40 t14 (
                        (Ecast Cl2r (Evar "__lhs" t13)) ::
                        (Ecast Cl2r (Evar "__rhs" t12)) :: nil)) t12)) :: nil))))))
    (Dfunction n42
      (Build_Func t12
        (("__lhs", t12) :: ("__rhs", t12) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cintegral t12) t12
                    (Estatic_cast (Cnoop Tuchar) Tuchar
                      (Ecast (Cintegral Tuchar)
                        (Ebinop Band
                          (Estatic_cast (Cintegral Tuint) Tuint
                            (Ecast Cl2r (Evar "__lhs" t12)))
                          (Estatic_cast (Cintegral Tuint) Tuint
                            (Ecast Cl2r (Evar "__rhs" t12))) Tuint))))) :: nil))))))
    (Dfunction n43
      (Build_Func t13
        (("__lhs", t13) :: ("__rhs", t12) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Eassign (Evar "__lhs" t13)
                    (Eoperator_call OOAmp n42 t14 (
                        (Ecast Cl2r (Evar "__lhs" t13)) ::
                        (Ecast Cl2r (Evar "__rhs" t12)) :: nil)) t12)) :: nil))))))
    (Dfunction n44
      (Build_Func t12
        (("__lhs", t12) :: ("__rhs", t12) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cintegral t12) t12
                    (Estatic_cast (Cnoop Tuchar) Tuchar
                      (Ecast (Cintegral Tuchar)
                        (Ebinop Bxor
                          (Estatic_cast (Cintegral Tuint) Tuint
                            (Ecast Cl2r (Evar "__lhs" t12)))
                          (Estatic_cast (Cintegral Tuint) Tuint
                            (Ecast Cl2r (Evar "__rhs" t12))) Tuint))))) :: nil))))))
    (Dfunction n45
      (Build_Func t13
        (("__lhs", t13) :: ("__rhs", t12) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Eassign (Evar "__lhs" t13)
                    (Eoperator_call OOCaret n44 t14 (
                        (Ecast Cl2r (Evar "__lhs" t13)) ::
                        (Ecast Cl2r (Evar "__rhs" t12)) :: nil)) t12)) :: nil))))))
    (Dfunction n46
      (Build_Func t12
        (("__b", t12) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some (Impl
            (Sseq (
                (Sreturn_val
                  (Estatic_cast (Cintegral t12) t12
                    (Estatic_cast (Cnoop Tuchar) Tuchar
                      (Ecast (Cintegral Tuchar)
                        (Eunop Ubnot
                          (Estatic_cast (Cintegral Tuint) Tuint
                            (Ecast Cl2r (Evar "__b" t12))) Tuint))))) :: nil))))))
    (Dtypedef (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "nullptr_t")) Tnullptr)
    (Dtypedef (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "ptrdiff_t")) Tlong)
    (Dtypedef (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "size_t")) Tulong)
    (Dstruct n8
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "buf") t7 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "len") Tulong false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "cap") Tulong false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n8 Ndtor) false None
          Standard 24 8)))
    (Dtypedef (Nscoped n8 (Nid "value_type")) t1)
    (Dtypedef (Nscoped n8 (Nid "iterator")) t7)
    (Dtypedef (Nscoped n8 (Nid "const_iterator")) t8)
    (Dmethod n47 false
      (Build_Method t9 n8 QM (("i", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Esubscript
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n8))) (Field (field_name.Id "buf") false t7)))
                    (Ecast Cl2r (Evar "i" Tulong)) t1)) :: nil))))))
    (Dtypedef (Nglobal (Nid "int8_t")) Tschar)
    (Dtypedef (Nglobal (Nid "int16_t")) Tshort)
    (Dtypedef (Nglobal (Nid "int32_t")) Tint)
    (Dtypedef (Nglobal (Nid "int64_t")) Tlonglong)
    (Dtypedef (Nglobal (Nid "uint8_t")) Tuchar)
    (Dtypedef (Nglobal (Nid "uint16_t")) Tushort)
    (Dtypedef (Nglobal (Nid "uint32_t")) Tuint)
    (Dtypedef (Nglobal (Nid "uint64_t")) Tulonglong)
    (Dtypedef (Nglobal (Nid "int_least8_t")) Tschar)
    (Dtypedef (Nglobal (Nid "int_least16_t")) Tshort)
    (Dtypedef (Nglobal (Nid "int_least32_t")) Tint)
    (Dtypedef (Nglobal (Nid "int_least64_t")) Tlonglong)
    (Dtypedef (Nglobal (Nid "uint_least8_t")) Tuchar)
    (Dtypedef (Nglobal (Nid "uint_least16_t")) Tushort)
    (Dtypedef (Nglobal (Nid "uint_least32_t")) Tuint)
    (Dtypedef (Nglobal (Nid "uint_least64_t")) Tulonglong)
    (Dtypedef (Nglobal (Nid "int_fast8_t")) Tschar)
    (Dtypedef (Nglobal (Nid "int_fast16_t")) Tshort)
    (Dtypedef (Nglobal (Nid "int_fast32_t")) Tint)
    (Dtypedef (Nglobal (Nid "int_fast64_t")) Tlonglong)
    (Dtypedef (Nglobal (Nid "uint_fast8_t")) Tuchar)
    (Dtypedef (Nglobal (Nid "uint_fast16_t")) Tushort)
    (Dtypedef (Nglobal (Nid "uint_fast32_t")) Tuint)
    (Dtypedef (Nglobal (Nid "uint_fast64_t")) Tulonglong)
    (Dtypedef (Nglobal (Nid "__int8_t")) Tschar)
    (Dtypedef (Nglobal (Nid "__uint8_t")) Tuchar)
    (Dtypedef (Nglobal (Nid "__int16_t")) Tshort)
    (Dtypedef (Nglobal (Nid "__uint16_t")) Tushort)
    (Dtypedef (Nglobal (Nid "__int32_t")) Tint)
    (Dtypedef (Nglobal (Nid "__uint32_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__int64_t")) Tlonglong)
    (Dtypedef (Nglobal (Nid "__uint64_t")) Tulonglong)
    (Dtypedef (Nglobal (Nid "__darwin_intptr_t")) Tlong)
    (Dtypedef (Nglobal (Nid "__darwin_natural_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_ct_rune_t")) Tint)
    (Dunion n48
      (Some
        (Build_Union ((mkMember (field_name.Id "__mbstate8") t16 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "_mbstateL") Tlonglong false None
              (Build_LayoutInfo 0)) :: nil) (Nscoped n48 Ndtor) true None
          128 8)))
    (Dconstructor n49
      (Build_Ctor n48 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n50
      (Build_Ctor n48 (((localname.anon 0), t18) :: nil) CC_C Ar_Definite exception_spec.NoThrow (Some Defaulted)))
    (Dmethod n51 false
      (Build_Method t19 n48 QM (((localname.anon 0), t18) :: nil) CC_C Ar_Definite exception_spec.NoThrow (Some Defaulted)))
    (Dconstructor n52
      (Build_Ctor n48 (((localname.anon 0), t22) :: nil) CC_C Ar_Definite exception_spec.NoThrow (Some Defaulted)))
    (Dmethod n53 false
      (Build_Method t19 n48 QM (((localname.anon 0), t22) :: nil) CC_C Ar_Definite exception_spec.NoThrow (Some Defaulted)))
    (Ddestructor n54
      (Build_Dtor n48 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dtypedef (Nglobal (Nid "__darwin_mbstate_t")) (Tnamed n48))
    (Dtypedef (Nglobal (Nid "__darwin_ptrdiff_t")) Tlong)
    (Dtypedef (Nglobal (Nid "__darwin_size_t")) Tulong)
    (Dtypedef (Nglobal (Nid "__darwin_va_list")) (Tptr Tchar))
    (Dtypedef (Nglobal (Nid "__darwin_wchar_t")) Tint)
    (Dtypedef (Nglobal (Nid "__darwin_rune_t")) Tint)
    (Dtypedef (Nglobal (Nid "__darwin_wint_t")) Tint)
    (Dtypedef (Nglobal (Nid "__darwin_clock_t")) Tulong)
    (Dtypedef (Nglobal (Nid "__darwin_socklen_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_ssize_t")) Tlong)
    (Dtypedef (Nglobal (Nid "__darwin_time_t")) Tlong)
    (Dtypedef (Nglobal (Nid "__darwin_blkcnt_t")) Tlonglong)
    (Dtypedef (Nglobal (Nid "__darwin_blksize_t")) Tint)
    (Dtypedef (Nglobal (Nid "__darwin_dev_t")) Tint)
    (Dtypedef (Nglobal (Nid "__darwin_fsblkcnt_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_fsfilcnt_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_gid_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_id_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_ino64_t")) Tulonglong)
    (Dtypedef (Nglobal (Nid "__darwin_ino_t")) Tulonglong)
    (Dtypedef (Nglobal (Nid "__darwin_mach_port_name_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_mach_port_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_mode_t")) Tushort)
    (Dtypedef (Nglobal (Nid "__darwin_off_t")) Tlonglong)
    (Dtypedef (Nglobal (Nid "__darwin_pid_t")) Tint)
    (Dtypedef (Nglobal (Nid "__darwin_sigset_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_suseconds_t")) Tint)
    (Dtypedef (Nglobal (Nid "__darwin_uid_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_useconds_t")) Tuint)
    (Dtypedef (Nglobal (Nid "__darwin_uuid_t")) (Tarray Tuchar 16))
    (Dtypedef (Nglobal (Nid "__darwin_uuid_string_t")) (Tarray Tchar 37))
    (Dstruct n55
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__routine") t23 false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__arg") t10 false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "__next") t25 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n55 Ndtor) true None
          POD 24 8)))
    (Dconstructor n56
      (Build_Ctor n55 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n57
      (Build_Ctor n55 (((localname.anon 0), t27) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__routine"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t27) (Field (field_name.Id "__routine") false t23)))) ::
              (Build_Initializer (InitField (field_name.Id "__arg"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t27) (Field (field_name.Id "__arg") false t10)))) ::
              (Build_Initializer (InitField (field_name.Id "__next"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t27) (Field (field_name.Id "__next") false t25)))) :: nil),
            (Sseq (nil)))))))
    (Dmethod n58 false
      (Build_Method t28 n55 QM (((localname.anon 0), t27) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t30) (Field (field_name.Id "__routine") false t23))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t27) (Field (field_name.Id "__routine") false t23))) t23)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t30) (Field (field_name.Id "__arg") false t10))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t27) (Field (field_name.Id "__arg") false t10))) t10)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t30) (Field (field_name.Id "__next") false t25))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t27) (Field (field_name.Id "__next") false t25))) t25)) ::
                (Sreturn_val
                  (Ederef (Ethis t30) t29)) :: nil))))))
    (Dconstructor n59
      (Build_Ctor n55 (((localname.anon 0), t31) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__routine"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t26)) t31 (Evar (localname.anon 0) t31)) (Field (field_name.Id "__routine") false t23)))) ::
              (Build_Initializer (InitField (field_name.Id "__arg"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t26)) t31 (Evar (localname.anon 0) t31)) (Field (field_name.Id "__arg") false t10)))) ::
              (Build_Initializer (InitField (field_name.Id "__next"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t26)) t31 (Evar (localname.anon 0) t31)) (Field (field_name.Id "__next") false t25)))) :: nil),
            (Sseq (nil)))))))
    (Dmethod n60 false
      (Build_Method t28 n55 QM (((localname.anon 0), t31) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t30) (Field (field_name.Id "__routine") false t23))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t26)) t31 (Evar (localname.anon 0) t31)) (Field (field_name.Id "__routine") false t23))) t23)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t30) (Field (field_name.Id "__arg") false t10))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t26)) t31 (Evar (localname.anon 0) t31)) (Field (field_name.Id "__arg") false t10))) t10)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t30) (Field (field_name.Id "__next") false t25))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t26)) t31 (Evar (localname.anon 0) t31)) (Field (field_name.Id "__next") false t25))) t25)) ::
                (Sreturn_val
                  (Ederef (Ethis t30) t29)) :: nil))))))
    (Ddestructor n61
      (Build_Dtor n55 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct n62
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__sig") Tlong false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__opaque") t32 false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n62 Ndtor) true None
          POD 64 8)))
    (Dconstructor n63
      (Build_Ctor n62 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n64
      (Build_Ctor n62 (((localname.anon 0), t34) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t34) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false (Evar (localname.anon 0) t34) (Field (field_name.Id "__opaque") false t32))0 56
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Tref (Qconst t32)))
                      (Earrayloop_index 0 Tulong) (Qconst Tchar))) t32)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n65 false
      (Build_Method t35 n62 QM (((localname.anon 0), t34) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t41) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t34) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t41) (Field (field_name.Id "__opaque") false t32)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false (Evar (localname.anon 0) t34) (Field (field_name.Id "__opaque") false t32)))) :: (Eint 56%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t41) t40)) :: nil))))))
    (Dconstructor n66
      (Build_Ctor n62 (((localname.anon 0), t42) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t33)) t42 (Evar (localname.anon 0) t42)) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t33)) t42 (Evar (localname.anon 0) t42)) (Field (field_name.Id "__opaque") false t32))0 56
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Trv_ref t32))
                      (Earrayloop_index 0 Tulong) Tchar)) t32)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n67 false
      (Build_Method t35 n62 QM (((localname.anon 0), t42) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t41) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t33)) t42 (Evar (localname.anon 0) t42)) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t41) (Field (field_name.Id "__opaque") false t32)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false
                            (Estatic_cast (Cnoop (Trv_ref t33)) t42 (Evar (localname.anon 0) t42)) (Field (field_name.Id "__opaque") false t32)))) :: (Eint 56%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t41) t40)) :: nil))))))
    (Ddestructor n68
      (Build_Dtor n62 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct n69
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__sig") Tlong false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__opaque") t43 false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n69 Ndtor) true None
          POD 48 8)))
    (Dconstructor n70
      (Build_Ctor n69 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n71
      (Build_Ctor n69 (((localname.anon 0), t45) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t45) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false (Evar (localname.anon 0) t45) (Field (field_name.Id "__opaque") false t43))0 40
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Tref (Qconst t43)))
                      (Earrayloop_index 0 Tulong) (Qconst Tchar))) t43)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n72 false
      (Build_Method t46 n69 QM (((localname.anon 0), t45) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t50) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t45) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t50) (Field (field_name.Id "__opaque") false t43)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false (Evar (localname.anon 0) t45) (Field (field_name.Id "__opaque") false t43)))) :: (Eint 40%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t50) t49)) :: nil))))))
    (Dconstructor n73
      (Build_Ctor n69 (((localname.anon 0), t51) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t44)) t51 (Evar (localname.anon 0) t51)) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t44)) t51 (Evar (localname.anon 0) t51)) (Field (field_name.Id "__opaque") false t43))0 40
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Trv_ref t43))
                      (Earrayloop_index 0 Tulong) Tchar)) t43)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n74 false
      (Build_Method t46 n69 QM (((localname.anon 0), t51) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t50) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t44)) t51 (Evar (localname.anon 0) t51)) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t50) (Field (field_name.Id "__opaque") false t43)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false
                            (Estatic_cast (Cnoop (Trv_ref t44)) t51 (Evar (localname.anon 0) t51)) (Field (field_name.Id "__opaque") false t43)))) :: (Eint 40%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t50) t49)) :: nil))))))
    (Ddestructor n75
      (Build_Dtor n69 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct n76
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__sig") Tlong false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__opaque") t52 false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n76 Ndtor) true None
          POD 16 8)))
    (Dconstructor n77
      (Build_Ctor n76 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n78
      (Build_Ctor n76 (((localname.anon 0), t54) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t54) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false (Evar (localname.anon 0) t54) (Field (field_name.Id "__opaque") false t52))0 8
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Tref (Qconst t52)))
                      (Earrayloop_index 0 Tulong) (Qconst Tchar))) t52)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n79 false
      (Build_Method t55 n76 QM (((localname.anon 0), t54) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t59) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t54) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t59) (Field (field_name.Id "__opaque") false t52)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false (Evar (localname.anon 0) t54) (Field (field_name.Id "__opaque") false t52)))) :: (Eint 8%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t59) t58)) :: nil))))))
    (Dconstructor n80
      (Build_Ctor n76 (((localname.anon 0), t60) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t53)) t60 (Evar (localname.anon 0) t60)) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t53)) t60 (Evar (localname.anon 0) t60)) (Field (field_name.Id "__opaque") false t52))0 8
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Trv_ref t52))
                      (Earrayloop_index 0 Tulong) Tchar)) t52)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n81 false
      (Build_Method t55 n76 QM (((localname.anon 0), t60) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t59) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t53)) t60 (Evar (localname.anon 0) t60)) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t59) (Field (field_name.Id "__opaque") false t52)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false
                            (Estatic_cast (Cnoop (Trv_ref t53)) t60 (Evar (localname.anon 0) t60)) (Field (field_name.Id "__opaque") false t52)))) :: (Eint 8%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t59) t58)) :: nil))))))
    (Ddestructor n82
      (Build_Dtor n76 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct n83
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__sig") Tlong false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__opaque") t32 false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n83 Ndtor) true None
          POD 64 8)))
    (Dconstructor n84
      (Build_Ctor n83 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n85
      (Build_Ctor n83 (((localname.anon 0), t62) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t62) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false (Evar (localname.anon 0) t62) (Field (field_name.Id "__opaque") false t32))0 56
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Tref (Qconst t32)))
                      (Earrayloop_index 0 Tulong) (Qconst Tchar))) t32)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n86 false
      (Build_Method t63 n83 QM (((localname.anon 0), t62) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t65) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t62) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t65) (Field (field_name.Id "__opaque") false t32)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false (Evar (localname.anon 0) t62) (Field (field_name.Id "__opaque") false t32)))) :: (Eint 56%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t65) t64)) :: nil))))))
    (Dconstructor n87
      (Build_Ctor n83 (((localname.anon 0), t66) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t61)) t66 (Evar (localname.anon 0) t66)) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t61)) t66 (Evar (localname.anon 0) t66)) (Field (field_name.Id "__opaque") false t32))0 56
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Trv_ref t32))
                      (Earrayloop_index 0 Tulong) Tchar)) t32)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n88 false
      (Build_Method t63 n83 QM (((localname.anon 0), t66) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t65) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t61)) t66 (Evar (localname.anon 0) t66)) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t65) (Field (field_name.Id "__opaque") false t32)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false
                            (Estatic_cast (Cnoop (Trv_ref t61)) t66 (Evar (localname.anon 0) t66)) (Field (field_name.Id "__opaque") false t32)))) :: (Eint 56%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t65) t64)) :: nil))))))
    (Ddestructor n89
      (Build_Dtor n83 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct n90
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__sig") Tlong false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__opaque") t52 false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n90 Ndtor) true None
          POD 16 8)))
    (Dconstructor n91
      (Build_Ctor n90 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n92
      (Build_Ctor n90 (((localname.anon 0), t68) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t68) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false (Evar (localname.anon 0) t68) (Field (field_name.Id "__opaque") false t52))0 8
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Tref (Qconst t52)))
                      (Earrayloop_index 0 Tulong) (Qconst Tchar))) t52)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n93 false
      (Build_Method t69 n90 QM (((localname.anon 0), t68) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t71) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t68) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t71) (Field (field_name.Id "__opaque") false t52)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false (Evar (localname.anon 0) t68) (Field (field_name.Id "__opaque") false t52)))) :: (Eint 8%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t71) t70)) :: nil))))))
    (Dconstructor n94
      (Build_Ctor n90 (((localname.anon 0), t72) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t67)) t72 (Evar (localname.anon 0) t72)) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t67)) t72 (Evar (localname.anon 0) t72)) (Field (field_name.Id "__opaque") false t52))0 8
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Trv_ref t52))
                      (Earrayloop_index 0 Tulong) Tchar)) t52)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n95 false
      (Build_Method t69 n90 QM (((localname.anon 0), t72) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t71) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t67)) t72 (Evar (localname.anon 0) t72)) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t71) (Field (field_name.Id "__opaque") false t52)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false
                            (Estatic_cast (Cnoop (Trv_ref t67)) t72 (Evar (localname.anon 0) t72)) (Field (field_name.Id "__opaque") false t52)))) :: (Eint 8%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t71) t70)) :: nil))))))
    (Ddestructor n96
      (Build_Dtor n90 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct n97
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__sig") Tlong false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__opaque") t52 false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n97 Ndtor) true None
          POD 16 8)))
    (Dconstructor n98
      (Build_Ctor n97 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n99
      (Build_Ctor n97 (((localname.anon 0), t74) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t74) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false (Evar (localname.anon 0) t74) (Field (field_name.Id "__opaque") false t52))0 8
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Tref (Qconst t52)))
                      (Earrayloop_index 0 Tulong) (Qconst Tchar))) t52)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n100 false
      (Build_Method t75 n97 QM (((localname.anon 0), t74) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t77) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t74) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t77) (Field (field_name.Id "__opaque") false t52)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false (Evar (localname.anon 0) t74) (Field (field_name.Id "__opaque") false t52)))) :: (Eint 8%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t77) t76)) :: nil))))))
    (Dconstructor n101
      (Build_Ctor n97 (((localname.anon 0), t78) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t73)) t78 (Evar (localname.anon 0) t78)) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t73)) t78 (Evar (localname.anon 0) t78)) (Field (field_name.Id "__opaque") false t52))0 8
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Trv_ref t52))
                      (Earrayloop_index 0 Tulong) Tchar)) t52)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n102 false
      (Build_Method t75 n97 QM (((localname.anon 0), t78) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t77) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t73)) t78 (Evar (localname.anon 0) t78)) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t77) (Field (field_name.Id "__opaque") false t52)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false
                            (Estatic_cast (Cnoop (Trv_ref t73)) t78 (Evar (localname.anon 0) t78)) (Field (field_name.Id "__opaque") false t52)))) :: (Eint 8%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t77) t76)) :: nil))))))
    (Ddestructor n103
      (Build_Dtor n97 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct n104
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__sig") Tlong false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__opaque") t79 false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n104 Ndtor) true None
          POD 200 8)))
    (Dconstructor n105
      (Build_Ctor n104 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n106
      (Build_Ctor n104 (((localname.anon 0), t81) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t81) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false (Evar (localname.anon 0) t81) (Field (field_name.Id "__opaque") false t79))0 192
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Tref (Qconst t79)))
                      (Earrayloop_index 0 Tulong) (Qconst Tchar))) t79)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n107 false
      (Build_Method t82 n104 QM (((localname.anon 0), t81) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t86) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t81) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t86) (Field (field_name.Id "__opaque") false t79)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false (Evar (localname.anon 0) t81) (Field (field_name.Id "__opaque") false t79)))) :: (Eint 192%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t86) t85)) :: nil))))))
    (Dconstructor n108
      (Build_Ctor n104 (((localname.anon 0), t87) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t80)) t87 (Evar (localname.anon 0) t87)) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t80)) t87 (Evar (localname.anon 0) t87)) (Field (field_name.Id "__opaque") false t79))0 192
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Trv_ref t79))
                      (Earrayloop_index 0 Tulong) Tchar)) t79)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n109 false
      (Build_Method t82 n104 QM (((localname.anon 0), t87) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t86) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t80)) t87 (Evar (localname.anon 0) t87)) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t86) (Field (field_name.Id "__opaque") false t79)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false
                            (Estatic_cast (Cnoop (Trv_ref t80)) t87 (Evar (localname.anon 0) t87)) (Field (field_name.Id "__opaque") false t79)))) :: (Eint 192%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t86) t85)) :: nil))))))
    (Ddestructor n110
      (Build_Dtor n104 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct n111
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__sig") Tlong false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__opaque") t88 false None
              (Build_LayoutInfo 64)) :: nil) (nil) (nil) (Nscoped n111 Ndtor) true None
          POD 24 8)))
    (Dconstructor n112
      (Build_Ctor n111 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n113
      (Build_Ctor n111 (((localname.anon 0), t90) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t90) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false (Evar (localname.anon 0) t90) (Field (field_name.Id "__opaque") false t88))0 16
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Tref (Qconst t88)))
                      (Earrayloop_index 0 Tulong) (Qconst Tchar))) t88)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n114 false
      (Build_Method t91 n111 QM (((localname.anon 0), t90) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t95) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t90) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t95) (Field (field_name.Id "__opaque") false t88)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false (Evar (localname.anon 0) t90) (Field (field_name.Id "__opaque") false t88)))) :: (Eint 16%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t95) t94)) :: nil))))))
    (Dconstructor n115
      (Build_Ctor n111 (((localname.anon 0), t96) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t89)) t96 (Evar (localname.anon 0) t96)) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t89)) t96 (Evar (localname.anon 0) t96)) (Field (field_name.Id "__opaque") false t88))0 16
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Trv_ref t88))
                      (Earrayloop_index 0 Tulong) Tchar)) t88)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n116 false
      (Build_Method t91 n111 QM (((localname.anon 0), t96) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t95) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t89)) t96 (Evar (localname.anon 0) t96)) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t95) (Field (field_name.Id "__opaque") false t88)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false
                            (Estatic_cast (Cnoop (Trv_ref t89)) t96 (Evar (localname.anon 0) t96)) (Field (field_name.Id "__opaque") false t88)))) :: (Eint 16%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t95) t94)) :: nil))))))
    (Ddestructor n117
      (Build_Dtor n111 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dstruct n118
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "__sig") Tlong false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "__cleanup_stack") t25 false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "__opaque") t97 false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n118 Ndtor) true None
          POD 8192 8)))
    (Dconstructor n119
      (Build_Ctor n118 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n120
      (Build_Ctor n118 (((localname.anon 0), t99) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t99) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__cleanup_stack"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t99) (Field (field_name.Id "__cleanup_stack") false t25)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false (Evar (localname.anon 0) t99) (Field (field_name.Id "__opaque") false t97))0 8176
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Tref (Qconst t97)))
                      (Earrayloop_index 0 Tulong) (Qconst Tchar))) t97)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n121 false
      (Build_Method t100 n118 QM (((localname.anon 0), t99) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t104) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t99) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t104) (Field (field_name.Id "__cleanup_stack") false t25))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t99) (Field (field_name.Id "__cleanup_stack") false t25))) t25)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t104) (Field (field_name.Id "__opaque") false t97)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false (Evar (localname.anon 0) t99) (Field (field_name.Id "__opaque") false t97)))) :: (Eint 8176%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t104) t103)) :: nil))))))
    (Dconstructor n122
      (Build_Ctor n118 (((localname.anon 0), t105) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "__sig"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t98)) t105 (Evar (localname.anon 0) t105)) (Field (field_name.Id "__sig") false Tlong)))) ::
              (Build_Initializer (InitField (field_name.Id "__cleanup_stack"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t98)) t105 (Evar (localname.anon 0) t105)) (Field (field_name.Id "__cleanup_stack") false t25)))) ::
              (Build_Initializer (InitField (field_name.Id "__opaque"))
                (Earrayloop_init 0
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t98)) t105 (Evar (localname.anon 0) t105)) (Field (field_name.Id "__opaque") false t97))0 8176
                  (Ecast Cl2r
                    (Esubscript
                      (Eopaque_ref 0(Trv_ref t97))
                      (Earrayloop_index 0 Tulong) Tchar)) t97)) :: nil),
            (Sseq (nil)))))))
    (Dmethod n123 false
      (Build_Method t100 n118 QM (((localname.anon 0), t105) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t104) (Field (field_name.Id "__sig") false Tlong))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t98)) t105 (Evar (localname.anon 0) t105)) (Field (field_name.Id "__sig") false Tlong))) Tlong)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t104) (Field (field_name.Id "__cleanup_stack") false t25))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t98)) t105 (Evar (localname.anon 0) t105)) (Field (field_name.Id "__cleanup_stack") false t25))) t25)) ::
                (Sexpr
                  (Ecall (Ebuiltin n38 t36)
                    (
                      (Ecast (Cbitcast t10)
                        (Eaddrof
                          (Emember true (Ethis t104) (Field (field_name.Id "__opaque") false t97)))) ::
                      (Ecast (Cbitcast t11)
                        (Eaddrof
                          (Emember false
                            (Estatic_cast (Cnoop (Trv_ref t98)) t105 (Evar (localname.anon 0) t105)) (Field (field_name.Id "__opaque") false t97)))) :: (Eint 8176%Z Tulong) :: nil))) ::
                (Sreturn_val
                  (Ederef (Ethis t104) t103)) :: nil))))))
    (Ddestructor n124
      (Build_Dtor n118 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dtypedef (Nglobal (Nid "__darwin_pthread_attr_t")) (Tnamed n62))
    (Dtypedef (Nglobal (Nid "__darwin_pthread_cond_t")) (Tnamed n69))
    (Dtypedef (Nglobal (Nid "__darwin_pthread_condattr_t")) (Tnamed n76))
    (Dtypedef (Nglobal (Nid "__darwin_pthread_key_t")) Tulong)
    (Dtypedef (Nglobal (Nid "__darwin_pthread_mutex_t")) (Tnamed n83))
    (Dtypedef (Nglobal (Nid "__darwin_pthread_mutexattr_t")) (Tnamed n90))
    (Dtypedef (Nglobal (Nid "__darwin_pthread_once_t")) (Tnamed n97))
    (Dtypedef (Nglobal (Nid "__darwin_pthread_rwlock_t")) (Tnamed n104))
    (Dtypedef (Nglobal (Nid "__darwin_pthread_rwlockattr_t")) (Tnamed n111))
    (Dtypedef (Nglobal (Nid "__darwin_pthread_t")) (Tptr (Tnamed n118)))
    (Dtypedef (Nglobal (Nid "intptr_t")) Tlong)
    (Dtypedef (Nglobal (Nid "uintptr_t")) Tulong)
    (Dtypedef (Nglobal (Nid "intmax_t")) Tlong)
    (Dtypedef (Nglobal (Nid "uintmax_t")) Tulong)
    (Dstruct n6
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "prev") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "next") Tint false None
              (Build_LayoutInfo 32)) :: nil) (nil) (nil) (Nscoped n6 Ndtor) true None
          POD 8 4)))
    (Dconstructor n125
      (Build_Ctor n6 nil CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided (nil,
            (Sseq (nil)))))))
    (Dconstructor n126
      (Build_Ctor n6 (((localname.anon 0), t107) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "prev"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t107) (Field (field_name.Id "prev") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "next"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t107) (Field (field_name.Id "next") false Tint)))) :: nil),
            (Sseq (nil)))))))
    (Dmethod n127 false
      (Build_Method t108 n6 QM (((localname.anon 0), t107) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t109) (Field (field_name.Id "prev") false Tint))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t107) (Field (field_name.Id "prev") false Tint))) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t109) (Field (field_name.Id "next") false Tint))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t107) (Field (field_name.Id "next") false Tint))) Tint)) ::
                (Sreturn_val
                  (Ederef (Ethis t109) t1)) :: nil))))))
    (Dconstructor n128
      (Build_Ctor n6 (((localname.anon 0), t110) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "prev"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t106)) t110 (Evar (localname.anon 0) t110)) (Field (field_name.Id "prev") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "next"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t106)) t110 (Evar (localname.anon 0) t110)) (Field (field_name.Id "next") false Tint)))) :: nil),
            (Sseq (nil)))))))
    (Dmethod n129 false
      (Build_Method t108 n6 QM (((localname.anon 0), t110) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t109) (Field (field_name.Id "prev") false Tint))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t106)) t110 (Evar (localname.anon 0) t110)) (Field (field_name.Id "prev") false Tint))) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t109) (Field (field_name.Id "next") false Tint))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t106)) t110 (Evar (localname.anon 0) t110)) (Field (field_name.Id "next") false Tint))) Tint)) ::
                (Sreturn_val
                  (Ederef (Ethis t109) t1)) :: nil))))))
    (Ddestructor n130
      (Build_Dtor n6 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dtypedef (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Links")) (Tnamed n8))
    (Dstruct n131
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "first") Tint false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "last") Tint false None
              (Build_LayoutInfo 32)) ::
            (mkMember (field_name.Id "unassigned") Tint false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "bumped") Tlonglong false None
              (Build_LayoutInfo 128)) :: nil) (nil) (nil) (Nscoped n131 Ndtor) true None
          Standard 24 8)))
    (Dconstructor n132
      (Build_Ctor n131 nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined ((
              (Build_Initializer (InitField (field_name.Id "first")) (Eint 0%Z Tint)) ::
              (Build_Initializer (InitField (field_name.Id "last")) (Eint 0%Z Tint)) ::
              (Build_Initializer (InitField (field_name.Id "unassigned")) (Eint 0%Z Tint)) ::
              (Build_Initializer (InitField (field_name.Id "bumped"))
                (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint))) :: nil),
            (Sseq (nil)))))))
    (Dmethod n133 false
      (Build_Method Tvoid n131 QM (("links", t111) :: ("idx", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "l" t108
                      (Some
                        (Eoperator_member_call OOSubscript n47 Direct
                          (Tfunction type CC_C Ar_Definite t9 (Tulong :: nil)) ((Evar "links" t111) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) :: nil)) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r
                      (Emember false (Evar "l" t108) (Field (field_name.Id "prev") false Tint))))
                  (Sexpr
                    (Eassign
                      (Emember false
                        (Eoperator_member_call OOSubscript n47 Direct
                          (Tfunction type CC_C Ar_Definite t9 (Tulong :: nil)) ((Evar "links" t111) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r
                                (Emember false (Evar "l" t108) (Field (field_name.Id "prev") false Tint)))) :: nil)) (Field (field_name.Id "next") false Tint))
                      (Ecast Cl2r
                        (Emember false (Evar "l" t108) (Field (field_name.Id "next") false Tint))) Tint))
                  (Sexpr
                    (Eassign
                      (Emember true (Ethis t116) (Field (field_name.Id "first") false Tint))
                      (Ecast Cl2r
                        (Emember false (Evar "l" t108) (Field (field_name.Id "next") false Tint))) Tint))) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r
                      (Emember false (Evar "l" t108) (Field (field_name.Id "next") false Tint))))
                  (Sexpr
                    (Eassign
                      (Emember false
                        (Eoperator_member_call OOSubscript n47 Direct
                          (Tfunction type CC_C Ar_Definite t9 (Tulong :: nil)) ((Evar "links" t111) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r
                                (Emember false (Evar "l" t108) (Field (field_name.Id "next") false Tint)))) :: nil)) (Field (field_name.Id "prev") false Tint))
                      (Ecast Cl2r
                        (Emember false (Evar "l" t108) (Field (field_name.Id "prev") false Tint))) Tint))
                  (Sexpr
                    (Eassign
                      (Emember true (Ethis t116) (Field (field_name.Id "last") false Tint))
                      (Ecast Cl2r
                        (Emember false (Evar "l" t108) (Field (field_name.Id "prev") false Tint))) Tint))) :: nil))))))
    (Dmethod n134 false
      (Build_Method Tvoid n131 QM (("links", t111) :: ("idx", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "l" t108
                      (Some
                        (Eoperator_member_call OOSubscript n47 Direct
                          (Tfunction type CC_C Ar_Definite t9 (Tulong :: nil)) ((Evar "links" t111) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) :: nil)) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r
                      (Eassign
                        (Emember false (Evar "l" t108) (Field (field_name.Id "prev") false Tint))
                        (Ecast Cl2r
                          (Emember true (Ethis t116) (Field (field_name.Id "last") false Tint))) Tint)))
                  (Sexpr
                    (Eassign
                      (Emember false
                        (Eoperator_member_call OOSubscript n47 Direct
                          (Tfunction type CC_C Ar_Definite t9 (Tulong :: nil)) ((Evar "links" t111) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r
                                (Emember true (Ethis t116) (Field (field_name.Id "last") false Tint)))) :: nil)) (Field (field_name.Id "next") false Tint))
                      (Ecast Cl2r (Evar "idx" Tint)) Tint))
                  (Sexpr
                    (Eassign
                      (Emember true (Ethis t116) (Field (field_name.Id "first") false Tint))
                      (Ecast Cl2r (Evar "idx" Tint)) Tint))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t116) (Field (field_name.Id "last") false Tint))
                    (Ecast Cl2r (Evar "idx" Tint)) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "l" t108) (Field (field_name.Id "next") false Tint)) (Eint 0%Z Tint) Tint)) :: nil))))))
    (Dmethod n135 false
      (Build_Method Tvoid n131 QM (("links", t111) :: ("idx", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "l" t108
                      (Some
                        (Eoperator_member_call OOSubscript n47 Direct
                          (Tfunction type CC_C Ar_Definite t9 (Tulong :: nil)) ((Evar "links" t111) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) :: nil)) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r
                      (Eassign
                        (Emember false (Evar "l" t108) (Field (field_name.Id "next") false Tint))
                        (Ecast Cl2r
                          (Emember true (Ethis t116) (Field (field_name.Id "first") false Tint))) Tint)))
                  (Sexpr
                    (Eassign
                      (Emember false
                        (Eoperator_member_call OOSubscript n47 Direct
                          (Tfunction type CC_C Ar_Definite t9 (Tulong :: nil)) ((Evar "links" t111) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r
                                (Emember true (Ethis t116) (Field (field_name.Id "first") false Tint)))) :: nil)) (Field (field_name.Id "prev") false Tint))
                      (Ecast Cl2r (Evar "idx" Tint)) Tint))
                  (Sexpr
                    (Eassign
                      (Emember true (Ethis t116) (Field (field_name.Id "last") false Tint))
                      (Ecast Cl2r (Evar "idx" Tint)) Tint))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t116) (Field (field_name.Id "first") false Tint))
                    (Ecast Cl2r (Evar "idx" Tint)) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "l" t108) (Field (field_name.Id "prev") false Tint)) (Eint 0%Z Tint) Tint)) :: nil))))))
    (Dmethod n136 false
      (Build_Method Tvoid n131 QM (("links", t111) :: ("idx", Tint) :: ("other_idx", Tint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Eunop Unot
                    (Ecast Cint2bool
                      (Ecast Cl2r
                        (Emember true (Ethis t116) (Field (field_name.Id "first") false Tint)))) Tbool)
                  (Sseq (
                      (Sexpr
                        (Emember_call true
                          (inl (n134, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid (t111 :: Tint :: nil)))) (Ethis t116) ((Evar "links" t111) ::
                            (Ecast Cl2r (Evar "idx" Tint)) :: nil))) :: Sreturn_void :: nil)) Sskip) ::
                (Sdecl (
                    (Dvar "l" t108
                      (Some
                        (Eoperator_member_call OOSubscript n47 Direct
                          (Tfunction type CC_C Ar_Definite t9 (Tulong :: nil)) ((Evar "links" t111) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r (Evar "idx" Tint))) :: nil)))) :: nil)) ::
                (Sdecl (
                    (Dvar "k" t108
                      (Some
                        (Eoperator_member_call OOSubscript n47 Direct
                          (Tfunction type CC_C Ar_Definite t9 (Tulong :: nil)) ((Evar "links" t111) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r (Evar "other_idx" Tint))) :: nil)))) :: nil)) ::
                (Sif None None
                  (Ecast Cint2bool
                    (Ecast Cl2r
                      (Eassign
                        (Emember false (Evar "l" t108) (Field (field_name.Id "prev") false Tint))
                        (Ecast Cl2r
                          (Emember false (Evar "k" t108) (Field (field_name.Id "prev") false Tint))) Tint)))
                  (Sexpr
                    (Eassign
                      (Emember false
                        (Eoperator_member_call OOSubscript n47 Direct
                          (Tfunction type CC_C Ar_Definite t9 (Tulong :: nil)) ((Evar "links" t111) ::
                            (Ecast (Cintegral Tulong)
                              (Ecast Cl2r
                                (Emember false (Evar "l" t108) (Field (field_name.Id "prev") false Tint)))) :: nil)) (Field (field_name.Id "next") false Tint))
                      (Ecast Cl2r (Evar "idx" Tint)) Tint))
                  (Sexpr
                    (Eassign
                      (Emember true (Ethis t116) (Field (field_name.Id "first") false Tint))
                      (Ecast Cl2r (Evar "idx" Tint)) Tint))) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "k" t108) (Field (field_name.Id "prev") false Tint))
                    (Ecast Cl2r (Evar "idx" Tint)) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember false (Evar "l" t108) (Field (field_name.Id "next") false Tint))
                    (Ecast Cl2r (Evar "other_idx" Tint)) Tint)) :: nil))))))
    (Dconstructor n137
      (Build_Ctor n131 (((localname.anon 0), t113) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "first"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t113) (Field (field_name.Id "first") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "last"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t113) (Field (field_name.Id "last") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "unassigned"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t113) (Field (field_name.Id "unassigned") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "bumped"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t113) (Field (field_name.Id "bumped") false Tlonglong)))) :: nil),
            (Sseq (nil)))))))
    (Dmethod n138 false
      (Build_Method t114 n131 QM (((localname.anon 0), t113) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t116) (Field (field_name.Id "first") false Tint))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t113) (Field (field_name.Id "first") false Tint))) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t116) (Field (field_name.Id "last") false Tint))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t113) (Field (field_name.Id "last") false Tint))) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t116) (Field (field_name.Id "unassigned") false Tint))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t113) (Field (field_name.Id "unassigned") false Tint))) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t116) (Field (field_name.Id "bumped") false Tlonglong))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t113) (Field (field_name.Id "bumped") false Tlonglong))) Tlonglong)) ::
                (Sreturn_val
                  (Ederef (Ethis t116) t115)) :: nil))))))
    (Dconstructor n139
      (Build_Ctor n131 (((localname.anon 0), t117) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "first"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t112)) t117 (Evar (localname.anon 0) t117)) (Field (field_name.Id "first") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "last"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t112)) t117 (Evar (localname.anon 0) t117)) (Field (field_name.Id "last") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "unassigned"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t112)) t117 (Evar (localname.anon 0) t117)) (Field (field_name.Id "unassigned") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "bumped"))
                (Ecast Cl2r
                  (Emember false
                    (Estatic_cast (Cnoop (Trv_ref t112)) t117 (Evar (localname.anon 0) t117)) (Field (field_name.Id "bumped") false Tlonglong)))) :: nil),
            (Sseq (nil)))))))
    (Dmethod n140 false
      (Build_Method t114 n131 QM (((localname.anon 0), t117) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t116) (Field (field_name.Id "first") false Tint))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t112)) t117 (Evar (localname.anon 0) t117)) (Field (field_name.Id "first") false Tint))) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t116) (Field (field_name.Id "last") false Tint))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t112)) t117 (Evar (localname.anon 0) t117)) (Field (field_name.Id "last") false Tint))) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t116) (Field (field_name.Id "unassigned") false Tint))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t112)) t117 (Evar (localname.anon 0) t117)) (Field (field_name.Id "unassigned") false Tint))) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t116) (Field (field_name.Id "bumped") false Tlonglong))
                    (Ecast Cl2r
                      (Emember false
                        (Estatic_cast (Cnoop (Trv_ref t112)) t117 (Evar (localname.anon 0) t117)) (Field (field_name.Id "bumped") false Tlonglong))) Tlonglong)) ::
                (Sreturn_val
                  (Ederef (Ethis t116) t115)) :: nil))))))
    (Ddestructor n141
      (Build_Dtor n131 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dfunction n142
      (Build_Func Tint
        (("values", t118) :: ("links", t119) :: ("cursor", Tint) :: ("max_var", Tint) :: ("searched", t120) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some (Impl
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Swhile None
                  (Ecast Cint2bool
                    (Ecast Cl2r
                      (Esubscript
                        (Ecast Cl2r (Evar "values" t118))
                        (Ecast Cl2r (Evar "cursor" Tint)) (Qconst Tschar))))
                  (Sseq (
                      (Sexpr
                        (Eassign (Evar "cursor" Tint)
                          (Ecast Cl2r
                            (Emember false
                              (Esubscript
                                (Ecast Cl2r (Evar "links" t119))
                                (Ecast Cl2r (Evar "cursor" Tint)) (Qconst t106)) (Field (field_name.Id "prev") false Tint))) Tint)) ::
                      (Sexpr
                        (Epreinc (Evar "searched" t120) Tlonglong)) ::
                      (Sexpr
                        (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) :: nil))) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "cursor" Tint))) :: nil))))))
    (Dusing_namespace (Nglobal (Nid "std")) (Nscoped (Nglobal (Nid "std")) (Nid "__1")))
    (Dusing_namespace (Nglobal (Nid "std")) (Nscoped (Nglobal (Nid "std")) (Nid "__1")))
    (Dusing_namespace (Nglobal (Nid "std")) (Nscoped (Nglobal (Nid "std")) (Nid "__1")))
    (Dusing_namespace (Nglobal (Nid "std")) (Nscoped (Nglobal (Nid "std")) (Nid "__1")))
    (Dusing_namespace (Nglobal (Nid "std")) (Nscoped (Nglobal (Nid "std")) (Nid "__1")))
    (Dusing_namespace (Nglobal (Nid "std")) (Nscoped (Nglobal (Nid "std")) (Nid "__1")))
    (Dusing_namespace (Nglobal (Nid "std")) (Nscoped (Nglobal (Nid "std")) (Nid "__1")))
    (Dusing_namespace (Nglobal (Nid "std")) (Nscoped (Nglobal (Nid "std")) (Nid "__1")))
    (Dusing_namespace (Nglobal (Nid "std")) (Nscoped (Nglobal (Nid "std")) (Nid "__1"))).
