Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Import skylabs.lang.cpp.parser.

#[local] Definition t1 : type := (Tptr Tvoid).
#[local] Definition t9 : type := (Tptr Tint).
#[local] Definition n324 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tint) :: nil)).
#[local] Definition t28 : type := (Tnamed n324).
#[local] Definition n352 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype Tlonglong) :: nil)).
#[local] Definition t56 : type := (Tnamed n352).
#[local] Definition n392 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "allocator")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Level")))) :: nil)).
#[local] Definition t96 : type := (Tnamed n392).
#[local] Definition n419 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t124 : type := (Tnamed n419).
#[local] Definition n431 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tint) :: (Atype t28) :: nil)).
#[local] Definition t139 : type := (Tnamed n431).
#[local] Definition t140 : type := (Tptr t139).
#[local] Definition n651 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype Tlonglong) :: (Atype t56) :: nil)).
#[local] Definition t395 : type := (Tnamed n651).
#[local] Definition n661 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Var")).
#[local] Definition n685 : name := (Ninst (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Vec")) ((Atype (Tnamed (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")))) :: nil)).
#[local] Definition t435 : type := (Tnamed n685).
#[local] Definition t436 : type := (Tptr t435).
#[local] Definition n691 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Level")).
#[local] Definition t442 : type := (Tnamed n691).
#[local] Definition t474 : type := (Tptr (Qconst t124)).
#[local] Definition t1963 : type := (Tptr Tint).
#[local] Definition t1982 : type := (Tptr (Qconst Tint)).
#[local] Definition t2245 : type := (Tref (Qconst Tlonglong)).
#[local] Definition n7650 : name := (Ninst (Nscoped (Nscoped (Nglobal (Nid "std")) (Nid "__1")) (Nid "vector")) ((Atype t442) :: (Atype t96) :: nil)).
#[local] Definition n11232 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition n11278 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Watch")).
#[local] Definition t3672 : type := (Tnamed n11278).
#[local] Definition t3673 : type := (Tref (Qconst t3672)).
#[local] Definition t3678 : type := (Tptr t3672).
#[local] Definition t3679 : type := (Tptr (Qconst t3672)).
#[local] Definition n12112 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Options")).
#[local] Definition n12302 : name := (Nscoped (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")) (Nfunction function_qualifiers.N "activating_all_new_imported_literals" nil)).
#[local] Definition n12319 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t4005 : type := (Tnamed n12319).
#[local] Definition t4006 : type := (Tptr t4005).
#[local] Definition t4023 : type := (Tref t435).
#[local] Definition t18162 : type :=
(Tfunction type CC_C Ar_Definite t1 (Tulong :: nil)).
#[local] Definition t18360 : type :=
(Tfunction type CC_C Ar_Definite Tvoid nil).
#[local] Definition n41480 : name := (Nscoped n431 (Nrecord_by_field "__cap_")).
#[local] Definition t21845 : type := (Tnamed n41480).
#[local] Definition n41495 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition n41513 : name := (Nscoped n431 (Nfunction function_qualifiers.Nc "empty" nil)).
#[local] Definition n41515 : name := (Nscoped n431 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n41831 : name := (Nscoped n651 (Nfunction function_qualifiers.N "push_back" (t2245 :: nil))).
#[local] Definition n43404 : name := (Nscoped n7650 (Nop function_qualifiers.N OOSubscript (Tulong :: nil))).
#[local] Definition n55379 : name := (Nscoped n419 (Nfunction function_qualifiers.Nc "get_flag" (Tuint :: nil))).
#[local] Definition n55397 : name := (Nscoped n419 (Nfunction function_qualifiers.Nc "garbage" nil)).
#[local] Definition n55398 : name := (Nscoped n419 (Nid "GARBAGE_BIT")).
#[local] Definition n55436 : name := (Nscoped n419 (Nfunction function_qualifiers.N "begin" nil)).
#[local] Definition n55437 : name := (Nscoped n419 (Nfunction function_qualifiers.N "end" nil)).
#[local] Definition t31510 : type :=
(Tfunction type CC_C Ar_Definite (Tref Tint) (Tulong :: nil)).
#[local] Definition n55560 : name := (Nscoped n685 (Nfunction function_qualifiers.N "grow" (Tulong :: nil))).
#[local] Definition t31525 : type := (Tnamed n11278).
#[local] Definition t31526 : type := (Tref (Qconst t31525)).
#[local] Definition t31527 : type := (Tref t31525).
#[local] Definition t31528 : type :=
(Tfunction type CC_C Ar_Definite t31527 (t31526 :: nil)).
#[local] Definition n55561 : name := (Nscoped n11278 (Nop function_qualifiers.N OOEqual (t31526 :: nil))).
#[local] Definition n55563 : name := (Nscoped n685 (Nfunction function_qualifiers.Nc "size" nil)).
#[local] Definition n55566 : name := (Nscoped n685 (Nfunction function_qualifiers.N "begin" nil)).
#[local] Definition n55567 : name := (Nscoped n685 (Nfunction function_qualifiers.N "end" nil)).
#[local] Definition n55568 : name := (Nscoped n685 (Nfunction function_qualifiers.N "push_back" (t3673 :: nil))).
#[local] Definition n55569 : name := (Nscoped n685 (Nfunction function_qualifiers.N "resize" (Tulong :: nil))).
#[local] Definition t32157 : type := (Tnamed n12112).
#[local] Definition n56545 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Stats")).
#[local] Definition t32275 : type := (Tnamed n56545).
#[local] Definition t32304 : type := (Tnamed n661).
#[local] Definition t32306 : type := (Tref t32304).
#[local] Definition n56647 : name := (Nscoped n11278 (Nctor (Tint :: t4006 :: nil))).
#[local] Definition n56649 : name := (Nscoped n11278 (Nctor nil)).
#[local] Definition n56650 : name := (Nscoped n11278 (Nfunction function_qualifiers.Nc "binary" nil)).
#[local] Definition n56651 : name := (Nscoped n11278 (Nctor (t31526 :: nil))).
#[local] Definition t32370 : type := (Tptr t3672).
#[local] Definition t32371 : type := (Trv_ref t31525).
#[local] Definition n56653 : name := (Nscoped n11278 (Nop function_qualifiers.N OOEqual (t32371 :: nil))).
#[local] Definition n56654 : name := (Nscoped n11278 Ndtor).
#[local] Definition n56663 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition t32383 : type := (Tnamed n56663).
#[local] Definition t32384 : type := (Tptr t32383).
#[local] Definition n56665 : name := (Nscoped n56663 (Nid "Mode")).
#[local] Definition t32387 : type := (Tenum n56665).
#[local] Definition n56669 : name := (Nscoped n56663 (Nfunction function_qualifiers.Nc "require_mode" (t32387 :: nil))).
#[local] Definition n56680 : name := (Nscoped n56663 (Nfunction function_qualifiers.Nc "unit_id" (Tint :: nil))).
#[local] Definition n56682 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "var" (Tint :: nil))).
#[local] Definition n56695 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "watches" (Tint :: nil))).
#[local] Definition n56712 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "watch_literal" (Tint :: Tint :: t4006 :: nil))).
#[local] Definition n56717 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "cache_lines" (Tulong :: nil))).
#[local] Definition n56718 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "cache_lines" (Tulong :: Tulong :: nil))).
#[local] Definition n56736 : name := (Nscoped n56663 (Nfunction function_qualifiers.Nc "val" (Tint :: nil))).
#[local] Definition n56749 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "assignment_level" (Tint :: t4006 :: nil))).
#[local] Definition n56750 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "build_chain_for_units" (Tint :: t4006 :: Tbool :: nil))).
#[local] Definition n56752 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "search_assign" (Tint :: t4006 :: nil))).
#[local] Definition n56759 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "propagate" nil)).
#[local] Open Scope pstring_scope.

cpp.prog source
  abi (abi.mkT int_rank.Ilong Signed Signed Little lang_version.Cpp17)
  defns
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
    (Dmethod (* std::vector<int>::operator[](size_type) *) n41515 false
      (Build_Method (Tref Tint) n431 QM (("__n", Tulong) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Esubscript
                    (Ecast Cl2r
                      (Emember true (Ethis t140) (Field (field_name.Id "__begin_") false t1963)))
                    (Ecast Cl2r (Evar "__n" Tulong)) Tint)) :: nil))))))
    (Dstruct (* CaDiCaL::Clause *) n419
      (Some
        (Build_Struct nil
          ((mkMember (field_name.Id "id") Tlonglong false None
              (Build_LayoutInfo 0)) ::
            (mkMember (field_name.Id "flags") Tuint false None
              (Build_LayoutInfo 64)) ::
            (mkMember (field_name.Id "glue") Tint false None
              (Build_LayoutInfo 96)) ::
            (mkMember (field_name.Id "size") Tint false None
              (Build_LayoutInfo 128)) ::
            (mkMember (field_name.Id "pos") Tint false None
              (Build_LayoutInfo 160)) ::
            (mkMember (field_name.Id "literals") t9 false None
              (Build_LayoutInfo 192)) :: nil) (nil) (nil) (Nscoped n419 Ndtor) true None
          POD 32 8)))
    (Dvariable (* CaDiCaL::Clause::GARBAGE_BIT *) n55398 (Qconst Tuint)
      (global_init.Init
        (Ebinop Bshl (Eint 1%Z Tuint) (Eint 9%Z Tint) Tuint)))
    (Dmethod (* CaDiCaL::Clause::get_flag(uint32_t) const *) n55379 false
      (Build_Method Tbool n419 QC (("mask", Tuint) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Bneq
                    (Ebinop Band
                      (Ecast Cl2r
                        (Emember true (Ethis t474) (Field (field_name.Id "flags") false Tuint)))
                      (Ecast Cl2r (Evar "mask" Tuint)) Tuint)
                    (Ecast (Cintegral Tuint) (Eint 0%Z Tint)) Tbool)) :: nil))))))
    (Dmethod (* CaDiCaL::Clause::garbage() const *) n55397 false
      (Build_Method Tbool n419 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Emember_call true
                    (inl (n55379, Direct,
                        (Tfunction type CC_C Ar_Definite Tbool (Tuint :: nil)))) (Ethis t474) (
                      (Ecast Cl2r (Eglobal n55398 (Qconst Tuint))) :: nil))) :: nil))))))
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
    (Dmethod (* CaDiCaL::Vec<CaDiCaL::Watch>::grow(size_t) *) n55560 false
      (Build_Method Tvoid n685 QM (("min_cap", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sdecl (
                    (Dvar "new_cap" Tulong
                      (Some
                        (Eif
                          (Ecast Cint2bool
                            (Ecast Cl2r
                              (Emember true (Ethis t436) (Field (field_name.Id "cap") false Tulong))))
                          (Ebinop Bmul
                            (Ecast Cl2r
                              (Emember true (Ethis t436) (Field (field_name.Id "cap") false Tulong)))
                            (Ecast (Cintegral Tulong) (Eint 2%Z Tint)) Tulong)
                          (Ecast (Cintegral Tulong) (Eint 4%Z Tint))Tulong))) :: nil)) ::
                (Sif None None
                  (Ebinop Blt
                    (Ecast Cl2r (Evar "new_cap" Tulong))
                    (Ecast Cl2r (Evar "min_cap" Tulong)) Tbool)
                  (Sexpr
                    (Eassign (Evar "new_cap" Tulong)
                      (Ecast Cl2r (Evar "min_cap" Tulong)) Tulong)) Sskip) ::
                (Sdecl (
                    (Dvar "new_buf" t3678
                      (Some
                        (Enew ((Nglobal (Nop function_qualifiers.N (OONew true) (Tulong :: nil))), t18162) nil
                          (new_form.Allocating false) t3672
                          (Some
                            (Ecast Cl2r (Evar "new_cap" Tulong)))
                          (Some
                            (Econstructor n56649 nil (Tincomplete_array t3672)))))) :: nil)) ::
                (Sfor
                  (Some
                    (Sdecl (
                        (Dvar "i" Tulong
                          (Some
                            (Ecast (Cintegral Tulong) (Eint 0%Z Tint)))) :: nil))) None
                  (Some
                    (Ebinop Blt
                      (Ecast Cl2r (Evar "i" Tulong))
                      (Ecast Cl2r
                        (Emember true (Ethis t436) (Field (field_name.Id "len") false Tulong))) Tbool))
                  (Some
                    (Epostinc (Evar "i" Tulong) Tulong))
                  (Sexpr
                    (Eoperator_member_call OOEqual n55561 Direct t31528 (
                        (Esubscript
                          (Ecast Cl2r (Evar "new_buf" t3678))
                          (Ecast Cl2r (Evar "i" Tulong)) t3672) ::
                        (Ecast (Cnoop (Tref (Qconst t31525)))
                          (Esubscript
                            (Ecast Cl2r
                              (Emember true (Ethis t436) (Field (field_name.Id "buf") false t3678)))
                            (Ecast Cl2r (Evar "i" Tulong)) t3672)) :: nil)))) ::
                (Sexpr
                  (Edelete true (Nglobal (Nop function_qualifiers.N (OODelete true) (t1 :: nil)))
                    (Ecast Cl2r
                      (Emember true (Ethis t436) (Field (field_name.Id "buf") false t3678))) t3672)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t436) (Field (field_name.Id "buf") false t3678))
                    (Ecast Cl2r (Evar "new_buf" t3678)) t3678)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t436) (Field (field_name.Id "cap") false Tulong))
                    (Ecast Cl2r (Evar "new_cap" Tulong)) Tulong)) :: nil))))))
    (Dmethod (* CaDiCaL::Vec<CaDiCaL::Watch>::size() const *) n55563 false
      (Build_Method Tulong n685 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecast Cl2r
                    (Emember true (Ethis (Tptr (Qconst t435))) (Field (field_name.Id "len") false Tulong)))) :: nil))))))
    (Dmethod (* CaDiCaL::Vec<CaDiCaL::Watch>::begin() *) n55566 false
      (Build_Method t3678 n685 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecast Cl2r
                    (Emember true (Ethis t436) (Field (field_name.Id "buf") false t3678)))) :: nil))))))
    (Dmethod (* CaDiCaL::Vec<CaDiCaL::Watch>::end() *) n55567 false
      (Build_Method t3678 n685 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Badd
                    (Ecast Cl2r
                      (Emember true (Ethis t436) (Field (field_name.Id "buf") false t3678)))
                    (Ecast Cl2r
                      (Emember true (Ethis t436) (Field (field_name.Id "len") false Tulong))) t3678)) :: nil))))))
    (Dmethod (* CaDiCaL::Vec<CaDiCaL::Watch>::push_back(const CaDiCaL::Watch &) *) n55568 false
      (Build_Method Tvoid n685 QM (("val", t3673) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Ebinop Beq
                    (Ecast Cl2r
                      (Emember true (Ethis t436) (Field (field_name.Id "len") false Tulong)))
                    (Ecast Cl2r
                      (Emember true (Ethis t436) (Field (field_name.Id "cap") false Tulong))) Tbool)
                  (Sexpr
                    (Emember_call true
                      (inl (n55560, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil)))) (Ethis t436) (
                        (Ebinop Badd
                          (Ecast Cl2r
                            (Emember true (Ethis t436) (Field (field_name.Id "len") false Tulong)))
                          (Ecast (Cintegral Tulong) (Eint 1%Z Tint)) Tulong) :: nil))) Sskip) ::
                (Sexpr
                  (Eoperator_member_call OOEqual n55561 Direct t31528 (
                      (Esubscript
                        (Ecast Cl2r
                          (Emember true (Ethis t436) (Field (field_name.Id "buf") false t3678)))
                        (Epostinc
                          (Emember true (Ethis t436) (Field (field_name.Id "len") false Tulong)) Tulong) t3672) :: (Evar "val" t3673) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Vec<CaDiCaL::Watch>::resize(size_t) *) n55569 false
      (Build_Method Tvoid n685 QM (("new_len", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Ebinop Bgt
                    (Ecast Cl2r (Evar "new_len" Tulong))
                    (Ecast Cl2r
                      (Emember true (Ethis t436) (Field (field_name.Id "cap") false Tulong))) Tbool)
                  (Sexpr
                    (Emember_call true
                      (inl (n55560, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil)))) (Ethis t436) (
                        (Ecast Cl2r (Evar "new_len" Tulong)) :: nil))) Sskip) ::
                (Sfor
                  (Some
                    (Sdecl (
                        (Dvar "i" Tulong
                          (Some
                            (Ecast Cl2r
                              (Emember true (Ethis t436) (Field (field_name.Id "len") false Tulong))))) :: nil))) None
                  (Some
                    (Ebinop Blt
                      (Ecast Cl2r (Evar "i" Tulong))
                      (Ecast Cl2r (Evar "new_len" Tulong)) Tbool))
                  (Some
                    (Epostinc (Evar "i" Tulong) Tulong))
                  (Sexpr
                    (Eandclean
                      (Eoperator_member_call OOEqual n56653 Direct
                        (Tfunction type CC_C Ar_Definite t31527 (t32371 :: nil)) (
                          (Esubscript
                            (Ecast Cl2r
                              (Emember true (Ethis t436) (Field (field_name.Id "buf") false t3678)))
                            (Ecast Cl2r (Evar "i" Tulong)) t3672) ::
                          (Ematerialize_temp
                            (Econstructor n56649 nil t3672) Xvalue) :: nil))))) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t436) (Field (field_name.Id "len") false Tulong))
                    (Ecast Cl2r (Evar "new_len" Tulong)) Tulong)) :: nil))))))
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
    (Dconstructor (* CaDiCaL::Watch::Watch(int, Clause * ) *) n56647
      (Build_Ctor n11278 (("b", Tint) :: ("c", t4006) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined ((
              (Build_Initializer (InitField (field_name.Id "clause"))
                (Ecast Cl2r (Evar "c" t4006))) ::
              (Build_Initializer (InitField (field_name.Id "blit"))
                (Ecast Cl2r (Evar "b" Tint))) ::
              (Build_Initializer (InitField (field_name.Id "size"))
                (Ecast Cl2r
                  (Emember true
                    (Ecast Cl2r (Evar "c" t4006)) (Field (field_name.Id "size") false Tint)))) :: nil),
            (Sseq (nil)))))))
    (Dconstructor (* CaDiCaL::Watch::Watch() *) n56649
      (Build_Ctor n11278 nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined (nil,
            (Sseq (nil)))))))
    (Dmethod (* CaDiCaL::Watch::binary() const *) n56650 false
      (Build_Method Tbool n11278 QC nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Beq
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Qconst t3672))) (Field (field_name.Id "size") false Tint))) (Eint 2%Z Tint) Tbool)) :: nil))))))
    (Dconstructor (* CaDiCaL::Watch::Watch(const Watch &) *) n56651
      (Build_Ctor n11278 (((localname.anon 0), t31526) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided ((
              (Build_Initializer (InitField (field_name.Id "clause"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t31526) (Field (field_name.Id "clause") false t4006)))) ::
              (Build_Initializer (InitField (field_name.Id "blit"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t31526) (Field (field_name.Id "blit") false Tint)))) ::
              (Build_Initializer (InitField (field_name.Id "size"))
                (Ecast Cl2r
                  (Emember false (Evar (localname.anon 0) t31526) (Field (field_name.Id "size") false Tint)))) :: nil),
            (Sseq (nil)))))))
    (Dmethod (* CaDiCaL::Watch::operator=(const Watch &) *) n55561 false
      (Build_Method t31527 n11278 QM (((localname.anon 0), t31526) :: nil) CC_C Ar_Definite exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t32370) (Field (field_name.Id "clause") false t4006))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t31526) (Field (field_name.Id "clause") false t4006))) t4006)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t32370) (Field (field_name.Id "blit") false Tint))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t31526) (Field (field_name.Id "blit") false Tint))) Tint)) ::
                (Sexpr
                  (Eassign
                    (Emember true (Ethis t32370) (Field (field_name.Id "size") false Tint))
                    (Ecast Cl2r
                      (Emember false (Evar (localname.anon 0) t31526) (Field (field_name.Id "size") false Tint))) Tint)) ::
                (Sreturn_val
                  (Ederef (Ethis t32370) t3672)) :: nil))))))
    (Ddestructor (* CaDiCaL::Watch::~Watch() *) n56654
      (Build_Dtor n11278 CC_C exception_spec.NoThrow
        (Some
          (CompilerProvided
            (Sseq (nil))))))
    (Dmethod (* CaDiCaL::Internal::watch_literal(int, int, Clause * ) *) n56712 false
      (Build_Method Tvoid n56663 QM (("lit", Tint) :: ("blit", Tint) :: ("c", t4006) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdecl (
                    (Dvar "ws" t4023
                      (Some
                        (Emember_call true
                          (inl (n56695, Direct,
                              (Tfunction type CC_C Ar_Definite t4023 (Tint :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                            (Ecast Cl2r (Evar "lit" Tint)) :: nil)))) :: nil)) ::
                (Sexpr
                  (Eandclean
                    (Emember_call false
                      (inl (n55568, Direct,
                          (Tfunction type CC_C Ar_Definite Tvoid (t3673 :: nil)))) (Evar "ws" t4023) (
                        (Ematerialize_temp
                          (Ecast (Cnoop (Qconst t31525))
                            (Econstructor n56647 (
                                (Ecast Cl2r (Evar "blit" Tint)) ::
                                (Ecast Cl2r (Evar "c" t4006)) :: nil) t31525)) Lvalue) :: nil)))) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::cache_lines(size_t) *) n56717 false
      (Build_Method Tlonglong n56663 QM (("bytes", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecast (Cintegral Tlonglong)
                    (Ebinop Bdiv
                      (Ebinop Badd
                        (Ecast Cl2r (Evar "bytes" Tulong))
                        (Ecast (Cintegral Tulong) (Eint 127%Z Tint)) Tulong)
                      (Ecast (Cintegral Tulong) (Eint 128%Z Tint)) Tulong))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::cache_lines(size_t, size_t) *) n56718 false
      (Build_Method Tlonglong n56663 QM (("n", Tulong) :: ("bytes", Tulong) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Emember_call true
                    (inl (n56717, Direct,
                        (Tfunction type CC_C Ar_Definite Tlonglong (Tulong :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                      (Ebinop Bmul
                        (Ecast Cl2r (Evar "n" Tulong))
                        (Ecast Cl2r (Evar "bytes" Tulong)) Tulong) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::build_chain_for_units(int, Clause *, bool) *) n56750 false
      (Build_Method Tvoid n56663 QM (("lit", Tint) :: ("reason", t4006) :: ("forced", Tbool) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Eunop Unot
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "lrat") false Tbool))) Tbool) Sreturn_void Sskip) ::
                (Sif None None
                  (Eseqand
                    (Ecast Cint2bool
                      (Emember_call true
                        (inl (n56749, Direct,
                            (Tfunction type CC_C Ar_Definite Tint (Tint :: t4006 :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                          (Ecast Cl2r (Evar "lit" Tint)) ::
                          (Ecast Cl2r (Evar "reason" t4006)) :: nil)))
                    (Eunop Unot
                      (Ecast Cl2r (Evar "forced" Tbool)) Tbool)) Sreturn_void Sskip) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sforeach
                  (Sdecl (
                      (Dvar "__range1" (Tref t4005)
                        (Some
                          (Ederef
                            (Ecast Cl2r (Evar "reason" t4006)) t4005))) :: nil))
                  (Sdecl (
                      (Dvar "__begin1" t9
                        (Some
                          (Emember_call false
                            (inl (n55436, Direct,
                                (Tfunction type CC_C Ar_Definite t9 nil))) (Evar "__range1" (Tref t4005)) nil))) :: nil))
                  (Sdecl (
                      (Dvar "__end1" t9
                        (Some
                          (Emember_call false
                            (inl (n55437, Direct,
                                (Tfunction type CC_C Ar_Definite t9 nil))) (Evar "__range1" (Tref t4005)) nil))) :: nil)) None
                  (Some
                    (Ebinop Bneq
                      (Ecast Cl2r (Evar "__begin1" t9))
                      (Ecast Cl2r (Evar "__end1" t9)) Tbool))
                  (Some
                    (Epreinc (Evar "__begin1" t9) t9))
                  (Sdecl (
                      (Dvar "reason_lit" (Tref Tint)
                        (Some
                          (Ederef
                            (Ecast Cl2r (Evar "__begin1" t9)) Tint))) :: nil))
                  (Sseq (
                      (Sif None None
                        (Ebinop Beq
                          (Ecast Cl2r (Evar "lit" Tint))
                          (Ecast Cl2r (Evar "reason_lit" (Tref Tint))) Tbool) Scontinue Sskip) ::
                      (Sexpr
                        (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                      (Sdecl (
                          (Dvar "signed_reason_lit" (Qconst Tint)
                            (Some
                              (Ebinop Bmul
                                (Ecast (Cintegral Tint)
                                  (Emember_call true
                                    (inl (n56736, Direct,
                                        (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                                    (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) (
                                      (Ecast Cl2r (Evar "reason_lit" (Tref Tint))) :: nil)))
                                (Ecast Cl2r (Evar "reason_lit" (Tref Tint))) Tint))) :: nil)) ::
                      (Sdecl (
                          (Dvar "id" Tlonglong
                            (Some
                              (Emember_call true
                                (inl (n56680, Direct,
                                    (Tfunction type CC_C Ar_Definite Tlonglong (Tint :: nil))))
                                (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) (
                                  (Ecast Cl2r (Evar "signed_reason_lit" (Qconst Tint))) :: nil)))) :: nil)) ::
                      (Sexpr
                        (Emember_call false
                          (inl (n41831, Direct,
                              (Tfunction type CC_C Ar_Definite Tvoid (t2245 :: nil))))
                          (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "lrat_chain") false t395)) (
                            (Ecast (Cnoop (Tref (Qconst Tlonglong))) (Evar "id" Tlonglong)) :: nil))) :: nil))) ::
                (Sexpr
                  (Emember_call false
                    (inl (n41831, Direct,
                        (Tfunction type CC_C Ar_Definite Tvoid (t2245 :: nil))))
                    (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "lrat_chain") false t395)) (
                      (Ecast (Cnoop (Tref (Qconst Tlonglong)))
                        (Emember true
                          (Ecast Cl2r (Evar "reason" t4006)) (Field (field_name.Id "id") false Tlonglong))) :: nil))) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::propagate() *) n56759 false
      (Build_Method Tbool n56663 QM nil CC_C Ar_Definite exception_spec.MayThrow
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
                (Sdo
                  (Sseq (nil))
                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                (Sif None None
                  (Eunop Unot
                    (Emember_call false
                      (inl (n41513, Direct,
                          (Tfunction type CC_C Ar_Definite Tbool nil)))
                      (Ecast (Cnoop (Tref (Qconst t139)))
                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "imports") false t139))) nil) Tbool)
                  (Sexpr
                    (Emember_call true
                      (inl (n12302, Direct, t18360)) (Ethis (Tptr (Tnamed n11232))) nil)) Sskip) :: Sskip ::
                (Sdecl (
                    (Dvar "before" Tlonglong
                      (Some
                        (Ecast (Cintegral Tlonglong)
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "propagated") false Tulong)))))) :: nil)) ::
                (Sdecl (
                    (Dvar "ticks" Tlonglong
                      (Some
                        (Ecast (Cintegral Tlonglong) (Eint 0%Z Tint)))) :: nil)) ::
                (Swhile None
                  (Eseqand
                    (Eunop Unot
                      (Ecast Cptr2bool
                        (Ecast Cl2r
                          (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "conflict") false t4006)))) Tbool)
                    (Ebinop Bneq
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "propagated") false Tulong)))
                      (Emember_call false
                        (inl (n41495, Direct,
                            (Tfunction type CC_C Ar_Definite Tulong nil)))
                        (Ecast (Cnoop (Tref (Qconst t139)))
                          (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "trail") false t139))) nil) Tbool))
                  (Sseq (
                      (Sdecl (
                          (Dvar "lit" (Qconst Tint)
                            (Some
                              (Eunop Uminus
                                (Ecast Cl2r
                                  (Eoperator_member_call OOSubscript n41515 Direct t31510 (
                                      (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "trail") false t139)) ::
                                      (Epostinc
                                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "propagated") false Tulong)) Tulong) :: nil))) Tint))) :: nil)) ::
                      (Sdo
                        (Sseq (nil))
                        (Ecast Cint2bool (Eint 0%Z Tint))) ::
                      (Sdecl (
                          (Dvar "ws" t4023
                            (Some
                              (Emember_call true
                                (inl (n56695, Direct,
                                    (Tfunction type CC_C Ar_Definite t4023 (Tint :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                  (Ecast Cl2r (Evar "lit" (Qconst Tint))) :: nil)))) :: nil)) ::
                      (Sdecl (
                          (Dvar "eow" (Qconst t3679)
                            (Some
                              (Ecast (Cnoop t3679)
                                (Emember_call false
                                  (inl (n55567, Direct,
                                      (Tfunction type CC_C Ar_Definite t3678 nil))) (Evar "ws" t4023) nil)))) :: nil)) ::
                      (Sdecl (
                          (Dvar "j" t3678
                            (Some
                              (Emember_call false
                                (inl (n55566, Direct,
                                    (Tfunction type CC_C Ar_Definite t3678 nil))) (Evar "ws" t4023) nil))) :: nil)) ::
                      (Sdecl (
                          (Dvar "i" t3679
                            (Some
                              (Ecast (Cnoop t3679)
                                (Ecast Cl2r (Evar "j" t3678))))) :: nil)) ::
                      (Sexpr
                        (Eassign_op Badd (Evar "ticks" Tlonglong)
                          (Ebinop Badd
                            (Ecast (Cintegral Tlonglong) (Eint 1%Z Tint))
                            (Emember_call true
                              (inl (n56718, Direct,
                                  (Tfunction type CC_C Ar_Definite Tlonglong (Tulong :: Tulong :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                (Emember_call false
                                  (inl (n55563, Direct,
                                      (Tfunction type CC_C Ar_Definite Tulong nil)))
                                  (Ecast (Cnoop (Tref (Qconst t435))) (Evar "ws" t4023)) nil) :: (Esizeof (inr
                                    (Ederef
                                      (Ecast Cl2r (Evar "i" t3679)) (Qconst t3672))) Tulong) :: nil)) Tlonglong) Tlonglong)) ::
                      (Swhile None
                        (Ebinop Bneq
                          (Ecast Cl2r (Evar "i" t3679))
                          (Ecast Cl2r (Evar "eow" (Qconst t3679))) Tbool)
                        (Sseq (
                            (Sdecl (
                                (Dvar "w" (Qconst t31525)
                                  (Some
                                    (Econstructor n56651 (
                                        (Ecast (Cnoop (Tref (Qconst t31525)))
                                          (Eoperator_member_call OOEqual n55561 Direct t31528 (
                                              (Ederef
                                                (Epostinc (Evar "j" t3678) t3678) t3672) ::
                                              (Ederef
                                                (Epostinc (Evar "i" t3679) t3679) (Qconst t3672)) :: nil))) :: nil) (Qconst t31525)))) :: nil)) ::
                            (Sdecl (
                                (Dvar "b" (Qconst Tschar)
                                  (Some
                                    (Emember_call true
                                      (inl (n56736, Direct,
                                          (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                                      (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) (
                                        (Ecast Cl2r
                                          (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "blit") false Tint))) :: nil)))) :: nil)) ::
                            (Sdo
                              (Sseq (nil))
                              (Ecast Cint2bool (Eint 0%Z Tint))) ::
                            (Sif None None
                              (Ebinop Bgt
                                (Ecast (Cintegral Tint)
                                  (Ecast Cl2r (Evar "b" (Qconst Tschar)))) (Eint 0%Z Tint) Tbool) Scontinue Sskip) ::
                            (Sif None None
                              (Emember_call false
                                (inl (n56650, Direct,
                                    (Tfunction type CC_C Ar_Definite Tbool nil))) (Evar "w" (Qconst t31525)) nil)
                              (Sseq (
                                  (Sif None None
                                    (Ebinop Blt
                                      (Ecast (Cintegral Tint)
                                        (Ecast Cl2r (Evar "b" (Qconst Tschar)))) (Eint 0%Z Tint) Tbool)
                                    (Sexpr
                                      (Eassign
                                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "conflict") false t4006))
                                        (Ecast Cl2r
                                          (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) t4006))
                                    (Sseq (
                                        (Sexpr
                                          (Emember_call true
                                            (inl (n56750, Direct,
                                                (Tfunction type CC_C Ar_Definite Tvoid (Tint :: t4006 :: Tbool :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                              (Ecast Cl2r
                                                (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "blit") false Tint))) ::
                                              (Ecast Cl2r
                                                (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) ::
                                              (Ecast Cint2bool (Eint 0%Z Tint)) :: nil))) ::
                                        (Sexpr
                                          (Emember_call true
                                            (inl (n56752, Direct,
                                                (Tfunction type CC_C Ar_Definite Tvoid (Tint :: t4006 :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                              (Ecast Cl2r
                                                (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "blit") false Tint))) ::
                                              (Ecast Cl2r
                                                (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) :: nil))) ::
                                        (Sexpr
                                          (Epostinc (Evar "ticks" Tlonglong) Tlonglong)) :: nil))) :: nil))
                              (Sseq (
                                  (Sexpr
                                    (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                                  (Sif None None
                                    (Ecast Cptr2bool
                                      (Ecast Cl2r
                                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "conflict") false t4006)))) Sbreak Sskip) ::
                                  (Sexpr
                                    (Epostinc (Evar "ticks" Tlonglong) Tlonglong)) ::
                                  (Sif None None
                                    (Emember_call true
                                      (inl (n55397, Direct,
                                          (Tfunction type CC_C Ar_Definite Tbool nil)))
                                      (Ecast (Cnoop t474)
                                        (Ecast Cl2r
                                          (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006)))) nil)
                                    (Sseq (
                                        (Sexpr
                                          (Epostdec (Evar "j" t3678) t3678)) :: Scontinue :: nil)) Sskip) ::
                                  (Sdecl (
                                      (Dvar "lits" t9
                                        (Some
                                          (Emember_call true
                                            (inl (n55436, Direct,
                                                (Tfunction type CC_C Ar_Definite t9 nil)))
                                            (Ecast Cl2r
                                              (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) nil))) :: nil)) ::
                                  (Sexpr
                                    (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                                  (Sdecl (
                                      (Dvar "other" (Qconst Tint)
                                        (Some
                                          (Ebinop Bxor
                                            (Ebinop Bxor
                                              (Ecast Cl2r
                                                (Esubscript
                                                  (Ecast Cl2r (Evar "lits" t9)) (Eint 0%Z Tint) Tint))
                                              (Ecast Cl2r
                                                (Esubscript
                                                  (Ecast Cl2r (Evar "lits" t9)) (Eint 1%Z Tint) Tint)) Tint)
                                            (Ecast Cl2r (Evar "lit" (Qconst Tint))) Tint))) :: nil)) ::
                                  (Sdecl (
                                      (Dvar "u" (Qconst Tschar)
                                        (Some
                                          (Emember_call true
                                            (inl (n56736, Direct,
                                                (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                                            (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) (
                                              (Ecast Cl2r (Evar "other" (Qconst Tint))) :: nil)))) :: nil)) ::
                                  (Sif None None
                                    (Ebinop Bgt
                                      (Ecast (Cintegral Tint)
                                        (Ecast Cl2r (Evar "u" (Qconst Tschar)))) (Eint 0%Z Tint) Tbool)
                                    (Sexpr
                                      (Eassign
                                        (Emember false
                                          (Esubscript
                                            (Ecast Cl2r (Evar "j" t3678))
                                            (Eunop Uminus (Eint 1%Z Tint) Tint) t3672) (Field (field_name.Id "blit") false Tint))
                                        (Ecast Cl2r (Evar "other" (Qconst Tint))) Tint))
                                    (Sseq (
                                        (Sdecl (
                                            (Dvar "size" (Qconst Tint)
                                              (Some
                                                (Ecast Cl2r
                                                  (Emember true
                                                    (Ecast Cl2r
                                                      (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) (Field (field_name.Id "size") false Tint))))) :: nil)) ::
                                        (Sdecl (
                                            (Dvar "middle" (Qconst t9)
                                              (Some
                                                (Ebinop Badd
                                                  (Ecast Cl2r (Evar "lits" t9))
                                                  (Ecast Cl2r
                                                    (Emember true
                                                      (Ecast Cl2r
                                                        (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) (Field (field_name.Id "pos") false Tint))) t9))) :: nil)) ::
                                        (Sdecl (
                                            (Dvar "end" (Qconst t1982)
                                              (Some
                                                (Ecast (Cnoop t1982)
                                                  (Ebinop Badd
                                                    (Ecast Cl2r (Evar "lits" t9))
                                                    (Ecast Cl2r (Evar "size" (Qconst Tint))) t9)))) :: nil)) ::
                                        (Sdecl (
                                            (Dvar "k" t9
                                              (Some
                                                (Ecast Cl2r (Evar "middle" (Qconst t9))))) :: nil)) ::
                                        (Sexpr
                                          (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                                        (Sdo
                                          (Sseq (nil))
                                          (Ecast Cint2bool (Eint 0%Z Tint))) ::
                                        (Sdecl (
                                            (Dvar "r" Tint
                                              (Some (Eint 0%Z Tint))) :: nil)) ::
                                        (Sdecl (
                                            (Dvar "v" Tschar
                                              (Some
                                                (Ecast (Cintegral Tschar)
                                                  (Eunop Uminus (Eint 1%Z Tint) Tint)))) :: nil)) ::
                                        (Swhile None
                                          (Eseqand
                                            (Ebinop Bneq
                                              (Ecast (Cnoop t1982)
                                                (Ecast Cl2r (Evar "k" t9)))
                                              (Ecast Cl2r (Evar "end" (Qconst t1982))) Tbool)
                                            (Ebinop Blt
                                              (Ecast (Cintegral Tint)
                                                (Ecast Cl2r
                                                  (Eassign (Evar "v" Tschar)
                                                    (Emember_call true
                                                      (inl (n56736, Direct,
                                                          (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                                                      (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) (
                                                        (Ecast Cl2r
                                                          (Eassign (Evar "r" Tint)
                                                            (Ecast Cl2r
                                                              (Ederef
                                                                (Ecast Cl2r (Evar "k" t9)) Tint)) Tint)) :: nil)) Tschar))) (Eint 0%Z Tint) Tbool))
                                          (Sexpr
                                            (Epostinc (Evar "k" t9) t9))) ::
                                        (Sif None None
                                          (Ebinop Blt
                                            (Ecast (Cintegral Tint)
                                              (Ecast Cl2r (Evar "v" Tschar))) (Eint 0%Z Tint) Tbool)
                                          (Sseq (
                                              (Sexpr
                                                (Eassign (Evar "k" t9)
                                                  (Ebinop Badd
                                                    (Ecast Cl2r (Evar "lits" t9)) (Eint 2%Z Tint) t9) t9)) ::
                                              (Sexpr
                                                (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                                              (Swhile None
                                                (Eseqand
                                                  (Ebinop Bneq
                                                    (Ecast Cl2r (Evar "k" t9))
                                                    (Ecast Cl2r (Evar "middle" (Qconst t9))) Tbool)
                                                  (Ebinop Blt
                                                    (Ecast (Cintegral Tint)
                                                      (Ecast Cl2r
                                                        (Eassign (Evar "v" Tschar)
                                                          (Emember_call true
                                                            (inl (n56736, Direct,
                                                                (Tfunction type CC_C Ar_Definite Tschar (Tint :: nil))))
                                                            (Ecast (Cnoop (Tptr (Qconst (Tnamed n11232)))) (Ethis (Tptr (Tnamed n11232)))) (
                                                              (Ecast Cl2r
                                                                (Eassign (Evar "r" Tint)
                                                                  (Ecast Cl2r
                                                                    (Ederef
                                                                      (Ecast Cl2r (Evar "k" t9)) Tint)) Tint)) :: nil)) Tschar))) (Eint 0%Z Tint) Tbool))
                                                (Sexpr
                                                  (Epostinc (Evar "k" t9) t9))) :: nil)) Sskip) ::
                                        (Sexpr
                                          (Eassign
                                            (Emember true
                                              (Ecast Cl2r
                                                (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) (Field (field_name.Id "pos") false Tint))
                                            (Ecast (Cintegral Tint)
                                              (Ebinop Bsub
                                                (Ecast Cl2r (Evar "k" t9))
                                                (Ecast Cl2r (Evar "lits" t9)) Tlong)) Tint)) ::
                                        (Sexpr
                                          (Ecomma
                                            (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))
                                            (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint)))) ::
                                        (Sif None None
                                          (Ebinop Bgt
                                            (Ecast (Cintegral Tint)
                                              (Ecast Cl2r (Evar "v" Tschar))) (Eint 0%Z Tint) Tbool)
                                          (Sseq (
                                              (Sexpr
                                                (Eassign
                                                  (Emember false
                                                    (Esubscript
                                                      (Ecast Cl2r (Evar "j" t3678))
                                                      (Eunop Uminus (Eint 1%Z Tint) Tint) t3672) (Field (field_name.Id "blit") false Tint))
                                                  (Ecast Cl2r (Evar "r" Tint)) Tint)) :: nil))
                                          (Sif None None
                                            (Eunop Unot
                                              (Ecast Cint2bool
                                                (Ecast Cl2r (Evar "v" Tschar))) Tbool)
                                            (Sseq (
                                                (Sdo
                                                  (Sseq (nil))
                                                  (Ecast Cint2bool (Eint 0%Z Tint))) ::
                                                (Sexpr
                                                  (Eassign
                                                    (Esubscript
                                                      (Ecast Cl2r (Evar "lits" t9)) (Eint 0%Z Tint) Tint)
                                                    (Ecast Cl2r (Evar "other" (Qconst Tint))) Tint)) ::
                                                (Sexpr
                                                  (Eassign
                                                    (Esubscript
                                                      (Ecast Cl2r (Evar "lits" t9)) (Eint 1%Z Tint) Tint)
                                                    (Ecast Cl2r (Evar "r" Tint)) Tint)) ::
                                                (Sexpr
                                                  (Eassign
                                                    (Ederef
                                                      (Ecast Cl2r (Evar "k" t9)) Tint)
                                                    (Ecast Cl2r (Evar "lit" (Qconst Tint))) Tint)) ::
                                                (Sexpr
                                                  (Emember_call true
                                                    (inl (n56712, Direct,
                                                        (Tfunction type CC_C Ar_Definite Tvoid (Tint :: Tint :: t4006 :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                                      (Ecast Cl2r (Evar "r" Tint)) ::
                                                      (Ecast Cl2r (Evar "lit" (Qconst Tint))) ::
                                                      (Ecast Cl2r
                                                        (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) :: nil))) ::
                                                (Sexpr
                                                  (Epostdec (Evar "j" t3678) t3678)) ::
                                                (Sexpr
                                                  (Epostinc (Evar "ticks" Tlonglong) Tlonglong)) :: nil))
                                            (Sif None None
                                              (Eunop Unot
                                                (Ecast Cint2bool
                                                  (Ecast Cl2r (Evar "u" (Qconst Tschar)))) Tbool)
                                              (Sseq (
                                                  (Sexpr
                                                    (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                                                  (Sexpr
                                                    (Emember_call true
                                                      (inl (n56750, Direct,
                                                          (Tfunction type CC_C Ar_Definite Tvoid (Tint :: t4006 :: Tbool :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                                        (Ecast Cl2r (Evar "other" (Qconst Tint))) ::
                                                        (Ecast Cl2r
                                                          (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) ::
                                                        (Ecast Cint2bool (Eint 0%Z Tint)) :: nil))) ::
                                                  (Sexpr
                                                    (Emember_call true
                                                      (inl (n56752, Direct,
                                                          (Tfunction type CC_C Ar_Definite Tvoid (Tint :: t4006 :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                                        (Ecast Cl2r (Evar "other" (Qconst Tint))) ::
                                                        (Ecast Cl2r
                                                          (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) :: nil))) ::
                                                  (Sexpr
                                                    (Epostinc (Evar "ticks" Tlonglong) Tlonglong)) ::
                                                  (Sif None None
                                                    (Ebinop Bgt
                                                      (Ecast Cl2r
                                                        (Emember false
                                                          (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "opts") false t32157)) (Field (field_name.Id "chrono") false Tint))) (Eint 1%Z Tint) Tbool)
                                                    (Sseq (
                                                        (Sdecl (
                                                            (Dvar "other_level" (Qconst Tint)
                                                              (Some
                                                                (Ecast Cl2r
                                                                  (Emember false
                                                                    (Emember_call true
                                                                      (inl (n56682, Direct,
                                                                          (Tfunction type CC_C Ar_Definite t32306 (Tint :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                                                        (Ecast Cl2r (Evar "other" (Qconst Tint))) :: nil)) (Field (field_name.Id "level") false Tint))))) :: nil)) ::
                                                        (Sif None None
                                                          (Ebinop Bgt
                                                            (Ecast Cl2r (Evar "other_level" (Qconst Tint)))
                                                            (Ecast Cl2r
                                                              (Emember false
                                                                (Emember_call true
                                                                  (inl (n56682, Direct,
                                                                      (Tfunction type CC_C Ar_Definite t32306 (Tint :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                                                    (Ecast Cl2r (Evar "lit" (Qconst Tint))) :: nil)) (Field (field_name.Id "level") false Tint))) Tbool)
                                                          (Sseq (
                                                              (Sexpr
                                                                (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                                                              (Sdecl (
                                                                  (Dvar "pos" Tint None) ::
                                                                  (Dvar "s" Tint
                                                                    (Some (Eint 0%Z Tint))) :: nil)) ::
                                                              (Sfor
                                                                (Some
                                                                  (Sexpr
                                                                    (Eassign (Evar "pos" Tint) (Eint 2%Z Tint) Tint))) None
                                                                (Some
                                                                  (Ebinop Blt
                                                                    (Ecast Cl2r (Evar "pos" Tint))
                                                                    (Ecast Cl2r (Evar "size" (Qconst Tint))) Tbool))
                                                                (Some
                                                                  (Epostinc (Evar "pos" Tint) Tint))
                                                                (Sif None None
                                                                  (Ebinop Beq
                                                                    (Ecast Cl2r
                                                                      (Emember false
                                                                        (Emember_call true
                                                                          (inl (n56682, Direct,
                                                                              (Tfunction type CC_C Ar_Definite t32306 (Tint :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                                                            (Ecast Cl2r
                                                                              (Eassign (Evar "s" Tint)
                                                                                (Ecast Cl2r
                                                                                  (Esubscript
                                                                                    (Ecast Cl2r (Evar "lits" t9))
                                                                                    (Ecast Cl2r (Evar "pos" Tint)) Tint)) Tint)) :: nil)) (Field (field_name.Id "level") false Tint)))
                                                                    (Ecast Cl2r (Evar "other_level" (Qconst Tint))) Tbool) Sbreak Sskip)) ::
                                                              (Sexpr
                                                                (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                                                              (Sexpr
                                                                (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                                                              (Sdo
                                                                (Sseq (nil))
                                                                (Ecast Cint2bool (Eint 0%Z Tint))) ::
                                                              (Sexpr
                                                                (Eassign
                                                                  (Esubscript
                                                                    (Ecast Cl2r (Evar "lits" t9))
                                                                    (Ecast Cl2r (Evar "pos" Tint)) Tint)
                                                                  (Ecast Cl2r (Evar "lit" (Qconst Tint))) Tint)) ::
                                                              (Sexpr
                                                                (Eassign
                                                                  (Esubscript
                                                                    (Ecast Cl2r (Evar "lits" t9)) (Eint 0%Z Tint) Tint)
                                                                  (Ecast Cl2r (Evar "other" (Qconst Tint))) Tint)) ::
                                                              (Sexpr
                                                                (Eassign
                                                                  (Esubscript
                                                                    (Ecast Cl2r (Evar "lits" t9)) (Eint 1%Z Tint) Tint)
                                                                  (Ecast Cl2r (Evar "s" Tint)) Tint)) ::
                                                              (Sexpr
                                                                (Emember_call true
                                                                  (inl (n56712, Direct,
                                                                      (Tfunction type CC_C Ar_Definite Tvoid (Tint :: Tint :: t4006 :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                                                    (Ecast Cl2r (Evar "s" Tint)) ::
                                                                    (Ecast Cl2r (Evar "lit" (Qconst Tint))) ::
                                                                    (Ecast Cl2r
                                                                      (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) :: nil))) ::
                                                              (Sexpr
                                                                (Epostdec (Evar "j" t3678) t3678)) :: nil)) Sskip) :: nil)) Sskip) :: nil))
                                              (Sseq (
                                                  (Sexpr
                                                    (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                                                  (Sexpr
                                                    (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                                                  (Sexpr
                                                    (Eassign
                                                      (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "conflict") false t4006))
                                                      (Ecast Cl2r
                                                        (Emember false (Evar "w" (Qconst t31525)) (Field (field_name.Id "clause") false t4006))) t4006)) :: Sbreak :: nil))))) :: nil))) :: nil))) :: nil))) ::
                      (Sif None None
                        (Ebinop Bneq
                          (Ecast (Cnoop t3679)
                            (Ecast Cl2r (Evar "j" t3678)))
                          (Ecast Cl2r (Evar "i" t3679)) Tbool)
                        (Sseq (
                            (Swhile None
                              (Ebinop Bneq
                                (Ecast Cl2r (Evar "i" t3679))
                                (Ecast Cl2r (Evar "eow" (Qconst t3679))) Tbool)
                              (Sexpr
                                (Eoperator_member_call OOEqual n55561 Direct t31528 (
                                    (Ederef
                                      (Epostinc (Evar "j" t3678) t3678) t3672) ::
                                    (Ederef
                                      (Epostinc (Evar "i" t3679) t3679) (Qconst t3672)) :: nil)))) ::
                            (Sexpr
                              (Emember_call false
                                (inl (n55569, Direct,
                                    (Tfunction type CC_C Ar_Definite Tvoid (Tulong :: nil)))) (Evar "ws" t4023) (
                                  (Ecast (Cintegral Tulong)
                                    (Ebinop Bsub
                                      (Ecast Cl2r (Evar "j" t3678))
                                      (Emember_call false
                                        (inl (n55566, Direct,
                                            (Tfunction type CC_C Ar_Definite t3678 nil))) (Evar "ws" t4023) nil) Tlong)) :: nil))) :: nil)) Sskip) :: nil))) ::
                (Sif None None
                  (Ecast Cl2r
                    (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "searching_lucky_phases") false Tbool)))
                  (Sseq (
                      (Sexpr
                        (Eassign_op Badd
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "stats") false t32275)) (Field (field_name.Id "ticks") false Tlonglong))
                          (Ecast Cl2r (Evar "ticks" Tlonglong)) Tlonglong)) ::
                      (Sif None None
                        (Ecast Cptr2bool
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "conflict") false t4006))))
                        (Sdo
                          (Sseq (nil))
                          (Ecast Cint2bool (Eint 0%Z Tint))) Sskip) :: nil))
                  (Sseq (
                      (Sexpr
                        (Eassign_op Badd
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "stats") false t32275)) (Field (field_name.Id "propagations_search") false Tlonglong))
                          (Ebinop Bsub
                            (Ecast (Cintegral Tulonglong)
                              (Ecast Cl2r
                                (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "propagated") false Tulong))))
                            (Ecast (Cintegral Tulonglong)
                              (Ecast Cl2r (Evar "before" Tlonglong))) Tulonglong) Tlonglong)) ::
                      (Sexpr
                        (Eassign_op Badd
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "stats") false t32275)) (Field (field_name.Id "propagations") false Tlonglong))
                          (Ebinop Bsub
                            (Ecast (Cintegral Tulonglong)
                              (Ecast Cl2r
                                (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "propagated") false Tulong))))
                            (Ecast (Cintegral Tulonglong)
                              (Ecast Cl2r (Evar "before" Tlonglong))) Tulonglong) Tlonglong)) ::
                      (Sexpr
                        (Eif
                          (Ecast Cl2r
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "stable") false Tbool)))
                          (Eassign_op Badd
                            (Emember false
                              (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "stats") false t32275)) (Field (field_name.Id "ticks_search_stable") false Tlonglong))
                            (Ecast Cl2r (Evar "ticks" Tlonglong)) Tlonglong)
                          (Eassign_op Badd
                            (Emember false
                              (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "stats") false t32275)) (Field (field_name.Id "ticks_search_unstable") false Tlonglong))
                            (Ecast Cl2r (Evar "ticks" Tlonglong)) Tlonglong)(Tref Tlonglong))) ::
                      (Sexpr
                        (Eassign_op Badd
                          (Emember false
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "stats") false t32275)) (Field (field_name.Id "ticks") false Tlonglong))
                          (Ecast Cl2r (Evar "ticks" Tlonglong)) Tlonglong)) ::
                      (Sif None None
                        (Eunop Unot
                          (Ecast Cptr2bool
                            (Ecast Cl2r
                              (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "conflict") false t4006)))) Tbool)
                        (Sexpr
                          (Eassign
                            (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "no_conflict_until") false Tulong))
                            (Ecast Cl2r
                              (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "propagated") false Tulong))) Tulong))
                        (Sseq (
                            (Sif None None
                              (Ecast Cl2r
                                (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "stable") false Tbool)))
                              (Sexpr
                                (Epostinc
                                  (Emember false
                                    (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "stats") false t32275)) (Field (field_name.Id "stable_conflicts") false Tlonglong)) Tlonglong)) Sskip) ::
                            (Sexpr
                              (Epostinc
                                (Emember false
                                  (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "stats") false t32275)) (Field (field_name.Id "conflicts") false Tlonglong)) Tlonglong)) ::
                            (Sdo
                              (Sseq (nil))
                              (Ecast Cint2bool (Eint 0%Z Tint))) ::
                            (Sexpr
                              (Eassign
                                (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "no_conflict_until") false Tulong))
                                (Ecast (Cintegral Tulong)
                                  (Ecast Cl2r
                                    (Emember false
                                      (Eoperator_member_call OOSubscript n43404 Direct
                                        (Tfunction type CC_C Ar_Definite (Tref t442) (Tulong :: nil)) (
                                          (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "control") false (Tnamed n7650))) ::
                                          (Ecast (Cintegral Tulong)
                                            (Ecast Cl2r
                                              (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "level") false Tint)))) :: nil)) (Field (field_name.Id "trail") false Tint)))) Tulong)) :: nil))) :: nil))) ::
                (Sif None None
                  (Eseqand
                    (Ecast Cptr2bool
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "conflict") false t4006))))
                    (Ecast Cint2bool
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "randomized_deciding") false Tulonglong)))))
                  (Sseq (
                      (Sif None None
                        (Eunop Unot
                          (Ecast Cint2bool
                            (Ecast Cl2r
                              (Epredec
                                (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "randomized_deciding") false Tulonglong)) Tulonglong))) Tbool)
                        (Sdo
                          (Sseq (nil))
                          (Ecast Cint2bool (Eint 0%Z Tint))) Sskip) :: nil)) Sskip) ::
                (Sexpr
                  (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                (Sreturn_val
                  (Eunop Unot
                    (Ecast Cptr2bool
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "conflict") false t4006)))) Tbool)) :: nil)))))).
