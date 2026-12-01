Require Import skylabs.lang.cpp.parser.plugin.cpp2v.
Import skylabs.lang.cpp.parser.

#[local] Definition t9 : type := (Tptr Tint).
#[local] Definition n419 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t124 : type := (Tnamed n419).
#[local] Definition t125 : type := (Tptr t124).
#[local] Definition n661 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Var")).
#[local] Definition n11232 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition n12319 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Clause")).
#[local] Definition t4005 : type := (Tnamed n12319).
#[local] Definition t4006 : type := (Tptr t4005).
#[local] Definition n55436 : name := (Nscoped n419 (Nfunction function_qualifiers.N "begin" nil)).
#[local] Definition n55437 : name := (Nscoped n419 (Nfunction function_qualifiers.N "end" nil)).
#[local] Definition t32304 : type := (Tnamed n661).
#[local] Definition t32306 : type := (Tref t32304).
#[local] Definition n56663 : name := (Nscoped (Nglobal (Nid "CaDiCaL")) (Nid "Internal")).
#[local] Definition n56682 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "var" (Tint :: nil))).
#[local] Definition n56749 : name := (Nscoped n56663 (Nfunction function_qualifiers.N "assignment_level" (Tint :: t4006 :: nil))).
#[local] Open Scope pstring_scope.

cpp.prog source
  abi (abi.mkT int_rank.Ilong Signed Signed Little lang_version.Cpp17)
  defns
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
    (Dmethod (* CaDiCaL::Clause::begin() *) n55436 false
      (Build_Method t9 n419 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ecast Cl2r
                    (Emember true (Ethis t125) (Field (field_name.Id "literals") false t9)))) :: nil))))))
    (Dmethod (* CaDiCaL::Clause::end() *) n55437 false
      (Build_Method t9 n419 QM nil CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sreturn_val
                  (Ebinop Badd
                    (Ecast Cl2r
                      (Emember true (Ethis t125) (Field (field_name.Id "literals") false t9)))
                    (Ecast Cl2r
                      (Emember true (Ethis t125) (Field (field_name.Id "size") false Tint))) t9)) :: nil))))))
    (Dmethod (* CaDiCaL::Internal::assignment_level(int, Clause * ) *) n56749 false
      (Build_Method Tint n56663 QM (("lit", Tint) :: ("reason", t4006) :: nil) CC_C Ar_Definite exception_spec.MayThrow
        (Some
          (UserDefined
            (Sseq (
                (Sif None None
                  (Eseqor
                    (Eunop Unot
                      (Ecast Cptr2bool
                        (Ecast Cl2r (Evar "reason" t4006))) Tbool)
                    (Ebinop Beq
                      (Ecast Cl2r (Evar "reason" t4006))
                      (Ecast Cl2r
                        (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "external_reason") false t4006))) Tbool))
                  (Sreturn_val
                    (Ecast Cl2r
                      (Emember true (Ethis (Tptr (Tnamed n11232))) (Field (field_name.Id "level") false Tint)))) Sskip) ::
                (Sdecl (
                    (Dvar "res" Tint
                      (Some (Eint 0%Z Tint))) :: nil)) ::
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
                      (Dvar "other" (Tref (Qconst Tint))
                        (Some
                          (Ecast (Cnoop (Tref (Qconst Tint)))
                            (Ederef
                              (Ecast Cl2r (Evar "__begin1" t9)) Tint)))) :: nil))
                  (Sseq (
                      (Sif None None
                        (Ebinop Beq
                          (Ecast Cl2r (Evar "other" (Tref (Qconst Tint))))
                          (Ecast Cl2r (Evar "lit" Tint)) Tbool) Scontinue Sskip) ::
                      (Sexpr
                        (Ecstyle_cast C2void Tvoid (Eint 0%Z Tint))) ::
                      (Sdecl (
                          (Dvar "tmp" Tint
                            (Some
                              (Ecast Cl2r
                                (Emember false
                                  (Emember_call true
                                    (inl (n56682, Direct,
                                        (Tfunction type CC_C Ar_Definite t32306 (Tint :: nil)))) (Ethis (Tptr (Tnamed n11232))) (
                                      (Ecast Cl2r (Evar "other" (Tref (Qconst Tint)))) :: nil)) (Field (field_name.Id "level") false Tint))))) :: nil)) ::
                      (Sif None None
                        (Ebinop Bgt
                          (Ecast Cl2r (Evar "tmp" Tint))
                          (Ecast Cl2r (Evar "res" Tint)) Tbool)
                        (Sexpr
                          (Eassign (Evar "res" Tint)
                            (Ecast Cl2r (Evar "tmp" Tint)) Tint)) Sskip) :: nil))) ::
                (Sreturn_val
                  (Ecast Cl2r (Evar "res" Tint))) :: nil)))))).
