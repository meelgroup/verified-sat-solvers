From skylabs.prelude Require Import base.
From skylabs.iris.extra.proofmode Require Import proofmode.
From skylabs.lang.cpp Require Import compile logic notations.
From CaDiCaLVerif.ast Require Import cadical_stock_queue_caller_cpp.

Definition level := Tnamed "CaDiCaL::Level"%cpp_name.
Definition allocator := Tnamed (Ninst "std::__1::allocator"%cpp_name [Atype level]).
Definition split := Ninst "std::__1::__split_buffer"%cpp_name [Atype level; Atype (Tref allocator)].
Definition capacity_field := Nfirst_child "__cap_".
Definition capacity_record := Nscoped split capacity_field.
Definition ctor_name := Nscoped split (Nctor [Tulong; Tulong; Tref allocator]).
Definition tu := cadical_stock_queue_caller_cpp.Decision.source.

Definition stock_initializers :=
  match tu.(symbols) !! ctor_name with
  | Some (Oconstructor ctor) =>
    match ctor.(c_body) with Some (UserDefined (inits, _)) => inits | _ => [] end
  | _ => []
  end.
Definition stock_capacity_fields :=
  match tu.(types) !! capacity_record with
  | Some (Gstruct layout) => layout.(s_fields)
  | _ => []
  end.

Example stock_direct_child_initializers :
  map init_path (omap (rebase_indirect_member capacity_field capacity_record stock_capacity_fields)
    stock_initializers) = map InitField (map mem_name stock_capacity_fields) /\
  length stock_initializers = 4%nat.
Proof. vm_compute. split; reflexivity. Qed.

Example reject_unknown_member :
  rebase_indirect_member capacity_field capacity_record stock_capacity_fields
    (Build_Initializer (InitIndirect [(capacity_field, capacity_record)] (field_name.Id "missing"))
      (Eint 0 Tint)) = None.
Proof. vm_compute. reflexivity. Qed.

Example reject_nested_member :
  rebase_indirect_member capacity_field capacity_record stock_capacity_fields
    (Build_Initializer (InitIndirect [(capacity_field, capacity_record); (capacity_field, capacity_record)]
      (field_name.Id "__cap_")) (Eint 0 Tint)) = None.
Proof. vm_compute. reflexivity. Qed.

Definition stock_capacity_layout :=
  match tu.(types) !! capacity_record with
  | Some (Gstruct layout) => layout
  | _ => Build_Struct [] [] [] [] (Nscoped capacity_record Ndtor) false None POD 1 1
  end.

Lemma stock_capacity_layout_in_tu :
  tu.(types) !! capacity_record = Some (Gstruct stock_capacity_layout).
Proof. vm_compute. reflexivity. Qed.

Definition stock_capacity_member :=
  mkMember capacity_field (Tnamed capacity_record) false None (Build_LayoutInfo 192).

Definition stock_direct_initializers :=
  zip_with (fun f i => Build_Initializer (InitField f.(mem_name)) i.(init_init))
    stock_capacity_fields stock_initializers.

Section CapacityInitializerRule.
  Context `{Σ : cpp_logic} {σ : genv}.

  Example stock_capacity_rule ρ (this : ptr) (Q : epred) :
    tu ⊧ σ ->
    let record := this ,, _field (Field split capacity_field) in
    wpi_indirect_member tu ρ split this stock_capacity_member stock_initializers Q =
      ((record |-> svalid_members capacity_record
        ((fun f => (f.(mem_name), f.(mem_type))) <$> stock_capacity_fields)) -*
       wp_init_identity record tu capacity_record
         (wpi_members_with tu ρ (wpi_unsupported_member capacity_record) capacity_record record
           stock_direct_initializers stock_capacity_fields
           (record |-> structR capacity_record 1$m -* Q)))%I.
  Proof.
    intros Hmodel record.
    pose proof (sub_module_preserves_gstruct _ _ _ _ (genv_compat_submodule _ _ Hmodel)
      stock_capacity_layout_in_tu) as Hlayout.
    unfold wpi_indirect_member. cbn [stock_capacity_member mem_name mem_type capacity_field].
    rewrite Hlayout. reflexivity.
  Qed.
End CapacityInitializerRule.
