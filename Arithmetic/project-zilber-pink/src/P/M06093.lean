import P.M57893

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.L
open Matrix Module

theorem w782889 (hc : Lie.w725101) (co : Lie.w264051) (w924829 : F.w311857) (w497427 : F.w973823) : F.w814132 := by
  intro D
  have A : ∀ U y, D.w496948 U y → ∃ U₀ ≤ U, D.v970510 U₀ y ∧ D.v460018 U₀ y = D.v460018 U y := fun U y h => by
    obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ w398963 U ⊓ D.pp y ≤ w398963 V ∧ ∀ U', D.Sub U' → w398963 U ⊓ D.pp y ≤ w398963 U' → V ≤ U' :=
      ⟨sInf {U' | D.Sub U' ∧ w398963 U ⊓ D.pp y ≤ w398963 U'}, w771077 fun _ => And.left, fun x a => w791294.2 fun _ b => b.2 a,
        fun U' a b => sInf_le ⟨a, b⟩⟩
    have h4 := h3 U h.2.1 inf_le_left
    have h5 : D.w496948 V y := ⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩
    refine ⟨V, h4, ⟨h5, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩,
      Set.Subset.antisymm (fun x a => ⟨a.1, w156905.2 h4 a.2⟩) fun x a => ⟨a.1, ?_⟩⟩
    obtain ⟨b, w747348, w583709⟩ := v724479 hc co h.1 a.1
    exact (w583709 _ (w383338 h1) (w922871 h5.2.2)).2 (h2 ⟨(w583709 _ (w383338 h.2.1) (w922871 h.2.2)).1 a.2, w747348⟩)
  refine fun U y => ⟨A U y, fun t => ?_⟩
  have C : ∀ U' y', D.w496948 U' y' → D.v460018 U y ⊆ D.v460018 U' y' → U ≤ U' := fun U' y' h s => by
    have m := s ⟨t.1.1, (sub_self y).symm ▸ zero_mem _⟩
    have N := w733777 t.1 ((w497427 D U' y' h).1 y m).1
    have k := ((w497427 D U y t.1).2.1 _ N fun x a => ⟨a.1, w442435.ge ⟨a.2, sub_sub_sub_cancel_right x y y' ▸
      sub_mem (s a).2 m.2⟩⟩).1
    exact t.2 U' h.2.1 ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (w156905.2 inf_le_left)) (by
      rw [w396689 t.1, w396689 N]; omega)).ge.trans (inf_le_left.trans (w156905.2 inf_le_right)))
  have d : D.w107538 U ≤ U := Submodule.span_le.2 fun z ⟨x, a, x', b, e⟩ => e ▸ t.1.2.1 x a x' b
  refine ⟨fun x a => ?_, d.antisymm (t.2 _ (fun x a z b => Submodule.subset_span ⟨x, d a, z, d b, rfl⟩) fun w a => ?_), C⟩
  · obtain ⟨V, h1, h2, h3⟩ := A U x ((w497427 D U y t.1).1 x a).1
    exact h1.antisymm (C V x h2.1 fun z b => h3.ge ⟨b.1, sub_sub_sub_cancel_right z x y ▸ sub_mem b.2 a.2⟩) ▸ h2
  · obtain ⟨c, c1, c2⟩ := (w924829 D U y t.1).2.2.1
    have v := w922871 t.1.2.2 w a.1
    have e := w796401.1 c2 _ v
    rw [mulVec_sub, sub_eq_zero, w605519, w769347 t.1.1 a.2, neg_neg] at e
    exact (congrArg (· ∈ w398963 (D.w107538 U)) e).mpr
      (w359305 (fun x a z b => by exact w663332 (Submodule.subset_span ⟨x, a, z, b, rfl⟩)) _ v c c1)

end w581521.L
