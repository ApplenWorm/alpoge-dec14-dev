import P.M57893

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.L
open Matrix Module

theorem w354120 {n : ℕ} (L : w148367 n) {R : Type} [Field R] (U : Submodule R (w295602 n R)) :
    ∃ N : Submodule R (w295602 n R), Lie.Sub L N ∧ ∀ z, z ∈ N ↔ ∀ x ∈ U, ad L R z *ᵥ x ∈ U :=
  ⟨⟨⟨⟨{z | ∀ x ∈ U, ad L R z *ᵥ x ∈ U}, fun a b x c => by
      rw [w512220, add_mulVec]; exact add_mem (a x c) (b x c)⟩, fun x c => by
      rw [w611040, zero_mulVec]; exact zero_mem _⟩, fun t z a x c => by
      rw [w758509, smul_mulVec]; exact U.smul_mem t (a x c)⟩, fun z a w b x c =>
    (congrArg (· ∈ U) (eq_sub_of_add_eq (v511422 z w x).symm)).mpr (sub_mem (a _ (b x c)) (b _ (a x c))), fun _ => Iff.rfl⟩

theorem w693308 (hc : Lie.w725101) (co : Lie.w264051) (w924829 : F.w311857) : F.w753698 := by
  refine fun D U y => ⟨fun h => ⟨fun x a => ⟨a.1, h.2.1, sub_add_cancel x y ▸ add_mem a.2 h.2.2⟩, Nat.div_le_div_right
    (Submodule.finrank_mono (inf_le_inf_right _ (w156905.2 (sInf_le h.2)))), fun x a _ => ⟨a.1, ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨b, w747348, w583709⟩ := v724479 hc co h.1 a.1
    obtain ⟨N, w966260, N2⟩ := w354120 D.L (w398963 U)
    have s := w383338 h.2.1 y h.2.2
    have k := s _ ((N2 b).1 ((w583709 N w966260 (w966260 y ((N2 y).2 s))).1 (sub_mem ((N2 x).2 (w922871 a.2.2)) ((N2 y).2 s))) y h.2.2)
    rw [Lie.w059037, w605519 b, mulVec_neg, w769347 h.1 w747348, neg_neg] at k
    exact (w583709 _ (w383338 h.2.1) s).2 k
  obtain ⟨N, w966260, N2⟩ := w354120 D.L U
  have M := w958473 h.1
  have m : D.v804134 y ≤ N := sInf_le ⟨w966260, w990276.2 fun φ => (N2 _).2 fun x a => w194913 φ y x ▸ w990276.1 (h.2.2 x a) φ⟩
  have A : D.w668408 (U ⊔ D.v804134 y) y := ⟨h.1, fun x a z b => by
    obtain ⟨x, x1, x', w838305, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨z, w617143, z', w020316, rfl⟩ := Submodule.mem_sup.1 b
    rw [w512220, add_mulVec, mulVec_add, mulVec_add, ← add_assoc, w605519 x z']
    exact Submodule.add_mem_sup (add_mem (add_mem (h.2.1 x x1 z w617143) (neg_mem ((N2 _).1 (m w020316) x x1)))
      ((N2 _).1 (m w838305) z w617143)) (M.2.1 x' w838305 z' w020316), w156905.2 le_sup_right M.2.2⟩
  have I := w733777 h (w115923 M)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (w398963 U ⊓ D.pp y) (w398963 (D.v804134 y) ⊓ D.pp y)
  rw [← inf_inf_distrib_right, ← w442435, le_antisymm (sup_le (inf_le_inf_right (D.pp y) (w156905.2 (le_sup_left (b := D.v804134 y))))
    (inf_le_inf_right _ (w156905.2 le_sup_right))) fun w a => ?_, w396689 (w115923 A), w396689 I,
    w396689 h, w396689 (w115923 M), ← (w924829 D _ y I).2.2.2.2.2.2.1, w063846.slice, w227722, inf_inf_distrib_right] at e
  · exact ⟨A, by unfold w063846.sd w063846.slice; omega⟩
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (w384980.le a.1)
  rw [← neg_mem_iff, ← w769347 h.1 a.2, mulVec_add, mulVec_add]
  exact Submodule.add_mem_sup ⟨w922871 h.2.2 _ (w922871 h.2.2 u u1), _, rfl⟩
    ⟨w922871 (w115923 M).2.2 _ (w922871 (w115923 M).2.2 v v1), _, rfl⟩

end w581521.L
