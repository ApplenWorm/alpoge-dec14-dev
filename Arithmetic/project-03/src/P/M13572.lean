module
public import P.M81372
import all P.M82621

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem w464635 {A : Matrix m n F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (w438057 F J).size (A k l) ≤ G^[i] b) :
    ∃ z : n → n → F, (∀ a l, (w438057 F J).size (z a l) ≤ G^[i + 7] b) ∧
      ∀ c, A *ᵥ c = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  classical
  obtain ⟨t, hli, hcol⟩ := w968790 A
  set B := A.submatrix id ((↑) : t → n)
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hB : ∀ k l, (w438057 F J).size (B k l) ≤ G^[i] b := fun k l => hA k l
  choose y hy using hcol
  have w740289 : ∀ a l, (w438057 F J).size (y a l) ≤ G^[i + 5] b := fun a l =>
    w830643 hG ht hB (fun k => hA k a) hli (hy a) l
  refine ⟨fun a => Pi.single a 1 - w684516 t (y a), fun a l => ?_, fun x => ?_⟩
  · have h1 : (w438057 F J).size ((Pi.single a (1 : F) : n → F) l) ≤ G^[i + 5] b := by
      by_cases hl : l = a
      · subst hl
        simp
      · simp [hl]
    have h2 : (w438057 F J).size (w684516 t (y a) l) ≤ G^[i + 5] b := by
      by_cases hl : l ∈ t
      · simpa [w684516, hl] using w740289 a ⟨l, hl⟩
      · simp [w684516, hl]
    exact hG.up ((w438057 F J).v796781 hG h1 h2) (by omega)
  constructor
  · intro hx
    have h0 : ∑ a, x a • y a = 0 := mulVec_injective_iff.mpr hli (by
      rw [Matrix.mulVec_sum, Matrix.mulVec_zero, ← hx, w595462 A]
      simp [Matrix.mulVec_smul, hy])
    have he : ∑ a, x a • w684516 t (y a) = 0 := by
      funext k
      by_cases hk : k ∈ t
      · simpa [w684516, hk, Finset.sum_apply] using congr_fun h0 ⟨k, hk⟩
      · simp [w684516, hk]
    have hx' : x = ∑ a, x a • (Pi.single a 1 - w684516 t (y a)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, he, sub_zero]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro hx
    have hle : Submodule.span F (Set.range fun a => (Pi.single a 1 - w684516 t (y a) : n → F)) ≤
        LinearMap.ker A.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp [Matrix.mulVec_sub, w129757, hy, B]
    simpa using hle hx

end w439130.w250134
