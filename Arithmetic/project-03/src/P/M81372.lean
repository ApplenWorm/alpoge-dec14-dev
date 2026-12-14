module
public import P.M19231
public import P.M00413
import all P.M82621

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem w830643 {A : Matrix m n F} {v : m → F} {c : n → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (w438057 F J).size (A k l) ≤ G^[i] b) (w573381 : ∀ k, (w438057 F J).size (v k) ≤ G^[i] b)
    (hli : LinearIndependent F A.col) (h : A *ᵥ c = v) (l : n) : (w438057 F J).size (c l) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := w693691 A hli
  have hM : ∀ k l, (w438057 F J).size ((A.submatrix I id) k l) ≤ G^[i] b := fun k l => hA (I k) l
  have w406952 : A.submatrix I id *ᵥ c = v ∘ I := by
    funext k
    simpa [Matrix.mulVec, dotProduct] using congr_fun h (I k)
  have w652731 : (A.submatrix I id).cramer (v ∘ I) = (A.submatrix I id).det • c := by
    rw [← w406952, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have w005232 : c l = (A.submatrix I id).cramer (v ∘ I) l / (A.submatrix I id).det := by
    rw [w652731, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h₁ := (w438057 F J).w510871 hG hn hM (fun k => w573381 (I k)) l
  have h₂ := (w438057 F J).v743440 hG hn hM
  rw [w005232]
  exact hG.up ((w119515 _ _).trans (hG.v707039 h₁ h₂)) (by omega)

theorem w543328 {A : Matrix m n F} {v : m → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (w438057 F J).size (A k l) ≤ G^[i] b) (w573381 : ∀ k, (w438057 F J).size (v k) ≤ G^[i] b)
    (h : ∃ c, A *ᵥ c = v) : ∃ c : n → F, (∀ l, (w438057 F J).size (c l) ≤ G^[i + 5] b) ∧ A *ᵥ c = v := by
  classical
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨t, hli, hcols⟩ := w968790 A
  obtain ⟨y, hy⟩ := w527635 hcols hc₀
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hy' := w830643 hG ht (fun k l => hA k l) w573381 hli hy
  refine ⟨w684516 t y, fun l => ?_, by rw [w129757, hy]⟩
  by_cases hl : l ∈ t
  · simpa [w684516, hl] using hy' ⟨l, hl⟩
  · simp only [w684516, hl, dite_false]
    exact (w438057 F J).v827238 hG (i := i + 5) (b := b)

end w439130.w250134
