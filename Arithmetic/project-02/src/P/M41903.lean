module
public import P.M27645

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v477383
open MvPolynomial w439130.V.w618655 Matrix
open Fintype (card)

namespace w199437

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem w760376 (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem w441202 {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, v992012 g (M i k)) (hb : ∀ i, v992012 g (b i)) (i k : ι) :
    v992012 g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem w975226 (hL : w450958) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (hM : ∀ i k, v992012 g (M i k)) :
    v992012 ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem v121621 (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, w573381, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact w573381 (hA v hAv)

theorem w985049 (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end w199437

open w199437 in
theorem v479796 : w199437 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, w975226 hL _ (w441202 M b j hM hb), w975226 hL M hM, ?_, ?_⟩
  · rw [w760376]
    exact v121621 A hA
  · rw [w760376, w760376, Matrix.map_updateCol]
    exact w985049 A _ y hA (by rw [hmul]; ext i; exact hy i) j

end w439130.v262029.w988133.v477383
