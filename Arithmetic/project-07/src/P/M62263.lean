module
public import P.M04836

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Field.v155653
open MvPolynomial
open w439130.V w439130.V.w618655 w439130.V.w618655.Field
open Fintype (card)

namespace w377757

theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, w713276, ⟨w795580, hsum⟩, w000881⟩ := h
  exact ⟨H, w713276, ⟨w795580.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, w000881⟩

theorem v190449 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega : 1 < b + 2)))
  exact (h1.trans_le (hG.2 b)).le

theorem w261185 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : G (G b) ≤ G^[5] b := by
  have hm : Monotone G^[2] := hG.1.iterate 2
  have h3 : b ≤ G^[3] b := by
    have h := v190449 hG b
    have h' := v190449 hG (G b)
    have h'' := v190449 hG (G (G b))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
    omega
  have h := hm h3
  rw [← Function.iterate_add_apply] at h
  simpa using h

def w405778 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (s : σ) : σ ⊕ ν → K :=
  Sum.elim (fun t => if s = t then 1 else 0)
    (-((Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))⁻¹.mulVec fun i => aeval x (pderiv (.inl s) (ρ i))))

theorem w602308 {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (h0 : ∀ i, aeval x (ρ i) = 0)
    (w557112 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) :
    v732650 ρ x (w405778 ρ x) := by
  refine ⟨h0, w557112, fun s t => rfl, fun s i => ?_⟩
  set M : Matrix ν ν K := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hM
  set b : ν → K := fun i => aeval x (pderiv (.inl s) (ρ i)) with hb
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 w557112)
  have w975856 : M.mulVec (-(M⁻¹.mulVec b)) = -b := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hi := congrFun w975856 i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, Matrix.of_apply] at hi
  rw [Fintype.sum_sum_type]
  simp only [w405778, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∑ j, (-(M⁻¹.mulVec b)) j * aeval x (pderiv (.inr j) (ρ i)) = -b i := by
    rw [← hi]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, hb]; ring

end w377757

open w377757 in
theorem w167595 : w903927 := by
  intro G hG hL hT g σ ν _ _ _ _ ρ S X c' x' hcard hρ hS h0 w557112
  let E : w198150 := { K := X.K, τ := S.U ⊕ S.T, y := S.v456095 c' (x' ∘ .inl), indep := hS.indep }
  have w573381 := w602308 ρ x' h0 w557112
  obtain ⟨-, hq, w513829⟩ := hT g σ ν X.K ρ x' _ hcard hρ w573381
  have hx : ∀ l, w854558 (G g) E.y (x' l) := hS.size.2.1
  have hR := fun z (h : w913216 (G g) x' z) => (hL.2.1 E (G g) (σ ⊕ ν)).1 x' z hx h
  refine ⟨w405778 ρ x', w573381, fun s l => ?_, fun I => ?_⟩
  · exact w968506 (hR _ (hq s l)) (w261185 hG g)
  · exact w968506 (hR _ (w513829 I)) (w261185 hG g)

end w439130.v262029.w374723.Field.v155653
