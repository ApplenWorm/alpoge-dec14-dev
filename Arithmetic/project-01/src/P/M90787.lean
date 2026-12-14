import P.M55684
import P.M23190

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w720699
open w439130.V.w214750.v126221 (subst)

namespace w675809

theorem w880605 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : w021680 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [w021680, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [w021680, subst] at hp ⊢ <;> rw [hp]

end w675809

open w675809 in
theorem w689544 : w675809 := by
  intro F γ ι K _ _ _ _ _ A φ c w929975 w970366 hφc T ρ xA x w827762 w579418 hx
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => w021680 w929975 xA (pderiv (.inr l.1) (ρ i.1))
  have w107972 : ∀ {S : Type} [Field S] [Algebra F S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = w021680 (algebraMap F S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [w880605, w284044]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [w107972, w377777]
    have e1 : (A.subtype ∘ w929975) = algebraMap F K ∘ c := funext w970366
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [w107972, w377777]
    have e1 : (φ ∘ w929975) = algebraMap F F ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext w827762
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → F) (a : ι → F),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have w030415 : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a w674706
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [w674706 i i.2, zero_mul]), zero_add]
  have w557112 : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, w573381, w353089⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have w961853 := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun w353089 ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply w573381; funext l
    simpa [dite_eq_right l.2] using congrFun w961853 l.1
  have w401108 : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply w557112; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨w579418, fun v w674706 w573381 => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero w401108 (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := w573381 i.1 i.2
    rw [w030415 v _ w674706] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact w674706 l hl
  · exact congrFun hw ⟨l, hl⟩

end w439130.v262029.v819083.w964330
