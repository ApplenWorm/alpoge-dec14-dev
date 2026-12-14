module

public import P.M34014
public import P.M27881
public import P.M65867
public import P.M21443

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388

namespace w529491

variable {p : ℕ} [Fact p.Prime]

theorem w184056 {A : Type} [Fintype A] (r : A → v608917 p) (l : ℕ) :
    w102906 r l = ∑ k, if w585325 A k = l then r k else 0 := by
  unfold w102906
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem w088090 {A : Type} [Fintype A] (r : A → v608917 p) : w102906 r 0 = 0 := by
  rw [w184056]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : w585325 A k ≠ 0 := by simp [w585325]
  simp [this]

theorem w735014 {A : Type} [Fintype A] (r : A → v608917 p) (k : A) : w102906 r (w585325 A k) = r k := by
  rw [w184056, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(w585325 A).injective.ne hb]
  · simp

theorem w533038 {A : Type} [Fintype A] (n : ℕ) (r r' : A → v608917 p)
    (h : ∀ k, (p : v608917 p) ^ n ∣ r k - r' k) : (w102906 r).v341837 n (w102906 r') := by
  intro l
  rw [w184056, w184056, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem w823212 {A σ : Type} [Fintype A] {w : Matrix σ A (v608917 p)} (hw : w012146 w) (α : σ) :
    (w102906 (w α)).v522967 := by
  have w713276 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp w713276
  exact ⟨w585325 A l, by rw [w735014]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end w529491

open w529491 in
theorem w529553 : w529491 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have w706694 : ∀ α (j : Fin (m + 1)), R.Λ.line (w102906 (w α)) ((j : ℕ) + 1) =
      R.Λ.line (w102906 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (w088090 _) (w088090 _) (w823212 hw α) (by omega)
      (w533038 _ _ _ (hc α))
  unfold w575309
  simp only [w706694]

end w920300.w296662.w565755
