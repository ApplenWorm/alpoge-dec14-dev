import P.M07462

section

noncomputable section

namespace w403962.w494645

open Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

theorem w685856.mono {c c' : ℝ} {a : WittVector p S} (h : w685856 p K n x c a) (hc : c ≤ c') :
    w685856 p K n x c' a :=
  fun j hj => w251555 p K n x (by gcongr) (h j hj)

variable (K n x) in
theorem w771484 (c : ℝ) : w685856 p K n x c 0 := by
  intro j _
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem w685856.v024840 {c : ℝ} {a : WittVector p S} (h : w685856 p K n x c a) :
    w685856 p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
    exact zero_mem _

variable [CharP K p]

theorem w433277 {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, w685856 p K n x c (f i)) : w685856 p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (w685856 p K n x c) (fun _ _ => w685856.add) (w771484 K n x _) h

theorem w685856.pow {c : ℕ} {a : WittVector p S} (ha : w685856 p K n x c a) (m : ℕ) :
    w685856 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using w756427 K n x 1
  | succ m ih =>
    rw [pow_succ, add_one_mul]
    exact ih.mul ha

theorem w685856.eval {c D : ℕ} (q : (WittVector p S)[X]) {θ : WittVector p S}
    (hq : ∀ m, w685856 p K n x c (q.coeff m)) (hθ : w685856 p K n x c θ)
    (hD : q.natDegree ≤ D) :
    w685856 p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine w433277 _ _ fun m hm => ((hq m).mul (hθ.pow m)).mono (Nat.cast_le.2 ?_)
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ (Finset.mem_range.1 hm)

end w403962.w494645
