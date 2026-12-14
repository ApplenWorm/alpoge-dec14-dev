module
public import P.M16638

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 MvPolynomial

variable {ι : Type}

private def w681076 (q : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ q.support, (q.coeff a).natAbs

private theorem w957814 {q : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)} (h : q.support ⊆ s) :
    ∑ a ∈ s, (q.coeff a).natAbs = w681076 q := by
  refine (Finset.sum_subset h fun a _ ha => ?_).symm
  rw [MvPolynomial.mem_support_iff, not_not] at ha
  simp [ha]

private theorem w603815 (p q : MvPolynomial ι ℤ) : w681076 (p + q) ≤ w681076 p + w681076 q := by
  classical
  calc w681076 (p + q) = ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        (w957814 support_add).symm
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          rw [show (p + q).coeff a = p.coeff a + q.coeff a by simp]
          exact Int.natAbs_add_le _ _
    _ = w681076 p + w681076 q := by
        rw [Finset.sum_add_distrib, w957814 Finset.subset_union_left,
          w957814 Finset.subset_union_right]

private theorem w222737 {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℤ) :
    w681076 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w681076 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w681076]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w603815 _ _).trans (Nat.add_le_add_left ih _)

private theorem w608056 (m : ι →₀ ℕ) (c : ℤ) : w681076 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [w681076, hc]
  · simp [w681076, support_monomial, hc]

private theorem w034971 (p q : MvPolynomial ι ℤ) : w681076 (p * q) ≤ w681076 p * w681076 q := by
  have hpq : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [hpq]
  calc _ ≤ ∑ a ∈ p.support, w681076 (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) :=
        w222737 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, w681076 (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => w222737 _ _
    _ = ∑ a ∈ p.support, ∑ b ∈ q.support, (p.coeff a).natAbs * (q.coeff b).natAbs := by
        simp [w608056, Int.natAbs_mul]
    _ = w681076 p * w681076 q := by rw [w681076, w681076, Finset.sum_mul_sum]

private theorem w586498 {g h : ℕ} {q : MvPolynomial ι ℤ} (hq : v992012 g q) (hgh : g ≤ h) : v992012 h q :=
  ⟨hq.1.trans hgh, hq.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem w761376 (q : MvPolynomial ι ℤ) : v992012 (q.totalDegree + w681076 q) q :=
  ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩

private theorem w480969 {g : ℕ} {q : MvPolynomial ι ℤ} (hq : v992012 g q) : v992012 g (-q) := by
  refine ⟨by rw [totalDegree_neg]; exact hq.1, ?_⟩
  simpa [support_neg] using hq.2

private theorem w996726 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : v992012 g p) (hq : v992012 h q) :
    v992012 (g + h + 1) (p + q) := by
  refine ⟨(totalDegree_add p q).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)), ?_⟩
  have h1 : 2 ^ g ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ h ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (g + h + 1) = 2 ^ (g + h) * 2 := pow_succ _ _
  have := w603815 p q
  have := hp.2
  have := hq.2
  unfold w681076 at *
  omega

private theorem w248387 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : v992012 g p) (hq : v992012 h q) :
    v992012 (g + h) (p * q) := by
  refine ⟨(totalDegree_mul p q).trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  calc _ = w681076 (p * q) := rfl
    _ ≤ w681076 p * w681076 q := w034971 p q
    _ ≤ 2 ^ g * 2 ^ h := Nat.mul_le_mul hp.2 hq.2
    _ = 2 ^ (g + h) := (pow_add _ _ _).symm

def w001320 (q : MvPolynomial ι ℤ) : ℕ := sInf {g | v992012 g q}

theorem w299585 {g : ℕ} {q : MvPolynomial ι ℤ} : w001320 q ≤ g ↔ v992012 g q := by
  refine ⟨fun h => w586498 (Nat.sInf_mem (s := {g | v992012 g q}) ⟨_, w761376 q⟩) h, fun h => Nat.sInf_le h⟩

theorem w444654 : w001320 (0 : MvPolynomial ι ℤ) = 0 := by
  refine Nat.le_zero.mp (w299585.mpr ⟨by simp, by simp⟩)

theorem w534200 : w001320 (1 : MvPolynomial ι ℤ) = 0 := by
  classical
  refine Nat.le_zero.mp (w299585.mpr ⟨by simp, ?_⟩)
  rw [← C_1, support_C]
  simp

theorem w121710 (q : MvPolynomial ι ℤ) : w001320 (-q) = w001320 q := by
  refine le_antisymm (w299585.mpr (w480969 (w299585.mp le_rfl))) ?_
  refine w299585.mpr ?_
  simpa using w480969 (w299585.mp (le_refl (w001320 (-q))))

theorem w502332 (q r : MvPolynomial ι ℤ) : w001320 (q * r) ≤ w001320 q + w001320 r :=
  w299585.mpr (w248387 (w299585.mp le_rfl) (w299585.mp le_rfl))

theorem w928491 (q r : MvPolynomial ι ℤ) : w001320 (q + r) ≤ w001320 q + w001320 r + 1 :=
  w299585.mpr (w996726 (w299585.mp le_rfl) (w299585.mp le_rfl))

variable (ι) in
def w211514 : v100803 (MvPolynomial ι ℤ) where
  size := w001320
  size_zero := w444654
  size_one := w534200
  w745277 := w121710
  w838423 := w502332
  w704199 := w928491

theorem w861991 {g : ℕ} {q : MvPolynomial ι ℤ} : (w211514 ι).size q ≤ g ↔ v992012 g q :=
  w299585

theorem w696973 (l : ι) : (w211514 ι).size (X l) ≤ 1 := by
  classical
  refine w861991.mpr ⟨by rw [totalDegree_X], ?_⟩
  rw [X, support_monomial]
  simp

end w439130.w250134
