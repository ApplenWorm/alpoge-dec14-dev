module
public import P.M48696

@[expose] public section

noncomputable section
namespace w439130.w250134
open w563048.V w655421 Polynomial w274735
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A] [CharP K p]

namespace w794575
variable (M : w794575 p k K A) (E : α → A) (P : v921748 k K)

omit [CharP K p] in
def w611105 (u : A) : Prop :=
  M.red u ≠ 0 ∧ ∀ φ : M.Lift, M.v024771 E P φ → P.1 (φ.v645221 u / M.red u ^ p) ≤ WithZero.exp (p : ℤ)

variable {M E P} {u v : A}

private theorem w522154 (φ : M.Lift) : φ.v645221 1 = 0 := by
  have h := φ.w287647 1 1
  rw [mul_one, map_one, one_pow, one_mul] at h
  linear_combination -h

private theorem w195508 (φ : M.Lift) (hu : M.red u ≠ 0) (w573381 : M.red v ≠ 0) :
    φ.v645221 (u * v) / M.red (u * v) ^ p = φ.v645221 u / M.red u ^ p + φ.v645221 v / M.red v ^ p := by
  rw [φ.w287647, map_mul, mul_pow]
  field_simp
  ring

theorem w420706 : M.w611105 E P 1 := by
  refine ⟨by simp, fun φ _ => ?_⟩
  simp [w522154]

theorem w611105.mul (hu : M.w611105 E P u) (w573381 : M.w611105 E P v) : M.w611105 E P (u * v) := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero hu.1 w573381.1, fun φ hφ => ?_⟩
  rw [w195508 φ hu.1 w573381.1]
  exact (Valuation.map_add _ _ _).trans (max_le (hu.2 φ hφ) (w573381.2 φ hφ))

theorem w611105.pow (hu : M.w611105 E P u) (n : ℕ) : M.w611105 E P (u ^ n) := by
  induction n with
  | zero => simpa using w420706
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem w793529 {ι : Type} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, M.w611105 E P (f i)) :
    M.w611105 E P (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ ha hb => ha.mul hb) w420706 h

theorem w611105.v058612 (w573381 : M.w611105 E P v) (h : M.w611105 E P (u * v)) : M.w611105 E P u := by
  have hu : M.red u ≠ 0 := fun h0 => h.1 (by rw [map_mul, h0, zero_mul])
  refine ⟨hu, fun φ hφ => ?_⟩
  have he := w195508 φ hu w573381.1
  rw [← sub_eq_iff_eq_add.2 he]
  exact (Valuation.map_sub _ _ _).trans (max_le (h.2 φ hφ) (w573381.2 φ hφ))

omit [CharP K p] in
theorem w428459 (hu : u ∈ M.w557198 E P) (h0 : M.red u ≠ 0) (h1 : P.v121985 (M.red u) ≤ 1) :
    M.w611105 E P u := by
  refine ⟨h0, fun φ hφ => ?_⟩
  have hle := ((w516121.1 hu) φ hφ).2
  rw [map_div₀, map_pow, v921748.w719894 P h0, div_le_iff₀ (pow_pos (zero_lt_iff.2 WithZero.exp_ne_zero) _),
    ← WithZero.exp_nsmul, ← WithZero.exp_add]
  refine hle.trans ?_
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul]
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  nlinarith

theorem w502175 {D N Z : A} {e : ℕ} (h : u * D = N * Z ^ e) (hD : D ∈ M.w557198 E P)
    (hD1 : P.1 (M.red D) = 1) (hN : N ∈ M.w557198 E P) (hN1 : P.1 (M.red N) = 1)
    (w512847 : Z ∈ M.w557198 E P) (w019127 : M.red Z ≠ 0) (w081952 : P.v121985 (M.red Z) ≤ 1) : M.w611105 E P u := by
  have unit {w : A} (hw : w ∈ M.w557198 E P) (hw1 : P.1 (M.red w) = 1) : M.w611105 E P w :=
    w428459 hw (fun h => by simp [h] at hw1) (by simp [v921748.v121985, hw1])
  refine (unit hD hD1).v058612 ?_
  rw [h]
  exact (unit hN hN1).mul ((w428459 w512847 w019127 w081952).pow e)

omit [Fact p.Prime] [CharP K p] in
private theorem w034843 {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    have ha : P.1 (algebraMap k K a) ≤ 1 := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · rw [P.2.2 a ha]
    exact mul_le_one' ha (pow_le_one' ht n)

theorem w019970 {w : A} (huw : u * w = 1) (hw : w ∈ M.w557198 E P) (hw1 : P.1 (M.red w) < 1)
    (w463900 : M.w611105 E P w) {π : (w274735 p k)[X]} (hπ : π.Monic) : M.w611105 E P (aeval u π) := by
  let : Invertible u := ⟨w, by rw [mul_comm, huw], huw⟩
  have w501435 : aeval u π * w ^ π.natDegree = aeval w π.reverse := by
    have h := eval₂_reverse_mul_pow (algebraMap (w274735 p k) A) u π
    rw [← aeval_def, ← aeval_def, show (⅟u : A) = w from rfl] at h
    rw [← h, mul_assoc, ← mul_pow, huw, one_pow, mul_one]
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := π.reverse)
  rw [coeff_zero_reverse, hπ.leadingCoeff, sub_eq_iff_eq_add] at hq
  have hR : aeval w π.reverse = 1 + w * aeval w q := by
    rw [hq, map_add, map_mul, aeval_X, map_one, map_one, add_comm]
  have hmem : aeval w π.reverse ∈ M.w557198 E P :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hw) (aeval_mem_adjoin_singleton _ _)
  have hv1 : P.1 (M.red (aeval w π.reverse)) = 1 := by
    rw [hR, map_add, map_one, map_mul]
    refine Valuation.map_one_add_of_lt _ ?_
    rw [map_mul, w345017]
    calc P.1 (M.red w) * P.1 (aeval (M.red w) (q.map w038842)) ≤ P.1 (M.red w) * 1 :=
          mul_le_mul_right (w034843 hw1.le _) _
      _ < 1 := by rwa [mul_one]
  have w594416 : M.w611105 E P (aeval w π.reverse) :=
    w428459 hmem (fun h => by simp [h] at hv1) (by simp [v921748.v121985, hv1])
  exact (w463900.pow _).v058612 (w501435 ▸ w594416)

theorem w611105.v905599 [IsAlgClosed k] [w523590 k K] (hx : w903725 k M.v929462) (hu : M.w611105 E P u)
    (w472461 : ((P.v121985 (M.red u) : ℤ) : k) ≠ 0) (hex : ∃ φ : M.Lift, M.v024771 E P φ) {ψ : M.Lift}
    (hψ : ψ.v645221 u = 0) : M.v024771 E P ψ := by
  obtain ⟨φ, hφ⟩ := hex
  have hd := w024825 hx P w472461
  have w961853 : P.1 (M.red u) ≠ 0 := by simpa using hu.1
  refine hφ.w706475 hx (u := u) (fun h => ?_) ?_ hψ
  · rw [h, map_zero, eq_comm, mul_eq_zero] at hd
    exact hd.elim w961853 WithZero.exp_ne_zero
  · have hl := hu.2 φ hφ
    rw [map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 w961853) _)] at hl
    refine hl.trans (le_of_eq ?_)
    rw [hd, mul_pow, mul_comm (WithZero.exp (p : ℤ)), mul_assoc, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 2
    simp only [nsmul_eq_mul]
    ring

end w794575
end w439130.w250134
