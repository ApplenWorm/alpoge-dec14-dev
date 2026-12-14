module
public import P.M47180
public import P.M00510

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem w698224 {M : PeriodPair} {m : ℕ} {a : w059957 M m} :
    a ∈ w476777 M m ↔ (a : ℂ) ∈ M.lattice :=
  Iff.rfl

private theorem w752665 (M : PeriodPair) (m : ℕ) (a : w059957 M m) :
    m • a ∈ w476777 M m := by
  rw [w698224]
  have h := a.2
  simp only [w059957, AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft] at h
  simpa [nsmul_eq_mul] using h

private theorem w172599 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hΔ : w027482 M = 1) :
    v ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
  have : ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
    apply Subtype.ext
    have w353514 : ((27 : K) : ℂ) = 27 := by norm_cast
    simpa [w027482, w353514] using hΔ
  rw [this, map_one]

theorem w678625 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (w738076 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : w059957 M m} (ha : (a : ℂ) ∉ M.lattice) :
    v (w322010 M K m a) ≤ 1 := by
  exact (w229463 M K hK hg₂ hg₃).v959814 v h2 hv₂ w738076 hm
    (w698224.not.2 ha) (w752665 M m a)

theorem w848633 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (w738076 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : w027482 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a b : w059957 M m}
    (ha : (a : ℂ) ∉ M.lattice) (hb : (b : ℂ) ∉ M.lattice) (hab : (a : ℂ) - b ∉ M.lattice)
    (hab' : (a : ℂ) + b ∉ M.lattice) : v (w322010 M K m a - w322010 M K m b) = 1 := by
  refine (w229463 M K hK hg₂ hg₃).w649966 v h2 hv₂ w738076
    (w172599 M K v hg₂ hg₃ hΔ) hm (w698224.not.2 ha)
    (w698224.not.2 hb) (w752665 M m a) (w752665 M m b) ?_ ?_
  · rw [w698224]; simpa using hab
  · rw [w698224]; simpa using hab'

theorem w341759 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (w738076 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : w027482 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : w059957 M m} (ha : (a : ℂ) ∉ M.lattice)
    (w536068 : 2 * (a : ℂ) ∉ M.lattice) : v (w915742 M K m a) = 1 := by
  refine (w229463 M K hK hg₂ hg₃).w520921 v h2 hv₂ w738076
    (w172599 M K v hg₂ hg₃ hΔ) hm (w698224.not.2 ha)
    (w752665 M m a) ?_
  rw [w698224]; simpa [two_mul] using w536068

theorem w868633 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (w738076 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : w027482 M = 1) {m : ℕ}
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : w059957 M m}
    (ha : (a : ℂ) ∉ M.lattice) (w536068 : 2 * (a : ℂ) ∈ M.lattice) :
    v (12 * w322010 M K m a ^ 2 - ⟨M.g₂, hg₂⟩) = 1 := by
  refine (w229463 M K hK hg₂ hg₃).w928725 v h2 hv₂ w738076
    (w172599 M K v hg₂ hg₃ hΔ) (w698224.not.2 ha) ?_
  rw [w698224]; simpa [two_mul] using w536068

end w387988.v622112
