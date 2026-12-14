module
public import Q.M43683
public import Q.M28486

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

namespace w786859
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def w585824 (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (w961203 p i0 v : ℤ) - ∑ i, (e i : ℤ) * (w579066 i v : ℤ)

theorem w495409 (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (w585824 p e i0) a =
      (Finsupp.weight (w961203 p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (w579066 i) a : ℤ) := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, w585824, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, Nat.cast_sum, Finset.mul_sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem w559643 (e : Fin n → ℕ) (i0 i : Fin n) : w585824 p e i0 (i, 0) = -(e i : ℤ) := by
  simp [w585824, w961203, w579066, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
theorem w558899 (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (w573381 : v.2 ≠ 0) :
    w585824 p e i0 v = (w961203 p i0 v : ℤ) := by
  have h : ∀ i : Fin n, w579066 i v = 0 := fun i => if_neg fun h => w573381 (by rw [h])
  simp [w585824, h]
theorem v233583 {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : w560912 K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : v052606 B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (w512847 : w265716 Φ 0 m Z) (w019127 : Z.coeff 0 = τ) (hS : ∀ i, w265716 Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, w265716 Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (v089970 (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, w931535, w500833⟩ := w345638 hΦ he hE w512847 w019127 hS hS0 hη
  have hsupp := w548073 (fun i => w578063 m e i0 i) (B' b) hP.supp
  rw [w480998 hP.supp (fun i => w325968 (B' b) w500833 i)]
  have hy : aeval y (ev k (v089970 (B' b) (w667821 p e i0 (X : V n → MvPolynomial (V n) k))) P) =
      ev k (v089970 (B' b) (w667821 p e i0 y)) P := by
    rw [w968919]
    refine congrArg (fun z => ev k z P) (funext fun i => ?_)
    rw [v252849]
    refine congrArg (fun z => v089970 (B' b) z i) (funext fun i' => ?_)
    rw [w126144]
    simp
  rw [← hy]
  refine w560912.w380315 Φ hΦ.mono hk (w585824 p e i0) y _ _ ?_ ?_
  · intro v w573381
    have w291978 : v.2 ≤ m := (mem_supported.1 hsupp) w573381
    rcases v with ⟨i, j⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [w559643]; exact hy0 i
    · rw [w558899 e i0 (i, j) hj.ne']; exact w931535 i j hj w291978
  · intro a ha
    have hlo := fun i => hP.lo b e i0 i a ha
    have hpo : (Finsupp.weight (w961203 p i0) a : ℤ) ≤ μ₂ + 2 * T * ∑ i, (e i : ℤ) := by
      exact_mod_cast hP.pole b e i0 a ha
    have hsum : (μ₁ : ℤ) * ∑ i, (e i : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (w579066 i) a : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo i) (by positivity)
    rw [w495409]
    push_cast [Nat.cast_sub hM]
    linarith
end w786859

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end w548559
