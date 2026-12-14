module
public import P.M14627
public import Q.M57844

@[expose] public section

noncomputable section
namespace w439130.w966260.v052606
open scoped ENNReal

theorem w283455 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (w944057 p) (Finsupp.equivFunOnFinite.symm a) = p * w548559.v174850.wt (w548559.w544706 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • w944057 p v) (fun _ => zero_smul ℕ _), w548559.v174850.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, w944057, w548559.w544706, pow_succ]
  ring

theorem w447205 (p : ℕ) {s m : ℕ} (i : Fin s) (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (w125640 p i) (Finsupp.equivFunOnFinite.symm a) = p * w548559.v174850.wt (w548559.w587820 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • w125640 p i v) (fun _ => zero_smul ℕ _), w548559.v174850.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, w125640, w548559.w587820]
  split_ifs <;> ring

theorem w612558 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    w234217 p (m := m + 1) x A =
      w548559.v296260 (n := s) (m := m) (x ^ p) (w548559.w544706 p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold w234217 w548559.v296260
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, w283455, pow_mul]
  · simp only [h, ↓reduceIte]

theorem w743926 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * w234217 p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (w125640 p i) b) ≤
      2 * 2 ^ h * w234217 p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [w612558, w612558, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * w548559.v296260 ((z ^ p) ^ 2) (w548559.w544706 p)
        (fun a => K < Finsupp.weight (w125640 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * w548559.v296260 ((z ^ p) ^ 2) (w548559.w544706 p) (fun a => 2 * u * p ^ m < a.wt (w548559.w587820 p i)) := by
        gcongr
        refine w548559.v028199.w599539 _ _ fun a ha => ?_
        rw [w447205] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := w548559.w373365 hp hz' hh i

theorem w061952 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * w234217 p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (w125640 p i) b) ≤
      4 * w234217 p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with w080598
  have hz2 : z ^ 2 = x := by
    rw [w080598, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := w743926 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := w234217 p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (w125640 p i) b)
  set Z := w234217 p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have w713276 : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right w713276 hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end w439130.w966260.v052606

theorem w439130.w966260.v052606.w320995 : ∀ (p : ℕ) [Fact p.Prime], w439130.w966260.v052606.w317964 p := by
  intro p _ s l x _ _ _ hx i y
  refine w439130.w966260.v052606.w061952 p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
