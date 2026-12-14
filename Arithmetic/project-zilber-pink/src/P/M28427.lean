import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.K.w542467
open Finset SignType MvPolynomial

def w219439 (B c : ℝ) : Prop := |c| ≤ B ∧ (c ≠ 0 → 1 ≤ B * |c|)
theorem w219439.mono {B B' c : ℝ} (h : w219439 B c) (l : B ≤ B') : w219439 B' c :=
  ⟨h.1.trans l, fun z => (h.2 z).trans (mul_le_mul_of_nonneg_right l (abs_nonneg c))⟩
theorem v202846 {B : ℝ} {c : ℕ → ℝ} (b : 1 ≤ B) (h : ∀ i, w219439 B (c i)) (N : ℕ) : ∃ s, ∀ u, 2 * B ^ 2 + 1 ≤ u →
    sign (∑ i ∈ range N, c i * u ^ i) = s ∧ w219439 (u ^ N) (∑ i ∈ range N, c i * u ^ i) := by
  induction N with
  | zero => exact ⟨0, fun u _ => by simp [w219439]⟩
  | succ N ih =>
  by_cases z : c N = 0
  · exact ih.imp fun s k u l => by
      rw [sum_range_succ, z, zero_mul, add_zero]
      exact ⟨(k u l).1, (k u l).2.mono (pow_le_pow_right₀ (by nlinarith) N.le_succ)⟩
  refine ⟨sign (c N), fun u l => ?_⟩
  have u1 : 1 ≤ u := by nlinarith
  have p := one_le_pow₀ (n := N) u1
  have g := geom_sum_mul u N
  have w586492 : 0 ≤ ∑ i ∈ range N, u ^ i := by positivity
  have t : |∑ i ∈ range N, c i * u ^ i| ≤ B * ∑ i ∈ range N, u ^ i := (abs_sum_le_sum_abs _ _).trans (mul_sum _ _ B ▸ sum_le_sum fun i _ => by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ i)]; exact mul_le_mul_of_nonneg_right (h i).1 (by positivity))
  obtain ⟨h1, h2⟩ := h N
  replace h2 := h2 z
  rw [sum_range_succ, pow_succ]
  generalize ∑ i ∈ range N, c i * u ^ i = x, ∑ i ∈ range N, u ^ i = G, u ^ N = U, c N = a at *
  have a0 := abs_pos.2 z
  have k : 2 * |x| ≤ |a| * U := by
    have : 2 * B ^ 2 * G ≤ U := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this a0.le, mul_le_mul_of_nonneg_right h2 (mul_nonneg (zero_le_one.trans b) w586492)]
  have e : |a * U| = |a| * U := by rw [abs_mul, abs_of_nonneg (zero_le_one.trans p)]
  have w456038 := abs_add_le x (a * U)
  have w475049 := abs_sub_abs_le_abs_add (a * U) x
  rw [add_comm (a * U), e] at w475049
  have q : |a| ≤ |a| * U := le_mul_of_one_le_right a0.le p
  have w918499 : 2 * B ≤ u := by nlinarith
  refine ⟨?_, by nlinarith, fun _ => h2.trans (le_trans (by nlinarith) (mul_le_mul_of_nonneg_right
    (w918499.trans (le_mul_of_one_le_left (by linarith) p)) (abs_nonneg _)))⟩
  rcases lt_or_gt_of_ne z with n | n
  · rw [abs_of_neg n] at k q; rw [sign_neg n, sign_neg (by linarith [le_abs_self x])]
  · rw [abs_of_pos n] at k q; rw [sign_pos n, sign_pos (by linarith [neg_abs_le x])]
theorem w481299 {ι κ : Type} [Fintype ι] {g : κ → ι → ℕ} (i : Function.Injective g) {s : Finset κ} {R : ℕ} (h : ∀ d, (∀ j, d j ≤ R) → ∃ k ∈ s, g k = d)
    {P : MvPolynomial ι ℝ} (l : P.totalDegree ≤ R) (x : ι → ℝ) :
    eval x P = ∑ k ∈ s, P.coeff (Finsupp.equivFunOnFinite.symm (g k)) * ∏ j, x j ^ g k j := by
  classical
  rw [eval_eq', sum_subset (s₂ := s.image (Finsupp.equivFunOnFinite.symm ∘ g)) (fun d m => mem_image.2
    ((h d fun j => (monomial_le_degreeOf j m).trans ((degreeOf_le_totalDegree P j).trans l)).imp fun k a => ⟨a.1, by simp [a.2]⟩))
    fun d _ m => by rw [notMem_support_iff.1 m, zero_mul], sum_image (Finsupp.equivFunOnFinite.symm.injective.comp i).injOn]
  rfl
variable {B : ℝ} {R : ℕ} (b : 1 ≤ B)
include b
theorem v122109 {P : MvPolynomial Unit ℝ} (l : P.totalDegree ≤ R) (h : ∀ m, w219439 B (P.coeff m)) :
    ∃ s, ∀ u, 2 * B ^ 2 + 1 ≤ u → sign (eval (fun _ => u) P) = s :=
  (v202846 b (fun i => h (Finsupp.equivFunOnFinite.symm fun _ => i)) (R + 1)).imp fun s k u a => by
    rw [w481299 (g := fun i _ => i) (fun _ _ e => congrFun e ()) (s := range (R + 1)) (fun d m => ⟨d (), mem_range_succ_iff.2 (m _), rfl⟩) l]
    simpa using (k u a).1
theorem v224196 {P : MvPolynomial (Unit ⊕ Unit) ℝ} (l : P.totalDegree ≤ R) (h : ∀ m, w219439 B (P.coeff m)) {t : ℝ} (c : 2 * B ^ 2 + 1 ≤ t) :
    ∃ s, ∀ u, t ^ (2 * R + 3) ≤ u → sign (eval (Sum.elim (fun _ => t) fun _ => u) P) = s := by
  have p : 1 ≤ t ^ (R + 1) := one_le_pow₀ (by nlinarith)
  refine (v202846 p (fun j => (v202846 b (fun i => h (Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => i) fun _ => j))) (R + 1)).elim
    fun _ k => (k t c).2) (R + 1)).imp fun s k u a => ?_
  rw [w481299 (g := fun p : ℕ × ℕ => Sum.elim (fun _ => p.2) fun _ => p.1) (fun _ _ e => Prod.ext (congrFun e (.inr ())) (congrFun e (.inl ())))
    (s := range (R + 1) ×ˢ range (R + 1)) (fun d m => ⟨(d (.inr ()), d (.inl ())), mem_product.2 ⟨mem_range_succ_iff.2 (m _),
      mem_range_succ_iff.2 (m _)⟩, funext fun j => by cases j <;> rfl⟩) l, sum_product]
  have : t ^ (2 * R + 3) = (t ^ (R + 1)) ^ 2 * t := by ring
  simpa [sum_mul, mul_assoc] using (k u (by nlinarith [one_le_pow₀ (n := 2) p, one_le_pow₀ (n := 2) b])).1
omit b
theorem w415079 (y : ℕ) : 2 * (y + 1) ^ 2 + 1 ≤ ack 3 y := by
  have : 2 * (y + 1) ^ 2 + 4 ≤ 2 ^ y * 8 := by
    induction y with
    | zero => norm_num
    | succ y ih => have := Nat.lt_two_pow_self (n := y); rw [pow_succ 2]; nlinarith
  rw [ack_three, pow_add]; omega
theorem w042049 (y : ℕ) : 2 ^ y ≤ ack 3 y := by have := Nat.one_le_two_pow (n := y); rw [ack_three, pow_add]; omega
theorem v799560 (R : ℕ) : 2 * (2 ^ 2 ^ R + 1) ^ 2 + 1 ≤ ack 6 R := by
  refine (w415079 _).trans (le_trans ?_ ((ack_succ_right_le_ack_succ_left 4 _).trans (ack_succ_right_le_ack_succ_left 5 R)))
  rw [ack_succ_succ, ack_succ_succ]
  exact ack_mono_right 3 ((w042049 _).trans (ack_mono_right 3 ((w042049 R).trans (ack_mono_left R (by norm_num)))))
theorem w531508 (R : ℕ) : 2 * ((ack 6)^[4] (R + 1) + 1) ^ 2 + 1 ≤ (ack 6)^[5] R := by
  have := (ack_strictMono_right 6).iterate 3 (show R + 1 < ack 6 R by have := add_lt_ack 6 R; omega)
  rw [Function.iterate_succ_apply (n := 4), Function.iterate_succ_apply' (n := 3), Function.iterate_succ_apply' (n := 3)]
  exact (w415079 _).trans ((ack_mono_left _ (by norm_num)).trans ((ack_succ_succ 5 _).ge.trans (ack_mono_right 6 this)))

end w399838.K.w542467
