import Mathlib
import P.M35830
set_option autoImplicit false

noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open MeasureTheory Metric

theorem w249610 {n : ℕ} (L : w148367 n) (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have hj : ∀ i j a b, (∑ l, ((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) -
      ∑ l, ((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R) = ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i j a b
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M a b : ℤ) : R)) (L.jac i j)
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    push_cast at h
    exact h
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  have e1 : ∀ l, (∑ i, x i * ((L.c i a l : ℤ) : R)) * (∑ j, y j * ((L.c j l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ l, (∑ j, y j * ((L.c j a l : ℤ) : R)) * (∑ i, x i * ((L.c i l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2]
  rw [Finset.sum_comm (f := fun l i => ∑ j, x i * y j * _), Finset.sum_comm (f := fun l i => ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)))]
  rw [← Finset.sum_sub_distrib]
  have w694113 : ∀ i, (∑ l, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R))) -
      ∑ l, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) =
      ∑ j, x i * y j * ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_comm (f := fun l j => x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hj]
  simp only [w694113]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc (∑ k, ∑ j, ∑ i, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R))
      = ∑ k, ∑ i, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring

section w118964
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)

theorem w373939 (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) = I • ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_neg, mulVec_smul, mulVec_add, h3,
    Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem w575719 (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) = -I • (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, mulVec_smul, h3,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_smul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem w063493 (v : Fin n → ℂ) (h : A *ᵥ v = I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (-v j) * I_sq

theorem w651449 (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : ((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.neg_apply]
  linear_combination (-v j) * I_sq

theorem w335614 (v : Fin n → ℂ) (h : A *ᵥ v = 0) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  simp [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h]

theorem w844311 (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.zero_apply]
  ring

end w118964

section w907548
variable (D : w063846)

theorem w324910 (y : w295602 D.n ℝ) : ad D.L ℂ (v337716 y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext a b
  simp [ad, Matrix.sum_apply, v337716]

theorem w601948 {y : w295602 D.n ℝ} (hy : y ∈ w715738 D.L) : D.w046811 y ^ 3 = -D.w046811 y := by
  have h : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := hy.1
  show ad D.L ℂ (v337716 y) ^ 3 = -ad D.L ℂ (v337716 y)
  rw [w324910, ← map_pow, h, map_neg]

theorem w134270 {n : ℕ} (L : w148367 n) (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem w731578 {n : ℕ} (L : w148367 n) (x : Fin n → ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.zero_apply]
  have e : ∑ j, (∑ i, x i * ((L.c i k j : ℤ) : ℂ)) * x j = ∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have hS : (∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ)) = -∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  linear_combination hS / 2

theorem w782133 {y : w295602 D.n ℝ} (hy : y ∈ w715738 D.L) (v : w295602 D.n ℂ) :
    D.pm y *ᵥ (D.pm y *ᵥ v) = D.pm y *ᵥ v :=
  w651449 (D.w046811 y) _ (w575719 (D.w046811 y) (w601948 D hy) v)

theorem w127578 {x : w295602 D.n ℝ} (hx : x ∈ w715738 D.L) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := by
  have i0 := w782133 D D.mem
  have w899098 := w782133 D hx
  set w828684 := D.pm D.y₀ with w307765
  set w430436 := D.pm x with hQx
  set T := w430436 * w828684 + (1 - w430436) * (1 - w828684) with hT
  set c := v337716 D.y₀
  set u := T⁻¹ *ᵥ (w430436 *ᵥ c) with hu
  suffices hu' : w828684 *ᵥ u = u by
    show w828684 *ᵥ (I • u) = I • u
    rw [mulVec_smul, hu']
  by_cases w416322 : IsUnit T.det
  · have w000959 : T *ᵥ u = w430436 *ᵥ c := by
      rw [hu, mulVec_mulVec, mul_nonsing_inv _ w416322, one_mulVec]
    set a := w828684 *ᵥ u with ha
    set w := u - a with hw
    have w244107 : w430436 *ᵥ a + (w - w430436 *ᵥ w) = w430436 *ᵥ c := by
      rw [← w000959, hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
    have hQa : w430436 *ᵥ a = w430436 *ᵥ c := by
      have := congrArg (w430436 *ᵥ ·) w244107
      simp only [mulVec_add, mulVec_sub, w899098] at this
      simpa using this
    have h1 : w - w430436 *ᵥ w = 0 := by
      have := w244107; rw [hQa] at this; simpa using this
    have w662433 : w828684 *ᵥ w = 0 := by rw [hw, mulVec_sub, ha, i0, sub_self]
    have w600426 : T *ᵥ w = 0 := by
      rw [hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, w662433,
        mulVec_zero, zero_add, sub_zero, h1]
    have hw0 : w = 0 := by
      have := congrArg (T⁻¹ *ᵥ ·) w600426
      simpa [mulVec_mulVec, nonsing_inv_mul _ w416322] using this
    exact (sub_eq_zero.1 hw0).symm
  · rw [hu, nonsing_inv_apply_not_isUnit _ w416322, zero_mulVec, mulVec_zero]

theorem w421030 {x : w295602 D.n ℝ} (hx : x ∈ w715738 D.L) :
    D.w046811 D.y₀ *ᵥ D.co D.y₀ x = -I • D.co D.y₀ x := by
  have h := w575719 (D.w046811 D.y₀) (w601948 D D.mem) (D.co D.y₀ x)
  have hc := w127578 D hx
  change D.w046811 D.y₀ *ᵥ (D.pm D.y₀ *ᵥ D.co D.y₀ x) = -I • (D.pm D.y₀ *ᵥ D.co D.y₀ x) at h
  rwa [hc] at h

theorem w533117 {x : w295602 D.n ℝ} (hx : x ∈ w715738 D.L) :
    D.v132842 D.y₀ * D.e2 (D.co D.y₀ x) * D.v132842 D.y₀ = D.v132842 D.y₀ := by
  set A := D.w046811 D.y₀ with hA
  set Z := D.co D.y₀ x
  set P := D.v132842 D.y₀ with hP
  have w427030 := w601948 D D.mem
  have w142865 : A *ᵥ Z = -I • Z := w421030 D hx
  have hcomm : A * ad D.L ℂ Z = -I • ad D.L ℂ Z + ad D.L ℂ Z * A := by
    have hj := w249610 D.L ℂ (v337716 D.y₀) Z
    change ad D.L ℂ (A *ᵥ Z) = A * ad D.L ℂ Z - ad D.L ℂ Z * A at hj
    rw [w142865, w134270] at hj
    rw [hj]; abel
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  set u := P *ᵥ v with hu
  have w020695 : A *ᵥ u = I • u := w373939 A w427030 v
  have w577635 : P *ᵥ u = u := w063493 A u w020695
  set t := ad D.L ℂ Z *ᵥ u with ht
  have w552858 : A *ᵥ t = 0 := by
    rw [ht, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, w020695, mulVec_smul]
    simp
  have w462405 : P *ᵥ t = 0 := w335614 A t w552858
  set s := ad D.L ℂ Z *ᵥ t with hs
  have hAs : A *ᵥ s = -I • s := by
    rw [hs, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, w552858, mulVec_zero, add_zero]
  have hPs : P *ᵥ s = 0 := w844311 A s hAs
  have hE : D.e2 Z *ᵥ u = u + t + (2 : ℂ)⁻¹ • s := by
    simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    rfl
  rw [hE, mulVec_add, mulVec_add, mulVec_smul, w577635, w462405, hPs, smul_zero, add_zero, add_zero]

theorem w612903 : w595371 D D.y₀ = 1 := by
  have h0 : D.pm D.y₀ *ᵥ v337716 D.y₀ = 0 := by
    simp only [w063846.pm, w063846.w046811, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w731578, mulVec_zero,
      smul_zero, sub_zero]
  have hc : D.co D.y₀ D.y₀ = 0 := by
    simp only [w063846.co, h0, mulVec_zero, smul_zero]
  simp only [w964983.w595371, hc, star_zero, neg_zero, w063846.e2]
  simp [ad]

theorem w822105 {x : w295602 D.n ℝ} (hx : x ∈ w715738 D.L) : D.w825404 (w595371 D D.y₀) x = 1 := by
  simp only [w063846.w825404, w612903, Matrix.mul_one, w533117 D hx, add_sub_cancel, det_one]

theorem w337329 : v376252 D D.y₀ = 1 := by
  simp only [w964983.v376252, w822105 D D.mem, norm_one]

theorem w110745 {x : w295602 D.n ℝ} (hx : x ∈ w715738 D.L) : w687699 D x D.y₀ = v376252 D x := by
  simp only [w687699, w337329, w822105 D hx, norm_one, one_pow, div_one, mul_one]

end w907548

section w710596
variable (D : w063846)

theorem w447102 {x : w295602 D.n ℝ} (hx : x ∈ D.X) : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hx

theorem w197183 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem w124238 {g : w427199 D.n ℝ} (hg : g ∈ w997872 D) : w379299 D g :=
  connectedComponentIn_subset {g : w427199 D.n ℝ | w379299 D g} 1 hg

theorem w486983 (w356157 : w181703) {x : w295602 D.n ℝ} (hx : x ∈ D.X) : 0 < v376252 D x := by
  obtain ⟨c, -, h⟩ := w356157 D.n
  have := (h D le_rfl x hx D.y₀ (w197183 D)).1
  rwa [w110745 D (w447102 D hx)] at this

theorem w409107 (w205450 : w738794) (w356157 : w181703) {g : w427199 D.n ℝ} (hg : w379299 D g) {x y : w295602 D.n ℝ} (hx : x ∈ D.X)
    (hy : y ∈ D.X) : w687699 D (g *ᵥ x) (g *ᵥ y) = w687699 D x y := by
  have e1 := ((w205450 D y hy).2.2.1 x hx).2.2.2 g hg
  have e2 := ((w205450 D x hx).2.2.1 x hx).2.2.2 g hg
  have w376330 := ((w205450 D y hy).2.2.1 y hy).2.2.2 g hg
  have w694113 := (w205450 D x hx).2.1
  have w447797 := (w205450 D y hy).2.1
  have w033666 := (w205450 D (g *ᵥ x) (hg.2 x hx)).2.1
  have w479424 := (w205450 D (g *ᵥ y) (hg.2 y hy)).2.1
  rw [w033666, w694113] at e2
  rw [w479424, w447797] at w376330
  have w570428 := congrArg (‖·‖) e2
  have w780395 := congrArg (‖·‖) w376330
  have n1 := congrArg (‖·‖) e1
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs] at n1 w570428 w780395
  have w507285 := w486983 D w356157 hx
  have gy := w486983 D w356157 hy
  have w571634 := (w486983 D w356157 (hg.2 x hx)).le
  have w711529 := (w486983 D w356157 (hg.2 y hy)).le
  rw [abs_of_nonneg w571634, abs_of_pos w507285] at w570428
  rw [abs_of_nonneg w711529, abs_of_pos gy] at w780395
  set a := ‖w917840 D g x‖
  set b := ‖w917840 D g y‖
  have ha : a ≠ 0 := by rintro h; rw [h] at w570428; simp at w570428; linarith
  have hb : b ≠ 0 := by rintro h; rw [h] at w780395; simp at w780395; linarith
  simp only [w687699]
  rw [← w570428, ← w780395, ← n1]
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hb)
  rw [show v376252 D (g *ᵥ x) * a * a * (v376252 D (g *ᵥ y) * b * b) = v376252 D (g *ᵥ x) * v376252 D (g *ᵥ y) * (a * b) ^ 2 by ring,
    show (‖D.w825404 (w595371 D (g *ᵥ y)) (g *ᵥ x)‖ * a * b) ^ 2 = ‖D.w825404 (w595371 D (g *ᵥ y)) (g *ᵥ x)‖ ^ 2 * (a * b) ^ 2 by ring,
    mul_div_mul_right _ _ hab]

theorem w647921 (m : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ m ≤ 1 + 2 ^ m * t := by
  have : (1 + t) ^ m ≤ 1 + (2 ^ m - 1) * t := by
    induction m with
    | zero => simp
    | succ k ih =>
      have h2 : (0 : ℝ) ≤ 2 ^ k - 1 := by have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num); linarith
      calc (1 + t) ^ (k + 1) = (1 + t) ^ k * (1 + t) := pow_succ _ _
        _ ≤ (1 + (2 ^ k - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 1 + (2 ^ (k + 1) - 1) * t := by
          rw [pow_succ]; nlinarith [mul_nonneg h2 (mul_nonneg h0 (sub_nonneg.2 h1))]
  linarith

end w710596

section w713733
variable (D : w063846)

def w290045 (g : w523590 D.n) : ℝ := v974390 D D.y₀ (of g *ᵥ D.y₀)

theorem w266597 : Continuous (w290045 D) := by
  have w573381 : Continuous fun g : w523590 D.n => (of g *ᵥ D.y₀ - D.y₀) :=
    ((continuous_id (X := w523590 D.n)).matrix_mulVec continuous_const).sub continuous_const
  exact w573381.dotProduct (continuous_const.matrix_mulVec w573381)

theorem w227825 {y : w295602 D.n ℝ} (hy : y ∈ w715738 D.L) (v : w295602 D.n ℝ) : 0 ≤ w770535 D y v := by
  have h : (D.w569409 y).PosDef := hy.2
  have := h.posSemidef.dotProduct_mulVec_nonneg v
  simpa [w770535] using this

noncomputable def w789071 (w356157 : w181703) : ℕ := Classical.choose (w356157 D.n)

theorem w934597 (w356157 : w181703) : 0 < w789071 D w356157 := (Classical.choose_spec (w356157 D.n)).1

theorem w555970 (w356157 : w181703) {x y : w295602 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < w687699 D x y :=
  ((Classical.choose_spec (w356157 D.n)).2 D le_rfl x hx y hy).1

theorem w599801 (w356157 : w181703) {x y : w295602 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    w687699 D x y * (1 + v974390 D y x / w789071 D w356157) ≤ 1 :=
  ((Classical.choose_spec (w356157 D.n)).2 D le_rfl x hx y hy).2.1

theorem w048452 (w356157 : w181703) {x y : w295602 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ w687699 D x y * (1 + v974390 D y x) ^ w789071 D w356157 :=
  ((Classical.choose_spec (w356157 D.n)).2 D le_rfl x hx y hy).2.2.1

theorem w347325 (w356157 : w181703) {x y : w295602 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : w295602 D.n ℝ) :
    w770535 D x v ≤ (1 + √(v974390 D y x)) ^ w789071 D w356157 * w770535 D y v :=
  ((Classical.choose_spec (w356157 D.n)).2 D le_rfl x hx y hy).2.2.2.1 v

theorem w056396 {ν : Measure (w523590 D.n)} (hH : v880193 D ν) (w205450 : w738794) (w282145 : v508713) (w356157 : w181703) (w700616 : w879153)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | w290045 D g ≤ s} ≤ (⌊(2 * √s / √(r / (w789071 D w356157 * 2 ^ w789071 D w356157 *
      (1 + √s) ^ w789071 D w356157)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | w290045 D g ≤ r} := by
  set c := w789071 D w356157 with w839225
  have hc : 0 < c := w934597 D w356157
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with w930953
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.w569409 D.y₀).PosDef := D.mem.2
  have hy0 := w197183 D
  have hnq := w227825 D D.mem
  have w809679 : ∀ v, w770535 D D.y₀ (-v) = w770535 D D.y₀ v := by intro v; simp [w770535, Matrix.mulVec_neg]
  let O : Set (w295602 D.n ℝ) := {x | (∃ h ∈ w997872 D, x = h *ᵥ D.y₀) ∧ w770535 D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (w295602 D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ w770535 D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := w700616 D.n ((δ ^ 2)⁻¹ • D.w569409 D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v w573381
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 w573381
      refine ⟨?_, ?_⟩
      · have h1 : w770535 D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have w713276 : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem w713276 hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have w752278 : ∀ x ∈ O, ∃ x' ∈ F, w770535 D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [w770535] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' w713276
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) w713276
        · rw [h]; exact hcon z' h'
        · rw [h', ← w809679, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' w713276
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have w023467 : ∀ x' ∈ F, ∃ h ∈ w997872 D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh w739744 hhx using w023467
  have hsub : {g : w523590 D.n | w290045 D g ≤ s} ⊆ (w997872 D : Set (w523590 D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases w839725 : g ∈ (w997872 D : Set (w523590 D.n))
    · right
      set x := of g *ᵥ D.y₀ with w099048
      have w538510 : x ∈ O := ⟨⟨of g, w839725, rfl⟩, hg⟩
      obtain ⟨x', w895565, hlt⟩ := w752278 x w538510
      refine Set.mem_iUnion₂.2 ⟨x', w895565, ?_⟩
      set h := hh x' with w730680
      have w857696 : h ∈ w997872 D := w739744 x' w895565
      have w038371 : x' = h *ᵥ D.y₀ := hhx x' w895565
      have w993616 := w124238 D w857696
      have w756406 : h⁻¹ ∈ w997872 D := ((w282145 D).2.2.1 h w857696).2.1
      have w884878 := w124238 D w756406
      have w912682 : x ∈ D.X := (w124238 D w839725).2 D.y₀ hy0
      have hpX : x' ∈ D.X := w038371 ▸ w993616.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := w884878.2 x w912682
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [w038371, mulVec_mulVec, nonsing_inv_mul _ w993616.1.1, one_mulVec]
      show v974390 D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have w495259 : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [w495259]
      have ha : v974390 D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := w347325 D w356157 hpX hy0 (x - x')
        have hs' : v974390 D D.y₀ x' ≤ s := (hF.1 w895565).2
        calc v974390 D x' x = w770535 D x' (x - x') := rfl
          _ ≤ (1 + √(v974390 D D.y₀ x')) ^ c * w770535 D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have w430520 : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have w846707 : 0 ≤ v974390 D x' x := w227825 D (w447102 D hpX) _
      have w038255 : v974390 D x' x ≤ r / (c * 2 ^ c) := ha.trans w430520.le
      have w009678 : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have w833424 : v974390 D x' x ≤ 1 := w038255.trans ((div_le_one (by linarith)).2 (hr1.trans w009678))
      have hb1 := w599801 D w356157 hix hy0
      rw [← hip, w409107 D w205450 w356157 w884878 w912682 hpX] at hb1
      rw [hip] at hb1
      have hb2 := w048452 D w356157 w912682 hpX
      have w055743 := w555970 D w356157 w912682 hpX
      have hle : 1 + v974390 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + v974390 D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) w055743
      have hbe := w647921 c w846707 w833424
      have w957186 : (2 : ℝ) ^ c * v974390 D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * v974390 D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : v974390 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact w839725
  have hqm : Measurable (w290045 D) := (w266597 D).measurable
  have hU : ∀ x' ∈ F, ν {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | w290045 D g ≤ r} := by
    intro x' hx'
    have hinv := ((w282145 D).2.2.1 _ (w739744 x' hx')).2.1
    have hm : @Measure.map (w523590 D.n) (w523590 D.n) _ _ (fun g : w523590 D.n => ((hh x')⁻¹ * of g : w427199 D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (w523590 D.n) (w523590 D.n) _ _ fun g : w523590 D.n => ((hh x')⁻¹ * of g : w427199 D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := w523590 D.n))).measurable
    have w536209 : MeasurableSet {g : w523590 D.n | w290045 D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (w523590 D.n) (w523590 D.n) _ _ (fun g : w523590 D.n => ((hh x')⁻¹ * of g : w427199 D.n ℝ)) ν)
          {g | w290045 D g ≤ r} := (Measure.map_apply hL w536209).symm
      _ = ν {g | w290045 D g ≤ r} := by rw [hm]
  have w736210 : ν (w997872 D : Set (w523590 D.n))ᶜ = 0 := hH.1
  calc ν {g | w290045 D g ≤ s}
      ≤ ν ((w997872 D : Set (w523590 D.n))ᶜ ∪ ⋃ x' ∈ F, {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (w997872 D : Set (w523590 D.n))ᶜ + ν (⋃ x' ∈ F, {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : w523590 D.n | w290045 D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq w736210) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | w290045 D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | w290045 D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

end w713733

section w289301
variable (D : w063846)

theorem w070758 {n : ℕ} (L : w148367 n) : Continuous fun Z : Fin n → ℂ => ad L ℂ Z := by
  unfold ad
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem w644974 : Measurable (v376252 D) := by
  set P0 := D.v132842 D.y₀
  set w828684 := D.pm D.y₀
  have hA : Continuous fun y : w295602 D.n ℝ => D.w046811 y :=
    (w070758 D.L).comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have w527694 : Continuous fun y : w295602 D.n ℝ => D.pm y := by
    show Continuous fun y : w295602 D.n ℝ => (2 : ℂ)⁻¹ • (I • D.w046811 y - D.w046811 y ^ 2)
    exact (continuous_const (y := (2 : ℂ)⁻¹)).smul (((continuous_const (y := I)).smul hA).sub (hA.pow 2))
  have hT : Continuous fun y : w295602 D.n ℝ => D.pm y * w828684 + (1 - D.pm y) * (1 - w828684) :=
    (w527694.mul continuous_const).add ((continuous_const.sub w527694).mul continuous_const)
  have w573381 : Continuous fun y : w295602 D.n ℝ => D.pm y *ᵥ v337716 D.y₀ := w527694.matrix_mulVec continuous_const
  have w557112 : Measurable fun y : w295602 D.n ℝ => I * ((D.pm y * w828684 + (1 - D.pm y) * (1 - w828684)).det)⁻¹ :=
    measurable_const.mul (hT.matrix_det.measurable.inv)
  have hadj : Continuous fun y : w295602 D.n ℝ => (D.pm y * w828684 + (1 - D.pm y) * (1 - w828684)).adjugate *ᵥ (D.pm y *ᵥ v337716 D.y₀) :=
    hT.matrix_adjugate.matrix_mulVec w573381
  have w734129 : Measurable fun y : w295602 D.n ℝ => D.co D.y₀ y := by
    have e : (fun y : w295602 D.n ℝ => D.co D.y₀ y) = fun y => fun i =>
        (I * ((D.pm y * w828684 + (1 - D.pm y) * (1 - w828684)).det)⁻¹) *
          ((D.pm y * w828684 + (1 - D.pm y) * (1 - w828684)).adjugate *ᵥ (D.pm y *ᵥ v337716 D.y₀)) i := by
      funext y i
      simp only [w063846.co, Matrix.inv_def, Ring.inverse_eq_inv, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    rw [e]
    exact measurable_pi_iff.2 fun i => w557112.mul ((continuous_apply i).comp hadj).measurable
  have w441559 : Continuous fun Z : w295602 D.n ℂ => D.e2 Z := by
    unfold w063846.e2
    exact (continuous_const.add (w070758 D.L)).add
      ((continuous_const (y := (2 : ℂ)⁻¹)).smul ((w070758 D.L).pow 2))
  have hH : Continuous fun Z : w295602 D.n ℂ =>
      ‖(P0 * D.e2 (-star Z) * D.e2 Z * P0 + (1 - P0)).det‖ :=
    continuous_norm.comp (((((continuous_const.mul (w441559.comp (continuous_star.neg))).mul w441559).mul
      continuous_const).add continuous_const).matrix_det)
  exact hH.measurable.comp w734129

end w289301

section w775470

theorem w246836 (N m : ℕ) (hm : m ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    ((N + 1 - m : ℕ) : ℝ) ^ m / m.factorial * u ^ m ≤ (1 + u) ^ N := by
  have h1 : (N.choose m : ℝ) * u ^ m ≤ (1 + u) ^ N := by
    rw [add_comm, add_pow]
    have := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (N - i) * (N.choose i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    simpa [mul_comm] using this
  exact (mul_le_mul_of_nonneg_right (Nat.pow_le_choose m N) (by positivity)).trans h1

theorem w615137 (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, fun k hk X hX => ?_⟩
  set N := k / 2
  have w194011 : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have w942730 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := w246836 N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have w304552 : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have w624311 : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have w304552 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have w036682 : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have w960916 : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have w800715 : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have w966046 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

end w775470

section w781269
variable (D : w063846)

theorem w467960 {ν : Measure (w523590 D.n)} (hH : v880193 D ν) (w205450 : w738794) (w282145 : v508713) (w356157 : w181703) (w700616 : w879153) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | w290045 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | w290045 D g ≤ 1 / k} := by
  set c := w789071 D w356157
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast w934597 D w356157
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, fun k hk s hs => ?_⟩
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact w942730
  refine (w056396 D hH w205450 w282145 w356157 w700616 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with w512847
  have w019127 : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [w512847, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have w594884 : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have w099518 : 0 ≤ k * s := by positivity
  have w945622 : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have w081952 : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

end w781269

section w072152
variable (D : w063846)

theorem w800918 (w356157 : w181703) {g : w523590 D.n} (hg : g ∈ (w997872 D : Set (w523590 D.n))) :
    0 < v376252 D (of g *ᵥ D.y₀) ∧ v376252 D (of g *ᵥ D.y₀) * (1 + w290045 D g / w789071 D w356157) ≤ 1 ∧
      1 ≤ v376252 D (of g *ᵥ D.y₀) * (1 + w290045 D g) ^ w789071 D w356157 ∧ 0 ≤ w290045 D g := by
  have hy0 := w197183 D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (w124238 D hg).2 D.y₀ hy0
  have hr := w110745 D (w447102 D hx)
  refine ⟨?_, ?_, ?_, w227825 D D.mem _⟩
  · rw [← hr]; exact w555970 D w356157 hx hy0
  · rw [← hr]; exact w599801 D w356157 hx hy0
  · rw [← hr]; exact w048452 D w356157 hx hy0

theorem w803732 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) : √(a ^ k) ≤ a ^ (k / 2) := by
  have : a ^ k ≤ (a ^ (k / 2)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  calc √(a ^ k) ≤ √((a ^ (k / 2)) ^ 2) := Real.sqrt_le_sqrt this
    _ = a ^ (k / 2) := Real.sqrt_sq (by positivity)

theorem w928109 {ν : Measure (w523590 D.n)} (hH : v880193 D ν) : ∀ᵐ g ∂ν, g ∈ (w997872 D : Set (w523590 D.n)) :=
  ae_iff.2 hH.1

theorem w752255 {ν : Measure (w523590 D.n)} (hH : v880193 D ν) (w356157 : w181703) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (w846333 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | w290045 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | w290045 D g ≤ 1 / k})
    (w036682 : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (w789071 D w356157 * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * w290045 D g}, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | w290045 D g ≤ 1 / k} := by
  set c := w789071 D w356157
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast w934597 D w356157
  have w578897 : 1 ≤ k := by omega
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
  have w532320 : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have w401770 : 0 < ρ := by positivity
  have hqm : Measurable (w290045 D) := (w266597 D).measurable
  set S : ℕ → Set (w523590 D.n) := fun j => {g | ρ * 2 ^ j ≤ w290045 D g ∧ w290045 D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | w290045 D g ≤ 1 / k}
  have hsub : {g : w523590 D.n | R ≤ k * w290045 D g} ⊆ ⋃ j, S j := by
    intro g hg
    have w192077 : ρ ≤ w290045 D g := by
      rw [hρ, div_le_iff₀ w532320, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w290045 D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, w290045 D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ w401770] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact w192077
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := w928109 D hH
  have w220495 : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have w966046 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have w826622 : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have w898539 : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem w898539, ae_restrict_of_ae hG] with g w044020 w839725
      obtain ⟨h0, h1, -, w190203⟩ := w800918 D w356157 w839725
      refine ENNReal.ofReal_le_ofReal ?_
      have w094685 : 1 ≤ 1 + w290045 D g / c := le_add_of_nonneg_right (by positivity)
      have w399561 : v376252 D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : v376252 D (of g *ᵥ D.y₀) ≤ (1 + w290045 D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(v376252 D (of g *ᵥ D.y₀) ^ k) ≤ v376252 D (of g *ᵥ D.y₀) ^ (k / 2) := w803732 h0.le w399561 k
        _ ≤ ((1 + w290045 D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + w290045 D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact w044020.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | w290045 D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact w846333 k w578897 _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have w057751 : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [w057751]
          have hk' := w036682 k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, w826622]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have w969259 : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * w290045 D g}, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum w220495
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, w969259]

end w072152

theorem w553701 : w867153 := by
  intro w205450 w282145 w356157 w700616 D ν hH
  obtain ⟨A, hA, P, w846333⟩ := w467960 D hH w205450 w282145 w356157 w700616
  obtain ⟨A₁, hA₁, w036682⟩ := w615137 (w789071 D w356157) P (w934597 D w356157)
  set c := w789071 D w356157 with w839225
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast w934597 D w356157
  set E := Real.exp c with hE
  have w076856 : 0 < E := Real.exp_pos _
  refine ⟨(1 + 2 * (A * A₁)) * E, fun ε hε => ⟨2 * (A * A₁) * E / ε + 1, 4 * (P + 1) + 2, fun k hk => ?_⟩⟩
  dsimp only
  have w578897 : 1 ≤ k := by omega
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
  have w532320 : (0 : ℝ) < k := by linarith
  set m := ν {g | w290045 D g ≤ 1 / k} with w358442
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := w928109 D hH
  have hqm : Measurable (w290045 D) := (w266597 D).measurable
  have hcont : Continuous fun g : w523590 D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := w523590 D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : w523590 D.n => v376252 D (of g *ᵥ D.y₀) := (w644974 D).comp hcont.measurable
  have w554065 : Measurable fun g : w523590 D.n => v376252 D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have w387345 : Measurable fun g : w523590 D.n => √(v376252 D (of g *ᵥ D.y₀) ^ k) := w554065.sqrt
  have w789554 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have w167635 : ∀ᵐ g ∂ν, 0 ≤ v376252 D (of g *ᵥ D.y₀) ^ k ∧
      v376252 D (of g *ᵥ D.y₀) ^ k ≤ √(v376252 D (of g *ᵥ D.y₀) ^ k) ∧ √(v376252 D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (w290045 D g ≤ 1 / k → E⁻¹ ≤ v376252 D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, w190203⟩ := w800918 D w356157 hg
    set a := v376252 D (of g *ᵥ D.y₀)
    have w350689 : a ≤ 1 := by
      have : 1 ≤ 1 + w290045 D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le w350689
    have w869008 : 0 ≤ a ^ k := by positivity
    refine ⟨w869008, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq w869008).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + w290045 D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + w290045 D g) ^ c)]
      have hb2 : ((1 + w290045 D g) ^ c) ^ k ≤ E := by
        calc ((1 + w290045 D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + w290045 D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + w290045 D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : w523590 D.n | 1 ≤ k * w290045 D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have w536209 : MeasurableSet {g : w523590 D.n | w290045 D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have w280896 := w752255 D hH w356157 hA hA₁ w846333 w036682 hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have w359813 : ∫⁻ g in {g : w523590 D.n | 1 ≤ k * w290045 D g}ᶜ, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : w523590 D.n | 1 ≤ k * w290045 D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (w167635.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : w523590 D.n | 1 ≤ k * w290045 D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * w290045 D g < 1 := not_le.1 hg
          show w290045 D g ≤ 1 / k
          rw [le_div_iff₀ w532320]; linarith [mul_comm (w290045 D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add w280896 w359813
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have w767968 : ∫⁻ g, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : w523590 D.n => √(v376252 D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨w387345.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 w767968⟩
  have w094659 : ∫⁻ g, ENNReal.ofReal (v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (w167635.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have w281944 : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : w523590 D.n | w290045 D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : w523590 D.n | w290045 D g ≤ 1 / k}, ENNReal.ofReal (v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem w536209, ae_restrict_of_ae w167635] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, v376252 D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (w167635.mono fun g h => h.1) w554065.aestronglyMeasurable
  have w641307 : ∫ g, √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) w387345.aestronglyMeasurable
  have w636861 := w094659.trans_lt w767968
  have w670618 : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have w212454 : E⁻¹ * m.toReal ≤ ∫ g, v376252 D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono w636861.ne w281944
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) w212454, ?_, ?_⟩
  · rw [w641307]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, v376252 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
  · set R := 2 * (A * A₁) * E / ε + 1 with w726349
    have hR1 : 1 ≤ R := by have : 0 ≤ 2 * (A * A₁) * E / ε := by positivity
                           linarith
    have w221876 : 0 < R := by linarith
    have ht := w752255 D hH w356157 hA hA₁ w846333 w036682 hk hR1
    have hT : MeasurableSet {g : w523590 D.n | R ≤ k * w290045 D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have w706548 : ∫ g in {g : w523590 D.n | R ≤ k * w290045 D g}, √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : w523590 D.n | R ≤ k * w290045 D g}, ENNReal.ofReal √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) w387345.aestronglyMeasurable
    show ∫ g in {g : w523590 D.n | R ≤ k * w290045 D g}, √(v376252 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, v376252 D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [w706548]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have w066149 : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [← mul_div_assoc, div_le_iff₀ w221876, w726349]
      have : ε * E⁻¹ * (2 * (A * A₁) * E / ε + 1) = 2 * (A * A₁) + ε * E⁻¹ := by field_simp
      rw [this]
      have : 0 ≤ ε * E⁻¹ := by positivity
      linarith
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, v376252 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end w581521.w926680
