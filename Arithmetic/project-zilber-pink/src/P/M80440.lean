import P.M37232
import P.M89277
import P.M34976
import P.M35680
import P.M72037
import P.M10055
import P.M22105
import P.M34702
import P.M11058
import P.M32906
import P.M00471
import P.M57231
set_option autoImplicit false
noncomputable section
section
namespace w810138.w527224.w557516
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open w810138.w527224.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def w683574 : Prop := ∃ r₀ r₁ : ℂ, |‖r₀‖| ≤ 65536 ∧ |‖r₁‖| ≤ 65536 ∧ ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A),
  b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 → b * (a - b) - (a - b) * b = (2 * I) • (a - b) →
    w194828 a = w194828 a * (r₀ • 1 + r₁ • b) * w194828 b
open Polynomial in
theorem w933429 : w683574 := by
  refine ⟨-7 * I / 192, -1 / 128, by norm_num [abs_le], by norm_num [abs_le], fun A _ _ a b hq hn => ?_⟩
  have hI : I ^ 2 = -1 := I_sq
  have ev : ∀ (x : A) (p q : ℂ[X]), (∀ z : ℂ, p.eval z = q.eval z) → aeval x p = aeval x q :=
    fun x p q h => by rw [Polynomial.funext h]
  have e1 := ev a (X * (X - C (2 * I)) * (X - C (4 * I))) ((X - C (4 * I)) * ((X - C (2 * I)) * X))
    fun z => by simp only [eval_mul]; ring
  have e2 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X - C (4 * I)) * ((X - C (2 * I)) * (X * ((X + C (2 * I)) * (X + C (4 * I)))))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have w694113 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640) * (X - C (6 * I)) + C (3840 * I)) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have w033666 := ev b 1 ((C (-7 * I / 192) + C (-1 / 128) * X) * (X * (X - C (2 * I)) * (X - C (4 * I))) +
      (X + C (2 * I)) * (X + C (4 * I)) * (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]
      generalize I = j at hI
      grind
  generalize (X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640 : ℂ[X]) = s at w694113
  generalize (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8) : ℂ[X]) = r at w033666
  generalize ((X + C (2 * I)) * (X + C (4 * I)) : ℂ[X]) = p at e2 w033666
  simp only [aeval_mul, aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C, aeval_one, map_ofNat,
    Algebra.algebraMap_eq_smul_one, smul_one_mul] at e1 e2 w694113 w033666
  rw [hq] at e2 w694113
  have hc : ∀ w : A, (b - (6 * I) • 1) * w = 0 → w = 0 := fun w hw => by
    have h1 := congrArg (· * w) w694113
    simp only [zero_mul, add_mul, mul_assoc, hw, mul_zero, zero_add, smul_one_mul] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  generalize aeval b p = u at e2 w033666
  have hs : ∀ (t t' : ℂ) (w : A), t' = t + 2 * I → (b - t' • 1) * ((a - b) * w) = (a - b) * ((b - t • 1) * w) := by
    intro t t' w ht
    rw [← mul_assoc, ← mul_assoc, ht]
    congr 1
    generalize a - b = n at hn
    rw [sub_mul, mul_sub, smul_one_mul, mul_smul_comm, mul_one, add_smul, ← hn]
    abel
  have sp : ∀ (t : ℂ) (w : A), (a - t • 1) * w = (b - t • 1) * w + (a - b) * w := fun t w => by
    rw [← add_mul]; congr 1; abel
  have z0 : ∀ x : A, x = x - (0 : ℂ) • 1 := fun x => by rw [zero_smul, sub_zero]
  have h1 : (b - (4 * I) • 1) * ((b - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [z0 a, sp, mul_add, mul_add, mul_add, hs 0 _ _ (by ring), hs (2 * I) _ _ (by ring),
      hs (4 * I) _ _ (by ring), ← z0 b, ← e2, mul_zero, mul_zero, add_zero])
  have h2 : (b - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, mul_add, hs (2 * I) _ _ (by ring), hs (4 * I) _ _ (by ring), h1, mul_zero, mul_zero,
      add_zero])
  have h3 : (a - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, hs (4 * I) _ _ (by ring), h2, mul_zero, mul_zero, add_zero])
  have h4 : w194828 a * u = 0 := by rw [w194828, e1, mul_assoc, mul_assoc, h3]
  have h5 := congrArg (fun z => w194828 a * z) w033666
  beta_reduce at h5
  rw [mul_one, mul_add, ← mul_assoc (w194828 a) u, h4, zero_mul, add_zero, ← mul_assoc] at h5
  exact h5
end w810138.w527224.w557516
end

section
namespace w810138.w527224.w557516
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open w810138.w527224.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem w279835 : v804937 → w571978 → w700457 → w683574 → w180717 := by
  intro l1 w180622 _ ⟨r₀, r₁, b₁, b₂, ops⟩ g R₀ hR hg₀
  obtain ⟨C, b₀, hC, hE⟩ := w180622 g R₀ hR hg₀
  set m : ℝ := (Fintype.card (w613553 g × w613553 g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := w299695.w021302 ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 1 hg₀)
    have w747348 := fun j => w299695.w090616.v570375 (j := j) (zero_le_one.trans hC) (w299695.w956890 (k := 1) b₀)
    have w583709 := fun j => w299695.w090616.v458496 (j := j) (R := w299695.E 1 R₀) (b₁)
    have w462446 := fun j => w299695.w090616.v458496 (j := j) (R := w299695.E 1 R₀) (b₂)
    refine w299695.up (w299695.v791119 (k := 1) hR ?_)
    rw [e₁, hm]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun y => ⟨fun w => w194828 (w387423 (w119405 (sym w)) (w119405 (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : w673381 fun _ : w541248 g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.v791119 (4 * I)).v791119 (2 * I)
    exact fun p q => (w545629.mul h1 p q).sub (h1.mul w545629 p q)
  change (w387423 (w040329 (sym w)) (w040329 (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → w488775 B (w040329 (sym w)) →
    _ ∧ (_ → w488775 _ ((w387423 (w040329 (sym w)) (w040329 (sym w)) ^ 2) y))
  have hτ : sym w ∈ w499241 g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (w040329 τ) * toC (w040329 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := w644060 (w119405 τ) (toC (w040329 τ))
  rw [w164294 l1 hτ, w014971, w769228] at hb
  have hr := w272236 (w040329 τ)
  have w802905 : ∀ B, w488775 B (w040329 τ) → w300739 (4 * m * B) (w387423 (toC (w040329 τ)) (toC (w040329 τ))) := fun B h => w938285 (w914652.2 h)
  have w087246 := w851677 _ hsq
  have w105579 := w851677 _ (w664194 τ)
  have w538570 : ∀ B, w488775 B (w119405 τ) → w300739 (4 * m * B) (w387423 (w119405 τ) (w119405 τ)) := fun B h => w938285 h
  generalize w387423 (toC (w040329 τ)) (toC (w040329 τ)) = D at *
  generalize w387423 (w119405 τ) (w119405 τ) = E at *
  generalize w387423 (w040329 τ) (w040329 τ) = D₀ at *
  have w456038 := ops _ E D w087246 (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have w475049 := ops _ D E w105579 (by rw [← hb]; noncomm_ring)
  have w303567 : w194828 D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [w194828, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB w513829 => ?_⟩
  · have z : (0 : w662671 g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [w456038, Module.End.mul_apply, w303567, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have w347809 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have w195085 := (hE τ hτ).2.1 B (by linarith) w513829
  have w400296 : w488775 (2 * (C * B ^ 2)) (w119405 τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : w300491 g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (w136660 i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [w195085 i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have w774227 : w300739 K E := w538570 _ w400296
  have w647082 : w300739 K D := w802905 _ (w006661 w513829 (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have w053404 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((w691778 w774227).mono (le_trans ?_ hK1)) μ _ (w914652.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right w053404 (by nlinarith)
  · have w179563 := ((w691778 w647082).mul ((w175440.smul r₀).add (w774227.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) w053404) hK1)
    have h1 := w179563 μ _ hF p q
    rw [← Module.End.mul_apply, ← w475049, w303567] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]
end w810138.w527224.w557516
end

section
set_option linter.deprecated false
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
open w810138.w527224.G
theorem w532824 (A B : ℕ) : ∃ m, m = 2 * (2 * A + B) ∧ A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), rfl, ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]
theorem w248170 : w311857 → w753698 → w758923 → w231960 → w797926 → w883992 := by
  intro w924829 w811016 w158765 w180622 w925351 g c₀ R₀ hR hg₀ w497378
  obtain ⟨C0, -, hE⟩ := w180622 g
  obtain ⟨C, b₀, hC, hT⟩ := w925351 g R₀ hR hg₀
  obtain ⟨c1, e₁, h1⟩ := w299695.w021302 (16 * C) 4
  set n := Fintype.card (w613553 g × w613553 g) * Fintype.card (w613553 g × w613553 g) with hn
  obtain ⟨m, e₀, hm⟩ := w532824 (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have w866059 : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, e₂, h2⟩ := w299695.w021302 p 1
  obtain ⟨w915672, e₃, h3⟩ := w299695.w021302 ((D + 6) ^ c₀) c₀
  refine ⟨c2 + w915672, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 2 hg₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 2 w497378)
    have w583709 := fun j => w299695.w090616.v570375 (j := j) (zero_le_one.trans hC) (w299695.w956890 (k := 2) b₀)
    refine w299695.up (w299695.v791119 (k := 2) hR ?_)
    rw [e₂, e₃, hD, hp, e₀, e₁, hn]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ w079372 => ?_⟩
  clear e₀ e₁ e₂ e₃
  obtain ⟨w747348, w583709, w462446, w810668, w623347⟩ := hG.base
  have hY := hG.two
  have hR := w747348.1
  have w081952 : 1 ≤ Z := by linarith
  set E := Real.exp Z with w745764
  have w459613 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have w400209 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 w079372
  have w722820 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with w513829
  have w087246 : 18 * E ≤ q := Nat.le_ceil _
  have w585370 : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have w847787 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have w307765 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 w847787
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have w105579 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have w153466 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ w400209
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp w307765, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul w105579 w153466 (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul w462446 hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ w307765, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [w583709, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : w662671 g ℤ, j < J → w488775 (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, w261936 𝔥 (τ false) ∧ v547096 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + w915672) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.w596958 j (q * J) (mul_pos q0 w847787)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((w811016 g _).2.1 𝔥 a1.1).1
    obtain ⟨v, w573381⟩ := ((w924829 g 𝔥 _ hN).2.2.2.1 N).1 a2
    have w560602 : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := w158765 g a w747348 (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, w583709, ← w623347] at e1
    have e2 := ((hE _ (hG.w002935.mem _ w810668 false)).2.2.2 _ a1.1.1).2
    have w694113 := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨w006661 ((hT 𝔥 _ N v hN w573381).2.2.1 _ (by linarith) w694113) ?_, τ, hτ1, hτ2, 𝔥, N, a1, w573381, ?_⟩⟩
    · have w531508 : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := w560602.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (w866059.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) w531508 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at w560602
      exact (w560602.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ w081952 (by omega))
  choose v w573381 using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : w662671 g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    w080124 J v (E ^ p) E (one_le_pow₀ w400209) (by linarith) (fun j hj => (w573381 j hj).1) (by
    refine le_trans ?_ w585370
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨w271445, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 w847787).ne')).1 h
  · refine w006661 ((p2 w271445 hj0).2 ▸ (w573381 w271445 (p2 w271445 hj0).1).1) ?_
    rw [w745764, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ w081952 (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (w573381 j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)
end w810138.w527224
end

section
namespace w810138.w527224.w557516
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open w810138.w527224.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Pointwise in
theorem w354997 : v804937 → v972529 → w032418 → w700457 → w254092 → w678232 → w457400 := by
  intro l1 w079641 gram _ w395834 w658843 g R₀ hR hg₀
  obtain ⟨c₁, b₁, hs⟩ := w395834 g R₀ hR hg₀
  obtain ⟨c₂, b₂, hg⟩ := gram ((w613553 g × w613553 g) × (w613553 g × w613553 g)) (w299695.E 1 R₀) (hR.E 1) (w299695.w938564 hR (w299695.Le.w109297 (w299695.Le.v570375 hg₀)))
  rw [w299695.w579519] at b₂
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (w613553 g × w613553 g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, e₁, h₃⟩ := w299695.w021302 (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 2 hg₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 2) b₁)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 2) b₂)
    refine w299695.up (w299695.v791119 (k := 2) hR ?_)
    rw [e₁, hm, he]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A B η v F hA hB w965514 w573381 τ hτ w513829 h0 hη hw
  obtain ⟨w700477, n, w, hn, w721472, hli, w217862⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB w573381 fun a ha => by
    have h := w965514 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → w662671 g ℤ := fun γ => w416691 (ρ false γ) * v * w416691 (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, w513907, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, w416691 (ρ false γ) * z * w416691 (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, w027128, mul_assoc]⟩
  have hW : w869456 (Set.range y) = Submodule.span ℝ (Set.range fun i => w678029 (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := w217862 γ (hA' γ)
      rwa [w869456, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (w387423 (w040329 (τ false)) (w040329 (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (w869456 (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((w658843 g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (w387423 (w040329 (τ' false)) (w040329 (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (w869456 (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [w769228, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have w347809 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have w216465 := w841496 ((hg _ w347809).1 n) (fun i => y (w i)) (fun i => w006661 (w700477 _ _ (w721472 i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at w216465
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => w154693 _ (w851677 _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, w488775 ε (w607794 (w387423 (w040329 (τ' false)) (w040329 (τ' false))) (w678029 (y (w i))))) →
      ∀ i, w607794 (w387423 (w040329 (τ' false)) (w040329 (τ' false))) (w678029 (y (w i))) = 0 := by
    intro τ' hτ'
    refine w363849 _ _ (hq τ' hτ').1 (fun i => ?_) K ε w216465 ?_
    · rw [← hW, w938262]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have w551961 := hz τ hτ fun i p q => by
    obtain ⟨L, w831488, hL2, w643367⟩ := w721472 i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact w831488.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← w643367, List.prod_inv_reverse]⟩
    rw [map_inv, (w982188 w079641 _ (F.mem τ hτ false)).2] at h1
    have w458178 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, w747348, w583709⟩ := w700477 _ _ (w721472 i)
    refine le_trans (w951387 _ _ v hm hB w513829 (w006661 w747348 hBe) (w006661 w583709 hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) w458178).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → w300491 g => w040329 (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have w264725 := w143626 F.conn (fun τ' i => w607794 (w387423 (w040329 (τ' false)) (w040329 (τ' false))) (w678029 (y (w i))))
    (fun i => (w096876 (w678029 (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ w551961
  intro τ' hτ'
  have h2 : w607794 (w387423 (w040329 (τ' false)) (w040329 (τ' false))) (w678029 v) = 0 := by
    have h3 : w678029 v ∈ w869456 (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (w264725 τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]
end w810138.w527224.w557516
end

section
namespace w810138.w527224.w557516
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open w810138.w527224.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem w642071 (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ,
    c = ⌈(K * (1 + L) + 1) * (2 ^ (c₁ + 1 + 1) * (c₁ + 1 + 1).factorial) + 2 * M + 1⌉₊ + 1 ∧ ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have w547309 : 0 ≤ W := by positivity
  obtain ⟨c, e₁, hc⟩ := w299695.w021302 (W + 2 * M + 1) 1
  refine ⟨c, e₁, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have w512847 : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ w512847 (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ w512847 (Nat.succ_ne_zero _)
  have w911673 : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (w911673.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]
theorem w500762 : w468798.w153466 → w129794 → w753698 → w571978 → w722121 → w422326 → w834153 → w180717 → w883992 → w457400 → w713470 := by
  intro w367541 w285968 w811016 w180622 ch w823203 prop w941228 w043647 w436702 g c₀ R₀ hR hg₀ w497378
  obtain ⟨C, b₀, hC, hE⟩ := w180622 g R₀ hR hg₀
  obtain ⟨C₃, -, hT⟩ := w823203 g
  obtain ⟨cF, b₃, hF⟩ := w941228 g R₀ hR hg₀
  obtain ⟨c₁, b₁, h₁⟩ := w043647 g c₀ R₀ hR hg₀ w497378
  obtain ⟨c₂, b₂, h₂⟩ := w436702 g R₀ hR hg₀
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := w642071 ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 3) b₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 3) b₂)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 3) b₃)
    have w462446 := fun j => w299695.w090616.v570375 (j := j) (zero_le_one.trans hC) (w299695.w956890 (k := 3) b₀)
    refine w299695.up (w299695.v791119 (k := 3) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨w079372, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, w573381, w264725⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb w079372
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, w020018, 𝔥, N, w707706, hpr, hN⟩ := w264725 t₁ ht₁
  have F := D.w002935
  obtain ⟨w112801, hc0, -, w242663, h0⟩ := D.base
  rw [← hc0] at h0
  have w209012 := F.mem τ₀ w242663 false
  have hS := F.mem τ hτ false
  have w831843 : ∀ (t : w300491 g) (𝔩 : Lie g), w261936 𝔩 t → w496948 𝔩 t := fun t 𝔩 h => ((w811016 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, w707706, ⟨hpr.1, fun X => ⟨v987712 v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have w917051 : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have w186242 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (w217594 k').trans (Real.exp_le_exp.2 w917051)
  have w510383 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have w019127 : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have w721042 : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have w347809 : 2 ≤ B := w721042.trans (w665433 U)
  have w679729 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have w747348 : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact w665433 C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have w583709 : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact w665433 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have w462446 : w488775 B v := w006661 w573381 (Real.exp_le_exp.2 (by nlinarith))
  have w513829 : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ w499241 g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → w488775 B (w040329 t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine w006661 ((((hE _ w209012).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ w583709)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 w186242 (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, w533180⟩ := hF (w678029 v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen w347809 (fun γ hγ => by
      have h := (((hE _ w209012).2.2.2 _ (F.mem _ (F.w006465 γ τ₀ w242663) false)).2 _ w679729 (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨w006661 h.1 w747348, w006661 h.2 w747348⟩) w462446 τ hτ
    (w513829 0 (Nat.zero_le _) _ hS (by
      rw [w020018]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ w112801 (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (w831843 _ _ w707706) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a w112801).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : v089970 (ρ false γ).1 (τ false) ∈ w499241 g := F.mem _ (F.w006465 γ τ hτ) false
      have hw : sym (w177209 (ρ false γ) (a.β t₁)) = v089970 (ρ false γ).1 (τ false) := by
        rw [w177209, ← w020018, (w367541 g).1 _ hS']
      have hw' : w177209 (ρ false γ) (a.β t₁) ∈ w624951 g := by
        change sym _ ∈ w499241 g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P w112801 (hΦ p q) hst
        (fun w hw he => ((w533180 w hw).2 B B w347809 (w513829 k' le_rfl _ hw he)).1 (w001993.2 w462446) p q)
        (fun z hz => by
          obtain ⟨w617143, t, ht, w020316, 𝔩, N', w209388, w574720, -⟩ := w264725 z hz
          have h1 := (hT 𝔩 _ N' v (w831843 _ _ w209388) w574720).1
          have h2 := F.mem t ht false
          rw [w020316] at h1 h2
          exact ⟨w617143, by rw [(w533180 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((w533180 _ hw').2 B _ w347809 (w513829 k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, w707706.1.2.1,
    ((w285968 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (w831843 _ _ w707706) hpr).2.2.2.1 _ (key τ' hτ'))⟩
end w810138.w527224.w557516
end

section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem w536902 (w395834 : w254092) (gp : w371646) (g c₁ c₂ R₀ : ℕ) (hR : w299695.w524132 R₀) (hg₀ : g ≤ R₀) (b₁ : c₁ ≤ w299695.E 4 R₀)
    (b₂ : c₂ ≤ w299695.E 4 R₀) : ∃ c : ℕ, c ≤ w299695.E 5 R₀ ∧ ∀ (G : Type) [Group G] (σ σ' : G →* w467740 g) (A : Set G)
    (y : w662671 g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, w217070 4 (σ γ).1 1) → (∀ γ, w217070 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → w488775 (Real.exp Y ^ c₁) y → w681938 σ A (Real.exp Y ^ c₁) → w681938 σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ w219439 → ∀ v v' : w662671 g ℤ, ((∀ γ, w385141 l (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹ * v - v' * (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹))) →
        l ∣ m) → w046834 K c fun γ => w385141 l (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹ * v - v' * (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹)) := by
  obtain ⟨c₃, b₃, w395834⟩ := w395834 g R₀ hR hg₀
  obtain ⟨c₄, b₄, gp⟩ := gp g R₀ hR hg₀
  obtain ⟨c, e₁, hc⟩ := w299695.w021302 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 4) b₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 4) b₂)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 4) b₃)
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 4) b₄)
    refine w299695.up (w299695.v791119 (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 w066881 => ?_⟩
  obtain ⟨b, -⟩ := w395834 G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨w219439, n1, w570428, w074350⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (w326220 σ σ' f f' y) (hB.trans (w962675 hB _))
    fun k γ hw => w006661 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * w219439, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul w066881 w570428 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (w074350 l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (w785669 (fun _ k => k) (by omega))
theorem w108554 (en : w756968) (w902116 : w713470) (g c₀ R₀ : ℕ) (hR : w299695.w524132 R₀) (hg₀ : g ≤ R₀) (w497378 : c₀ ≤ R₀) :
    ∃ c : ℕ, c ≤ w299695.E 5 R₀ ∧ ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y : ℝ),
    w161820 c₀ ρ 𝒯 A a τ₀ Y → w488775 (Real.exp Y) (w040329 (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, w261936 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → v721114 (s false) (Y ^ c) := by
  obtain ⟨c₁, b₁, en⟩ := en g R₀ hR hg₀
  obtain ⟨c₂, b₂, w902116⟩ := w902116 g c₀ R₀ hR hg₀ w497378
  refine ⟨(c₂ + 2) * c₁, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 4) b₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 4) b₂)
    refine w299695.up (w299695.v791119 (k := 4) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, w643958, N, h1, h2, h3, h4⟩ := w902116 G ρ 𝒯 A a τ₀ Y D hb
  refine w920146 ?_ (en G ρ 𝒯 𝔥 w643958 N D.w002935 s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have w911673 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem w794540 (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, c = ⌈C⌉₊ + 4 ∧ ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, e₁, hc⟩ := w299695.w021302 C 4
  refine ⟨c, e₁, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem w007353 : v972529 → w753698 → w571978 → w700457 → w254092 → w422326 → w371646 → w890922 → w756968 → w713470 → w082694 → w831189 := fun w079641 w811016 w180622 _ w395834 w823203 gp r2 en w902116 w295277 g c₀ R₀ hR hg₀ w497378 => by
  obtain ⟨C, b₀, hC, w180622⟩ := w180622 g R₀ hR hg₀
  obtain ⟨_, -, w823203⟩ := w823203 g
  obtain ⟨c₁, e₁, sz⟩ := w794540 C hC
  obtain ⟨c₂, b₂, r2⟩ := r2 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := w536902 w395834 gp g c₁ c₂ R₀ hR hg₀ (by
    have w277002 := fun j => w299695.w090616.v570375 (j := j) (zero_le_one.trans hC) (w299695.w956890 (k := 1) b₀)
    refine w299695.up (w299695.v791119 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)) b₂
  obtain ⟨c₄, b₄, w750059⟩ := w108554 en w902116 g c₀ R₀ hR hg₀ w497378
  refine ⟨2 * (c₃ + c₄), (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 5) b₃)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 5) b₄)
    refine w299695.up (w299695.v791119 (k := 5) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 w673979 => ?_⟩
  have D' := (w295277 g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (w295277 g).2 α _ ha.1.1
  obtain ⟨w643958, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (w823203 𝔥 _ N v ((w811016 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α w643958 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := w075585 D'.two
  obtain ⟨w617143, -, w209388, w574720⟩ := sz _ hE
  have m0 := D.w002935.mem _ D.base.2.2.2.1 false
  have m1 := (w982188 w079641 α m0).1
  have hb' := w006661 hb le
  have w236842 : ∀ γ : w467740 g, Eqv (Real.exp (Y + 1)) (v089970 α.1 (τ₀ false)) (v089970 γ.1 (v089970 α.1 (τ₀ false))) → _ := fun γ h =>
    (((w180622 _ m1).2.2.2 _ (w982188 w079641 γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : w681938 (w419497 α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨w006661 (w236842 _ (D'.eq x hx false)).1 w209388, w006661 (w236842 _ (D'.eq x hx false)).2 w209388⟩
  have e : ∀ γ, (w419497 α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, w729119]; rfl
  have w067630 : w488775 (Real.exp (Y + 1) ^ c₁) (w411305 ((w419497 α (ρ false) T).1 - 1)) := by
    refine w006661 (w874914 (w083196 (w236842 _ ?_).1 w136660)) w574720
    have k := (((w180622 _ m0).2.2.2 _ (w982188 w079641 _ m0).1).2 _ (by linarith [w075585 hY]) hT).2.1 _ le
    have := (((w180622 _ m0).2.2.2 _ (w982188 w079641 _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← w963817 w079641 _ _ m0, w478986, inv_mul_cancel_right, w963817 w079641 _ _ m0]
  refine (r2 G _ _ A _ T w643958 N _ D'.w002935 D.gen (hE.trans w617143) sh w067630 (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((w811016 g _).2.1 w643958 ha'.1).1 hp' (hN.trans (le.trans w617143))).imp
    (fun h => g1 _ (w920146 (up hY (by omega)) (w750059 G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ w643958 ha' h)))
    fun ⟨m, w456038, w475049, w303567⟩ => ?_
  · simpa [w478986] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * w596642 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : w467740 g, w154094 ℤ γ = γ.1 := fun γ => by ext; simp [w154094]
    have := w929157 α _ w673979
    rwa [w919917, z, z] at this
  · obtain ⟨w219439, n1, w570428, w074350⟩ := fin G _ _ A _ _ K m D.gen (D'.w002935.four false) (D'.w002935.four false) D'.two
      (hE.trans w617143) w067630 sh sh w456038 w475049
    refine ⟨w219439, n1, w570428.trans (Real.exp_le_exp.2 ?_), fun l hl hd => w785669 (fun γ h => ?_) (by omega)
      (w074350 l hl hd _ _ fun h => w303567 l fun γ => by simpa only [w696869] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [w696869, e, ← w272353]
      convert w307545 (w899084 (w416691 α) h) (w416691 α⁻¹) using 1
      generalize w411305 ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) w416691 α * x * w107333 α * v * w416691 α⁻¹ - w416691 α * v * w107333 α * x * w416691 α⁻¹
theorem w389015 : v972529 → w753698 → w571978 → w700457 → w254092 → w422326 → w371646 → w678232 → w106253 → w756968 → w713470 → w082694 → w413465 := fun w079641 w811016 w180622 _ w395834 w823203 gp w249014 r1 en w902116 w295277 g c₀ R₀ hR hg₀ w497378 => by
  obtain ⟨C, b₀, hC, w180622⟩ := w180622 g R₀ hR hg₀
  obtain ⟨_, -, w823203⟩ := w823203 g
  obtain ⟨c₁, e₁, sz⟩ := w794540 C hC
  obtain ⟨c₂, b₂, r1⟩ := r1 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := w536902 w395834 gp g c₁ c₂ R₀ hR hg₀ (by
    have w277002 := fun j => w299695.w090616.v570375 (j := j) (zero_le_one.trans hC) (w299695.w956890 (k := 1) b₀)
    refine w299695.up (w299695.v791119 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)) b₂
  obtain ⟨c₄, b₄, w750059⟩ := w108554 en w902116 g c₀ R₀ hR hg₀ w497378
  refine ⟨2 * (c₃ + c₄), (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 5) b₃)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 5) b₄)
    refine w299695.up (w299695.v791119 (k := 5) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN w841755 cl q0 w087246 ne => ?_⟩
  let β : Bool → w467740 g := fun j => cond j (α * κ⁻¹) α
  have D' := (w295277 g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (w295277 g).2 α _ ha.1.1
  obtain ⟨w643958, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (w823203 𝔥 _ N v ((w811016 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α w643958 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := w075585 D'.two
  have w745764 : 1 ≤ Real.exp Y := by linarith [w075585 hY]
  obtain ⟨w617143, w020316, w209388, -⟩ := sz _ hE
  have m0 := D.w002935.mem _ D.base.2.2.2.1
  have m1 := D'.w002935.mem _ D'.base.2.2.2.1
  have mb' := (w982188 w079641 α w841755).1
  have mk := (w982188 w079641 κ w841755).1
  have w779527 : v089970 (α * κ⁻¹).1 (v089970 κ.1 b) = v089970 α.1 b := by rw [← w963817 w079641 _ _ w841755, inv_mul_cancel_right]
  have hb' := w006661 hb le
  have w747348 := (((w180622 _ (m1 false)).2.2.2 _ mb').2 _ w745764 ((((w180622 _ (m0 false)).2.2.2 _ w841755).2 _ w745764 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have w105579 := (((w180622 _ (m0 true)).2.2.2 _ mk).2 _ w745764 w087246).2.2.2.1 (α * κ⁻¹)
  rw [w779527] at w105579
  have w583709 := w006661 ((((w180622 _ mb').2.2.2 _ (m1 true)).2 _ w745764
    (((w180622 _ (m1 true)).2.2.2 _ mb').2 _ w745764 w105579).1).2.2.2.2.1 _ w747348)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have w236842 : ∀ j, ∀ x ∈ A, ∀ B, w488775 B (w040329 (v481252 β τ₀ j)) → _ := fun j x hx B h =>
    (((w180622 _ (m1 j)).2.2.2 _ (w982188 w079641 _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, w681938 (w419497 (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨w006661 (w236842 false x hx _ hb').1 w209388, w006661 (w236842 false x hx _ hb').2 w209388⟩
    · exact ⟨w006661 (w236842 true x hx _ w583709).1 w020316, w006661 (w236842 true x hx _ w583709).2 w020316⟩
  have w995636 : (fun _ => v089970 α.1 b) ∈ closure (v481252 β '' 𝒯) := by
    have co : ContinuousOn (v481252 β) {τ | ∀ j, τ j ∈ w499241 g} := continuousOn_pi.2 fun j => by
      simp only [v481252, (w079641 g).1]
      exact ((w079641 g).2.2.2 _ ((w079641 g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (v089970 κ.1 b) b) (by rintro (_ | _); exacts [w841755, mk])).mono
      D.w002935.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact w779527.symm
  have hs' : v481252 β s ∈ v481252 β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ w643958 N _ ((w249014 g).2 G _ _ D'.w002935).1 D.gen (hE.trans w617143) sh ⟨w995636, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.w002935.mem _ hs'⟩ ((w811016 g _).2.1 w643958 ha'.1).1 hp' (hN.trans (le.trans w617143)) fun h => ne ?_).imp
    (fun h => g1 _ (w920146 (up hY (by omega)) (w750059 G _ _ A _ _ _ D' hb' _ hs' w643958 ha' h)))
    fun ⟨m, w456038, w475049, w303567⟩ => ?_
  · have : v089970 (κ * α⁻¹).1 (v089970 (α * κ⁻¹).1 (s true)) = v089970 (κ * α⁻¹).1 (v089970 α.1 (s false)) := congrArg _ h
    rwa [← w963817 w079641 _ _ (D.w002935.mem s hs _), ← w963817 w079641 _ _ (D.w002935.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, v834731 w079641] at this
  · obtain ⟨w219439, n1, w570428, w074350⟩ := fin G _ _ A 1 _ K m D.gen (D'.w002935.four true) (D'.w002935.four false) D'.two
      (hE.trans w617143) (w006661 w136660 (by linarith)) (sh true) (sh false) w456038 w475049
    refine ⟨w219439, n1, w570428.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => w785669 (fun γ h => ?_) (by omega)
      (w074350 l hl hd _ (w416691 (α * κ⁻¹) * v' * w416691 (α * κ⁻¹)⁻¹) fun h => w303567 l _ fun γ => by
        simpa only [mul_one, ← w027128] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : w416691 (w419497 (β true) (ρ true) γ) * 1 * w416691 (w419497 (β false) (ρ false) γ)⁻¹ =
          w416691 (α * κ⁻¹) * w416691 (ρ true γ * κ * (ρ false γ)⁻¹) * w416691 α⁻¹ := by
        simp only [mul_one, ← w027128, w478986, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert w307545 (w899084 (w416691 (α * κ⁻¹)) h) (w416691 α⁻¹) using 1
      generalize w416691 (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) w416691 δ * x * w107333 α * v * w416691 α⁻¹ - w416691 δ * v' * w107333 δ * x * w416691 α⁻¹
end w810138.w527224.G
end

section
set_option linter.deprecated false
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}
theorem w958770 : w468798.w153466 → w166321 → w843285 → w413465 → w831189 → w296383 := by
  intro w367541 _ w535883 w261492 w705567 g c₀ d _ R₀ hR hg₀ w497378 _
  obtain ⟨c1, b₁, h1⟩ := w535883 g c₀ R₀ hR hg₀ w497378
  obtain ⟨c2, b₂, h2⟩ := w261492 g c₀ R₀ hR hg₀ w497378
  obtain ⟨w915672, b₃, h3⟩ := w705567 g c₀ R₀ hR hg₀ w497378
  refine ⟨(c1 + 2) * (c2 + w915672) + 2, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 6) b₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 6) b₂)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 6) b₃)
    refine w299695.up (w299695.v791119 (k := 6) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun e _ X h S Γ ρ hX a1 a2 a3 w560602 w531508 w142267 a7 w955566 w595379 => ?_⟩
  obtain ⟨r, y, n, β, w443008, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 w560602 w531508 w142267 a7 w955566 w595379
  refine ⟨r, y, n, β, w443008, T, hP, fun s hs 𝔥 N v K κ w747348 w583709 w462446 => ?_⟩
  by_cases w387345 : v721114 (sym (w701003 false s.2.1)) (X ^ ((c1 + 2) * (c2 + w915672) + 2))
  · exact Or.inl w387345
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have w537358 : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + w915672, ¬ v721114 (sym (w701003 false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => w387345 (w616716 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ w537358 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ w537358 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + w915672, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + w915672))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ w537358) hc))
  have hN := w462446.trans (Real.exp_le_exp.2 hXY)
  have w313712 : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + w915672))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((w226910 (B := (X + K) ^ ((c1 + 2) * (c2 + w915672))) _ _ (fun i => ?_) fun i => ?_).imp
    fun w219439 h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, w977758 (fun u => w701003 false (β i u).1) b ∧ w977758 (fun u => w701003 true (β i u).1) (w177209 (κ i) b)
    swap
    · exact ⟨1, one_pos, w313712, fun _ _ _ h => absurd h hb⟩
    by_cases w713276 : w701003 true s.2.1 = w177209 (κ i) (w701003 false s.2.1)
    · exact ⟨1, one_pos, w313712, fun _ _ _ _ h => absurd w713276 h⟩
    obtain ⟨b, l1, w079641⟩ := hb
    have hk := w197376 w367541 (κ i) l1.1
    obtain ⟨w219439, n1, w570428, w074350⟩ := (h2 Γ ρ (w869194 S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ w747348 w583709 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (w701003 j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (w647973.tendsto _).comp l1.2
          · rw [← hk]
            exact (w647973.tendsto _).comp w079641.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.w059037 i).2 (t * I) (by simpa [v017302] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ w079641)
      fun h => w713276 (((w367541 g).2.1 _).1.symm.trans (congrArg w074208 h))).resolve_left (hno _ (by omega))
    exact ⟨w219439, n1, w570428.trans (hB _ (by omega)), fun l hl hd _ _ v' => w674167 (w074350 l hl hd v') (by nlinarith)⟩
  · by_cases w713276 : ρ false (T i) = 1
    · exact ⟨1, one_pos, w313712, fun _ _ _ h => absurd w713276 h⟩
    obtain ⟨w219439, n1, w570428, w074350⟩ := (h3 Γ ρ (w869194 S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ w747348 w583709 hN (hE i false).1
      w713276 (hP.w317477 i false).1 (hP.w317477 i false).2).resolve_left (hno _ (by omega))
    exact ⟨w219439, n1, w570428.trans (hB _ (by omega)), fun l hl hd _ => w674167 (w074350 l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + w915672)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + w915672))) := by gcongr <;> linarith
      _ = _ := by ring
end w810138.w527224
end
