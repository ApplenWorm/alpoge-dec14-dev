import Mathlib
import P.M35830
import P.M74158
import P.M64142
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex Filter Topology
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371 w731612)
open w964983.P (w963817 w893910 w733844 w099627 w006277 w350410 v207317 v834731)
open Z.w856118 (v905798)

section w004078
variable {D : w063846} {x y z : w295602 D.n ℝ} {c k : ℕ} {γ : w473129 D.n} {ι : Type}

def w848284 (c : ℕ) (D : w063846) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < w687699 D x y ∧ w687699 D x y * (1 + v974390 D y x / c) ≤ 1 ∧
  1 ≤ w687699 D x y * (1 + v974390 D y x) ^ c ∧ v974390 D y x = v974390 D x y ∧ ∀ v, w770535 D x v ≤ (1 + √(v974390 D y x)) ^ c * w770535 D y v
def w603031 (c : ℕ) (D : w063846) : Prop := ∀ (ι : Type) (q : ι → w295602 D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ v974390 D (q i) (q j)) → (∀ i ∈ s, R ≤ v974390 D x (q i)) →
    ∑ i ∈ s, √(w687699 D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem w233945 : v974390 D x x = 0 := by simp [v974390, w770535]
theorem w056643 (h : w484133) : w741866 w603031 := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 w575353 w484959 sep w278090 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(w687699 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, w233945]))]
  refine a.2 D l δ R k _ x hx d0 d1 w575353 w484959 fun y m => ?_
  obtain ⟨i, m768693, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, w278090 i m768693, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem w057902 (h : x ∈ D.X) : (D.w569409 x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem w320918 (h : x ∈ D.X) (v : w295602 D.n ℝ) : 0 ≤ w770535 D x v := (w057902 h).posSemidef.dotProduct_mulVec_nonneg v
theorem w158901 (h : x ∈ D.X) : 0 ≤ v974390 D x y := w320918 h _
theorem w848284.w881442 (N : w848284 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : v974390 D x z ≤ 2 * v974390 D x y + 2 * ((1 + √(v974390 D x y)) ^ c * v974390 D y z) := by
  have a := w320918 hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [v974390.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [v974390]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [w770535, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem w169235 : v974390 D x y = (y - x) ⬝ᵥ D.w569409 x *ᵥ (y - x) := rfl
theorem w110545 (u : w295602 D.n ℝ) : 0 ≤ v376252 D u := norm_nonneg _
attribute [local irreducible] w687699 v974390 w964983.v376252 w063846.w825404
theorem w848284.w697829 (N : w848284 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : v974390 D x y ≤ 1) : v974390 D x z ≤ 2 * v974390 D x y + 2 * (2 ^ c * v974390 D y z) :=
  (N.w881442 hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (w158901 hy)) zero_le_two))
theorem w848284.v815630 (N : w848284 c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : w687699 D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (w158901 hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem w848284.v387518 (N : w848284 c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    w687699 D x z ^ c ≤ (2 * (1 + √(v974390 D y x)) ^ (c + 2) * c) ^ c * w687699 D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨w277002, -, w747348, w583709, -⟩ := N y hy z hz
  have t := N.w881442 (z := z) hy hx
  have d0 := w158901 (y := z) hx
  have d1 := w158901 (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [w583709] at w747348
  nth_rw 1 [← Real.sq_sqrt (w158901 (y := x) hy)] at t
  have s0 := Real.sqrt_nonneg (v974390 D y x)
  generalize √(v974390 D y x) = s at t s0 ⊢
  have w247127 := one_le_pow₀ (n := c) (le_add_of_nonneg_right s0 : 1 ≤ 1 + s)
  have e : 1 + v974390 D y z ≤ 2 * (1 + s) ^ (c + 2) * (c + v974390 D x z) := by
    rw [pow_add]
    generalize (1 + s) ^ c = w at t w247127 ⊢
    calc _ ≤ 2 * (1 * (1 + s) ^ 2) * 1 + 2 * (w * 1) * v974390 D x z := by nlinarith
      _ ≤ 2 * (w * (1 + s) ^ 2) * c + 2 * (w * (1 + s) ^ 2) * v974390 D x z := by gcongr; nlinarith
      _ = _ := by ring
  calc _ ≤ w687699 D x z ^ c * (w687699 D y z * (2 * (1 + s) ^ (c + 2) * (c + v974390 D x z)) ^ c) := le_mul_of_one_le_right (by positivity)
        (w747348.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e c) w277002.le))
    _ = (2 * (1 + s) ^ (c + 2) * (w687699 D x z * (c + v974390 D x z))) ^ c * w687699 D y z := by
        generalize 2 * (1 + s) ^ (c + 2) = A
        generalize c + v974390 D x z = B
        ring
    _ ≤ _ := by gcongr
theorem w815454 {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem w352758 {g : ℝ} (w586492 : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ w586492 g1) two_ne_zero)

variable (cn : w731612) (w193343 : w738794)
include cn
theorem w454916 (h : w323984 D.L D.y₀ γ) : v974390 D (v089970 γ x) (v089970 γ y) = v974390 D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [w169235, w169235, v089970, v089970, ← mulVec_sub, w964983.P.w713683 a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def w789056 (k : ℕ) (p : w295602 D.n ℝ) (γ : w473129 D.n) (x : w295602 D.n ℝ) : ℂ := √(v376252 D p ^ k) / D.w825404 (w595371 D p * v930430 D γ) x ^ k
include w193343
theorem w148747 (h : γ ∈ D.w499190 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.w825404 (w595371 D y * v930430 D γ) x ≠ 0 ∧
    ‖w789056 k y γ x‖ * √(v376252 D x ^ k) = √(w687699 D x (v089970 γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, v089970 γ z = y := ⟨_, w893910 (v905798 (inv_mem h)) hy, w234091.w303234 γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (w193343 D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (v905798 h))
  rw [w917840, w917840, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = v930430 D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((w733844 cn (v905798 h) hx).2.1 (w595371 D (v089970 γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @w110545 D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (w733844 cn (v905798 h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [w234091.w303234, w687699, ← e, ← (w733844 cn (v905798 h) hz).2.2, w789056, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp


omit cn w193343 in
theorem w835533 {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 fun x => f x * g x := by
  obtain ⟨φ, a, b⟩ := hf
  obtain ⟨φ', a', b'⟩ := hg
  exact ⟨fun v => φ v * φ' v, a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩

theorem w564394 (w130284 : v783488.w832119) (N : w848284 c D) (c0 : 0 < c) {Γ : Subgroup (w473129 D.n)} (le : Γ ≤ D.w499190 3) (hy : y ∈ D.X)
    {e : ℕ} (w484959 : c * e * 2 ≤ k) (w942729 : Summable fun γ : Γ => √(w687699 D D.y₀ (v089970 γ.1⁻¹ y) ^ (e * 2)))
    {ψ : w295602 D.n ℝ → ℂ} (hψ : ψ ∈ D.w414667) {B : ℝ} (w279863 : ∀ x ∈ D.X, ‖ψ x‖ ≤ B) :
    w209888.w212964 D Γ k fun x => ∑' γ : Γ, ψ (v089970 γ.1 x) * w789056 k y γ.1 x := by
  obtain ⟨ch, -⟩ := w130284 D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, w160042, hA⟩ := v783488.w309628.w747341 (toBilin' (D.w569409 D.y₀))
  have w858269 : 0 ≤ B := (norm_nonneg _).trans (w279863 _ w350410)
  have tb : ∀ (γ : Γ), ∀ x ∈ D.X, ‖w789056 k y γ.1 x‖ ≤ √(w687699 D D.y₀ (v089970 γ.1⁻¹ y) ^ (e * 2)) *
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k) * (1 + ‖x‖) ^ ((c + 2) * c * e + n * k) := by
    intro γ x q
    have m := w893910 (v905798 (inv_mem (le γ.2))) hy
    obtain ⟨w586492, g1, -, g2, -⟩ := g x q
    have w575353 := (N x q _ m).1
    have r1 := (N _ w350410 _ m).1
    have s : 1 + √(v974390 D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (v207317 x) ((Real.sqrt_le_sqrt (((w169235.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul w160042.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖w789056 k y γ.1 x‖ ≤ ‖w789056 k y γ.1 x‖ * (√(v376252 D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            w586492.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (w352758 w586492.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * w687699 D D.y₀ (v089970 γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (w148747 cn w193343 (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one w575353.le (N.v815630 q m) w484959)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.v387518 c0 q w350410 m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  refine ⟨(w964983.P.w555520 ch (F := fun (γ : Γ) x => ψ (v089970 γ.1 x) * w789056 k y γ.1 x) (q := (c + 2) * c * e + n * k)
    (fun γ => w835533 (w964983.P.w736802 ch (v905798 (le γ.2)) hψ).1 (w964983.P.w065635 ((w964983.P.w902096 D).algebraMap_mem _).1
      (w006277 cn _).1 (fun x q => (w148747 (k := 0) cn w193343 (le γ.2) q hy).1) k))
    ((w942729.mul_right (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)).mul_left B)
    fun γ => ⟨mul_nonneg w858269 (by positivity), fun x q => ?_⟩).1, fun δ d x q => ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (w279863 _ (w893910 (v905798 (le γ.2)) q)) (tb γ x q) (norm_nonneg _) w858269
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show ψ (v089970 γ.1 (v089970 δ x)) * w789056 k y γ.1 (v089970 δ x) =
      D.w825404 (v930430 D δ) x ^ k * (ψ (v089970 (γ.1 * δ) x) * w789056 k y (γ.1 * δ) x)
    rw [w963817, w789056, w789056, w099627, ← mul_assoc (w595371 D y), (w733844 cn (v905798 (le d)) q).2.1, mul_pow, ← div_div,
      mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ (w733844 cn (v905798 (le d)) q).1)]

end w004078

theorem w298511 (K V k : ℕ) (K1 : 1 ≤ K) (w844658 : 1 ≤ V) (hk : 16 * 32 ^ 3 * K * V ^ 4 ≤ k) :
    (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4) := by
  obtain ⟨j, hj⟩ : ∃ j, j = k / 16 := ⟨_, rfl⟩
  have a1 : 32 ^ 3 * K * V ^ 4 * 16 ≤ k := le_of_eq_of_le (by ring) hk
  have w630743 : 32 ^ 3 * K * V ^ 4 ≤ j := hj ▸ (Nat.le_div_iff_mul_le (by norm_num)).2 a1
  have p1 : 1 ≤ 32 ^ 3 * K * V ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have w766485 : k ≤ 32 * j := by omega
  have h4 : 4 * j ≤ k / 4 := by omega
  have nat : K * k ^ 3 * V ^ 4 ≤ j ^ 4 := calc
    K * k ^ 3 * V ^ 4 ≤ K * (32 * j) ^ 3 * V ^ 4 := by gcongr
    _ = (32 ^ 3 * K * V ^ 4) * j ^ 3 := by ring
    _ ≤ j * j ^ 3 := by gcongr
    _ = j ^ 4 := by ring
  have w105420 : (0 : ℝ) < V := by exact_mod_cast w844658
  have h1 : (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast nat
  have w136914 : (0 : ℝ) ≤ 1 / V := div_nonneg zero_le_one w105420.le
  have h2 : (j : ℝ) / V ≤ (1 + 1 / (V : ℝ)) ^ j := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / V) j
    rw [mul_one_div] at this
    linarith
  calc (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := h1
    _ ≤ ((1 + 1 / (V : ℝ)) ^ j) ^ 4 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) w105420.le) h2 4
    _ = (1 + 1 / (V : ℝ)) ^ (4 * j) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h4

theorem w423400 {a g s S B : ℝ} (a0 : 0 ≤ a) (w586492 : 0 ≤ g) (s1 : 1 / 2 ≤ s) (e : a * (g * s) ≤ B * S) :
    a * g ≤ 2 * B * S := by
  nlinarith [mul_nonneg (mul_nonneg a0 w586492) (sub_nonneg.2 s1)]

theorem w769826 {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (h : m * t ≤ 1) : (1 + t) ^ m ≤ 3 := by
  calc (1 + t) ^ m ≤ Real.exp t ^ m := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) m
    _ = Real.exp (m * t) := (Real.exp_nat_mul t m).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem w488554 (w062698 : ℝ) (T c₀ c₂ : ℕ) (w355979 : (T : ℝ) = w062698) (w418446 : 0 < w062698) (c2 : 0 < c₂) :
    w062698⁻¹ / 2 ^ (c₀ + 2) / c₂ = 1 / ((T * 2 ^ (c₀ + 2) * c₂ : ℕ) : ℝ) := by
  subst w355979
  have : (0 : ℝ) < c₂ := by exact_mod_cast c2
  push_cast
  field_simp

theorem w245075 (K V k c₀ c₂ : ℕ) (R : ℝ) (w410659 : R / c₂ = 1 / (V : ℝ)) (w943703 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂)
    (ar : (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4)) (w456038 : 1 ≤ k) :
    2 * (1 + (c₀ : ℝ)) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4)) ≤ 1 / (k : ℝ) ^ 3 := by
  have w105420 : (0 : ℝ) ≤ 1 / (V : ℝ) := by positivity
  have w450000 : (0 : ℝ) < k := by exact_mod_cast w456038
  rw [w410659, ← mul_div_assoc, ← mul_assoc, ← w943703, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact ar

set_option maxHeartbeats 1000000 in
theorem w942161 (cn : w731612) (w130284 : v783488.w832119) : w199617 := fun w193343 nu ta w398810 n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := w056643 ta n
  obtain ⟨w930378, w398810⟩ := w398810 n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  refine ⟨4 * w930378 + A + K, fun D X hn hs hX Z k y b ℓ w456816 hk hb hl => ?_⟩
  have hy : y ∈ D.X := w456816.1
  have N : w848284 c₀ D := fun x a y b => let ⟨u1, w780697, w991243, u4, _⟩ := nu D hn x a y b
    ⟨u1, w780697, w991243, ((w193343 D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ w930378 := ⟨_, rfl⟩
  rw [← hW] at hk
  have w926680 : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have w176945 : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have w784683 : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have w500368 : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * w930378) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left w926680 A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * w930378) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * w930378 + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have w449211 : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have w639194 : c₂ ≤ k := by omega
  have w240333 : c₀ * c₂ * 2 ≤ k := by omega
  have w886891 : c₀ ≤ k := by omega
  have w456038 : 1 ≤ k := by omega
  have w122443 : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨w062698, w351038⟩ : ∃ w062698 : ℝ, w062698 = ((X : ℝ) + Z + 2) ^ w930378 := ⟨_, rfl⟩
  have w559282 : (T : ℝ) = w062698 := by rw [w351038, hT, hW]; push_cast; ring
  have w418446 : 0 < w062698 := w559282 ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have w517873 : 1 ≤ w062698 := w559282 ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = w062698⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 w418446
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ w517873
  have w377660 : (1 : ℝ) ≤ k := by exact_mod_cast w456038
  have w451517 : 1 ≤ (k : ℝ) * δ := by
    have : w062698 ≤ k := w559282 ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ w418446, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ w451517 (by positivity)]) _
  have w991054 : ∀ γ : w473129 D.n, γ ∈ D.w499190 3 → γ ≠ 1 → δ ≤ v974390 D y (v089970 γ y) := fun γ m ne => by
    have := ((w398810 D X hn hs hX 3 Z y w456816).2 γ m ne (dvd_refl 3)).1
    rw [← w351038] at this
    refine le_of_mul_le_mul_left ?_ w418446
    rw [hδ, mul_inv_cancel₀ w418446.ne']
    exact this
  have w787915 : ∀ γ γ' : D.w499190 3, γ ≠ γ' → δ ≤ v974390 D (v089970 γ.1⁻¹ y) (v089970 γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← w454916 cn (v905798 γ.2), ← w963817, ← w963817, mul_inv_cancel, v834731]
    exact w991054 _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have w355979 : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.w499190 3)) (x : w295602 D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ v974390 D x (v089970 γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(w687699 D x (v089970 γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx w575353 w484959 w278090 => ta D hn (D.w499190 3) (fun γ => v089970 γ.1⁻¹ y) δ R k' s x hx d0 d1 w575353 w484959
      (fun γ => ⟨w893910 (v905798 (inv_mem γ.2)) hy, fun γ' ne => w787915 γ γ' ne⟩) w278090
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, w911673, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (w911673.trans ?_))
    calc (c₀ : ℝ) * min 1 (v974390 D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : w295602 D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have w279863 : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.w414667 := ⟨((w193343 D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact w279863 x hx⟩
  have w942729 : Summable fun γ : D.w499190 3 => √(w687699 D D.y₀ (v089970 γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      w355979 0 (c₂ * 2) s _ w350410 le_rfl (by omega) fun _ _ => w158901 w350410
  have w507285 : ∀ x ∈ D.X, 0 < √(v376252 D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have w482155 : ∀ x ∈ D.X, ∀ γ : D.w499190 3, ‖ψ (v089970 γ.1 x) * w789056 k y γ.1 x‖ * √(v376252 D x ^ k) ≤
      (1 + c₀) * √(w687699 D x (v089970 γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (w148747 cn w193343 γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (w279863 _ (w893910 (v905798 γ.2) hx)) (Real.sqrt_nonneg _)
  have w986635 : ∀ x ∈ D.X, Summable fun γ : D.w499190 3 => ψ (v089970 γ.1 x) * w789056 k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      w355979 0 k s x hx le_rfl w639194 fun _ _ => w158901 hx).mul_left (1 + (c₀ : ℝ))).div_const (√(v376252 D x ^ k)))
      fun γ => (le_div_iff₀ (w507285 x hx)).2 (w482155 x hx γ)
  refine ⟨fun x => ∑' γ : D.w499190 3, ψ (v089970 γ.1 x) * w789056 k y γ.1 x,
    w564394 cn w193343 w130284 N p0 le_rfl hy (e := c₂) w240333 w942729 hψ w279863, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (w986635 x hx).hasSum.mul_right (√(v376252 D x ^ k) : ℂ)
    have := w815454 hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact w482155 x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (w355979 0 k s x hx le_rfl w639194 fun _ _ => w158901 hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * w930378 + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * w930378 + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have w825419 : v974390 D y x ≤ 1 / k ^ 2 := w169235.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have w219224 : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have w824431 : 4 * w062698 ≤ (k : ℝ) := by rw [← w559282]; exact_mod_cast w122443
      rw [hδ, show w062698⁻¹ / 4 = 1 / (4 * w062698) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have w892431 : v974390 D y x ≤ 1 := w825419.trans (w219224.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have w669257 : 0 ≤ R := hR ▸ by positivity
    have w278090 : ∀ γ : D.w499190 3, γ ≠ 1 → R ≤ v974390 D x (v089970 γ.1⁻¹ y) := fun γ ne => by
      have a := w991054 _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : v974390 D y (v089970 γ.1⁻¹ y) ≤ 2 * v974390 D y x + 2 * (2 ^ c₀ * v974390 D x (v089970 γ.1⁻¹ y)) := N.w697829 hy hx w892431
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.w825404 (w595371 D y) x ^ k / (√(v376252 D y ^ k) : ℂ) := ⟨_, rfl⟩
    have w847787 := ((w193343 D y hy).2.2.1 x hx).2.1
    have s0 : (√(v376252 D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (w507285 y hy).ne'
    have h1 : w789056 k y 1 x * G = 1 := by
      rw [hG, w789056, show v930430 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have w902116 : ‖G‖ * √(w687699 D x y ^ k) = √(v376252 D x ^ k) := by
      have t1 := (w148747 (k := k) cn w193343 (one_mem (D.w499190 3)) hx hy).2
      rw [inv_one, w964983.P.v834731] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ w687699 D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have w087246 : 0 ≤ v974390 D y x := w158901 hy
      have w105579 : (1 + v974390 D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have w358612 : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast w886891) (by positivity)
      have e1 : (1 + v974390 D y x) ^ (c₀ * k) ≤ 3 := w105579.trans (w769826 (by positivity) w358612)
      have w575353 : 0 ≤ w687699 D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ w687699 D x y ^ k * (1 + v974390 D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have w694113 : w687699 D x y ^ k * (1 + v974390 D y x) ^ (c₀ * k) ≤ w687699 D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 w575353
      linarith
    have sr : 1 / 2 ≤ √(w687699 D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.w499190 3, ‖ψ (v089970 γ.1 x) * w789056 k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(w687699 D x (v089970 γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact w423400 (norm_nonneg _) (norm_nonneg _) sr (by rw [w902116]; exact w482155 x hx γ)
    have h := (w986635 x hx).hasSum.mul_right G
    have t1 : ψ (v089970 (1 : D.w499190 3).1 x) * w789056 k y (1 : D.w499190 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, v834731, mul_assoc, h1, mul_one]
    have key := w815454 (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.w499190 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((w355979 R k (s.erase 1) x hx w669257 w639194 fun γ m => w278090 γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have w844658 : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := w298511 K V k K1 w844658 (le_of_eq_of_le (by rw [hA, hV]; ring) w500368)
    have w739699 : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact w488554 w062698 T c₀ c₂ w559282 w418446 p2
    have w943703 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact w245075 K V k c₀ c₂ R w739699 w943703 ar w456038

end w581521.w926680
