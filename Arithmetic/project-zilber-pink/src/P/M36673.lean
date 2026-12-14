import P.M76016
import P.M47899
import P.M48218
import P.M18852

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v568754
open Matrix Complex Set Filter Topology w174642.B w174642.w370419
open w581521.w964983 (v930430 w488775)
open v805736.w418758
open v805736.w446365 (w844588)
open w581521.w964983 (v376252)
variable {D : w063846} {x y : w295602 D.n ℝ} {f f' : w295602 D.n ℝ → ℂ} {Γ : Subgroup (w473129 D.n)} {k : ℕ}

def w605533 {n : ℕ} (S : Set (w295602 n ℝ)) (K : Type) [NormedField K] : Subring (w295602 n ℝ → K) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
  one_mem' := ⟨1, 0, fun _ _ => by simp⟩
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  neg_mem' := fun ⟨C, k, h⟩ => ⟨C, k, fun y u => (norm_neg _).trans_le (h y u)⟩
  mul_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨C * C', k + k', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨|C| + |C'|, k + k', fun y u => by
    have q : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (k.le_add_right k')) (by positivity) (abs_nonneg _)))
      ((h' y u).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (k'.le_add_left k)) (by positivity)
        (abs_nonneg _))))⟩
section
variable {n : ℕ} {S : Set (w295602 n ℝ)} {K a b a' : Type} [NormedField K]
theorem w540864 (z : K) : (fun _ => z) ∈ w605533 S K := ⟨‖z‖, 0, fun _ _ => by simp⟩
theorem w473002 {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∑ i ∈ s, g i y) ∈ R := Finset.sum_fn s g ▸ R.sum_mem h
theorem w755863 {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∏ i ∈ s, g i y) ∈ R := Finset.prod_fn s g ▸ R.prod_mem h
def w347849 (S : Set (w295602 n ℝ)) (A : w295602 n ℝ → Matrix a b K) : Prop := ∀ i j, (fun y => A y i j) ∈ w605533 S K
theorem w347849.c (A : Matrix a b K) : w347849 S fun _ => A := fun _ _ => w540864 _
theorem w347849.mul [Fintype b] {A : w295602 n ℝ → Matrix a b K} {B : w295602 n ℝ → Matrix b a' K} (h : w347849 S A) (h' : w347849 S B) :
    w347849 S fun y => A y * B y := fun i j => w473002 fun l _ => mul_mem (h i l) (h' l j)
theorem w347849.v957874 {A B : w295602 n ℝ → Matrix a b K} (h : w347849 S A) (z : K) (h' : w347849 S B) : w347849 S fun y => A y + z • B y :=
  fun i j => add_mem (h i j) (mul_mem (w540864 z) (h' i j))
theorem w347849.ad (L : w148367 n) {v : w295602 n ℝ → w295602 n K} (h : ∀ y i, ‖v y i‖ ≤ ‖y i‖) : w347849 S fun y => ad L K (v y) := fun i j => by
  simp only [w581521.ad, Matrix.sum_apply]
  exact w473002 fun l _ => mul_mem ⟨1, 1, fun y _ => (h y l).trans ((norm_le_pi_norm y l).trans (by simp))⟩ (w540864 _)
end
theorem w433509 (h : D.w750543 f) (h0 : ∀ y ∈ D.X, f y ≠ 0) : D.w750543 f⁻¹ :=
  let ⟨φ, a, b⟩ := h
  ⟨φ⁻¹, a.inv (forall_mem_image.2 fun y u => b y u ▸ h0 y u), fun y u => congrArg Inv.inv (b y u)⟩
def w499379 (D : w063846) : Subring (w295602 D.n ℝ → ℂ) where
  carrier := {f | D.w750543 f}
  one_mem' := ⟨1, differentiableOn_const _, fun _ _ => rfl⟩
  zero_mem' := ⟨0, differentiableOn_const _, fun _ _ => rfl⟩
  neg_mem' := fun ⟨φ, a, b⟩ => ⟨-φ, a.neg, fun y u => congrArg Neg.neg (b y u)⟩
  mul_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ * ψ, a.mul a', fun y u => congrArg₂ (· * ·) (b y u) (b' y u)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ + ψ, a.add a', fun y u => congrArg₂ (· + ·) (b y u) (b' y u)⟩
def w457948 (D : w063846) : Subring (w295602 D.n ℝ → ℂ) := w499379 D ⊓ w605533 D.X ℂ
theorem w605324 (z : ℂ) : (fun _ => z) ∈ w457948 D := ⟨⟨fun _ => z, differentiableOn_const _, fun _ _ => rfl⟩, w540864 z⟩
theorem w271985 {κ : Type} {θ : w295602 D.n ℝ → κ → ℂ} (h : ∀ i, (fun y => θ y i) ∈ w457948 D) (P : MvPolynomial κ ℂ) :
    (fun y => MvPolynomial.eval (θ y) P) ∈ w457948 D := by
  simp only [MvPolynomial.eval_eq]
  exact w473002 fun _ _ => mul_mem (w605324 _) (w755863 fun i _ => pow_mem (h i) _)
theorem w963817 {n : ℕ} (γ δ : w473129 n) (y) : v089970 (γ * δ) y = v089970 γ (v089970 δ y) :=
  (congrArg (· *ᵥ y) (w283727 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem v834731 {n : ℕ} (y) : v089970 (1 : w473129 n) y = y := (congrArg (· *ᵥ y) w533388).trans (one_mulVec y)
theorem w303234 {n : ℕ} (γ : w473129 n) (y) : v089970 γ⁻¹ (v089970 γ y) = y := by rw [← w963817, inv_mul_cancel, v834731]
theorem v905798 (lv : F.w249175) {M : ℕ} {γ : w473129 D.n} (h : γ ∈ D.w499190 M) : w323984 D.L D.y₀ γ := (((lv D M).1 γ).1 h).1
theorem w893910 (lv : F.w249175) {M : ℕ} {γ : w473129 D.n} (h : γ ∈ D.w499190 M) (u : y ∈ D.X) : v089970 γ y ∈ D.X :=
  (v905798 lv h).2.le ⟨y, u, rfl⟩
theorem w648609 (lv : F.w249175) {γ : w473129 D.n} (h : w323984 D.L D.y₀ γ) : γ ∈ D.w499190 1 :=
  ((lv D 1).1 γ).2 ⟨h, fun _ _ => one_dvd _⟩
theorem w341202 {n : ℕ} {Γ : Subgroup (w473129 n)} {W : Set (w295602 n ℝ)} : w059429 Γ W = W ↔ ∀ γ ∈ Γ, ∀ x ∈ W, v089970 γ x ∈ W :=
  ⟨fun e γ u x v => e.le ⟨γ, u, x, v, rfl⟩, fun h => Subset.antisymm (fun _ ⟨γ, u, x, v, e⟩ => e ▸ h γ u x v)
    fun x v => ⟨1, one_mem _, x, v, (v834731 x).symm⟩⟩
theorem w112835 (ho : w444342) {γ : w473129 D.n} (a : w323984 D.L D.y₀ γ) (h : f ∈ w457948 D) : (fun y => f (v089970 γ y)) ∈ w457948 D := by
  obtain ⟨C, k, b⟩ := h.2
  obtain ⟨B, w858269, hB⟩ := (w656176 ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨((ho D).2.1 f h.1).2.2 γ a, |C| * (1 + B) ^ k, k, fun y u => (b _ (a.2.le ⟨y, u, rfl⟩)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  have : ‖v089970 γ y‖ ≤ B * ‖y‖ := hB y
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg _)

theorem w692588 (fr : w640954) {γ : w473129 D.n} (a : w323984 D.L D.y₀ γ) (u : y ∈ D.X) :
    ‖D.w825404 (v930430 D γ) y‖ ^ 2 * v376252 D (v089970 γ y) = v376252 D y ∧ ∀ g, D.w825404 (g * v930430 D γ) y = D.w825404 g (v089970 γ y) * D.w825404 (v930430 D γ) y := by
  obtain ⟨B, _, d, c, c0, -, ⟨E, e⟩, h⟩ := fr D
  obtain ⟨f, -, -, g1, w630743, -⟩ := h y u
  obtain ⟨-, -, -, g2, w367541, k⟩ := h _ (a.2.le ⟨y, u, rfl⟩)
  obtain ⟨w, -, w247127, w187560⟩ := (k _ (w677642 a f)).2
  replace w247127 : w656176 ℂ γ * v795964 D B y = v795964 D B (v089970 γ y) * w := w247127
  replace e : ∀ F : Matrix (Fin D.n) (Fin (w293545 D.L D.y₀)) ℂ, d F = (E * F).det := e
  clear h k
  rw [(w630743 (v930430 D γ)).symm.trans w187560]
  refine ⟨mul_left_cancel₀ c0.ne' (by rw [← g1, ← w896533 a, w247127, w174642.w370419.v376252, g2, mul_left_comm]), fun g => ?_⟩
  rw [← w630743, ← w367541, e, e, ← det_mul]
  exact congrArg det (show E * (g * w656176 ℂ γ * v795964 D B y) = E * (g * v795964 D B (v089970 γ y)) * w by
    simp only [Matrix.mul_assoc, w247127])
theorem v952775 : w262933 := fun lv cone fr D => by
  obtain ⟨-, -, -, -, C, c, c1, -⟩ := cone D
  refine ⟨⟨C, c, fun y u => (c1 y u).2.2.2.1.trans_eq (mul_right_comm _ _ _)⟩, fun Γ le =>
    ⟨fun γ _ u => w893910 lv (le γ.2) u, fun y _ => v834731 y, fun γ δ y u => ⟨w963817 _ _ y,
    (congrArg (D.w825404 · y) (w283727 γ.1 δ.1)).trans ((w692588 fr (v905798 lv (le δ.2)) u).2 _)⟩, fun γ y u => ?_,
    fun y u => ⟨Real.sqrt_pos.2 (c1 y u).1, le_add_of_nonneg_right (norm_nonneg y)⟩, ⟨1 + C, 2, two_pos, fun y u => ?_⟩, ?_⟩⟩
  · rw [← (w692588 fr (v905798 lv (le γ.2)) u).1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sq_sqrt (c1 y u).1.le, mul_add, mul_one, mul_comm]
    exact add_le_add (c1 y u).2.1 (c1 y u).2.2.1
  clear c1
  have a : w347849 D.X (ad D.L ℝ) := w347849.ad D.L fun _ _ => le_rfl
  have t := (w347849.c 1).v957874 2 (a.mul a)
  obtain ⟨B, k, hB⟩ := w473002 (s := Finset.univ) fun i _ => add_mem ((w347849.c (-w825663 D.L ℝ)).mul t i i)
    (t.mul (w347849.c (-(w825663 D.L ℝ)⁻¹)) i i)
  have b : ∀ y ∈ D.X, ∀ i, D.w569409 y i i ≤ |B| * (1 + ‖y‖) ^ k ∧ (D.w569409 y)⁻¹ i i ≤ |B| * (1 + ‖y‖) ^ k := fun y u i => by
    have p : (D.w569409 y).PosDef := (v749107 u).2
    have e : (D.w569409 y)⁻¹ = (1 + (2 : ℝ) • (ad D.L ℝ y * ad D.L ℝ y)) * -(w825663 D.L ℝ)⁻¹ := inv_eq_left_inv (by
      have := (v749107 u).1
      rw [w063846.w569409, mul_assoc, neg_mul_neg, nonsing_inv_mul_cancel_left _ _ (w084195 D.mem).isUnit, two_smul, two_smul]
      linear_combination (norm := noncomm_ring) 4 * ad D.L ℝ y * this)
    have q := (le_abs_self _).trans ((hB y u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
    simp only [Pi.add_apply, ← e, neg_mul] at q
    rw [← sq] at q
    have r := (Finset.single_le_sum (fun l _ => (add_pos p.diag_pos p.inv.diag_pos).le) (Finset.mem_univ i)).trans q
    exact ⟨by linarith [p.inv.diag_pos (i := i)], by linarith [p.diag_pos (i := i)]⟩
  have r : ∀ γ : Γ, 0 ≤ ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := w766719 (fun (γ : Γ) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ 1 1
    (fun γ => le_add_of_nonneg_right (r γ)) fun γ p => by
      linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ p)]
  refine ⟨k * m, _, hm.mul_left ((1 + Fintype.card (Fin D.n × Fin D.n) * (2 * |B|)) ^ m), fun γ y u => ?_⟩
  have w109143 := v905798 lv (le γ.2)
  have u' := w893910 lv (le γ.2) u
  have e : (w656176 ℝ γ.1)ᵀ * (D.w569409 (v089970 γ.1 y) * w656176 ℝ γ.1) = D.w569409 y := by
    have := w787498 (R := ℝ) w109143 y
    conv_rhs => rw [w063846.w569409, ← w924887 w109143]
    simp only [w063846.w569409, sq, neg_mul, mul_neg, mul_assoc, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm]
    rw [← mul_assoc (w656176 ℝ γ.1), this, mul_assoc, this]
    rfl
  have p1 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg y))
  have p2 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg (v089970 γ.1 y)))
  have w042049 := r γ
  have w182631 := Finset.sum_le_card_nsmul Finset.univ (fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|)
    (2 * |B| * ((1 + ‖y‖) ^ k * (1 + ‖v089970 γ.1 y‖) ^ k)) fun p _ => by
      have c := w885205 (Q := D.w569409 (v089970 γ.1 y)) (v749107 u').2 (w656176 ℝ γ.1 *ᵥ Pi.single p.2 1) p.1
      rw [mulVec_mulVec, ← vecMul_transpose (w656176 ℝ γ.1), ← dotProduct_mulVec, mulVec_mulVec, e, single_dotProduct,
        one_mul, mulVec_single_one, col_apply, vecMul_transpose, mulVec_single_one] at c
      refine c.trans ((add_le_add (b _ u' _).2 (b _ u _).1).trans ?_)
      nlinarith [mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p1) (zero_le_one.trans p2)),
        mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p2) (zero_le_one.trans p1))]
  rw [Finset.card_univ, nsmul_eq_mul] at w182631
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, mul_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]

theorem w807794 (nu : w181703) (h : D.w750543 f) (b : w488775 D k f) : f ∈ w457948 D := by
  obtain ⟨C, n, hν⟩ := (nu D).1
  obtain ⟨B, b⟩ := b
  refine ⟨h, 1 + B * C ^ k, n * k, fun x v => ?_⟩
  have w462446 := one_le_pow₀ (n := n * k) (le_add_of_nonneg_right (norm_nonneg x))
  have w810668 : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le (hν x v)) (by positivity)) (norm_nonneg _)
  have w623347 := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) (hν x v))).trans (le_of_eq_of_le
    (by rw [mul_pow, mul_pow, ← pow_mul]; ring) (mul_le_mul_of_nonneg_right (b x v)
      (show 0 ≤ C ^ k * (1 + ‖x‖) ^ (n * k) by positivity)))
  nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
theorem w507898 : w488775 D k f ↔ ∃ B : ℝ, ∀ y ∈ D.X, ‖f y‖ * √(v376252 D y) ^ k ≤ B := by
  have e : ∀ y, ‖f y‖ ^ 2 * v376252 D y ^ k = (‖f y‖ * √(v376252 D y) ^ k) ^ 2 := fun y => by
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (show 0 ≤ v376252 D y from norm_nonneg _)]
  simp only [w488775, e]
  exact ⟨fun ⟨B, h⟩ => ⟨√B, fun y u => Real.le_sqrt_of_sq_le (h y u)⟩,
    fun ⟨B, h⟩ => ⟨B ^ 2, fun y u => pow_le_pow_left₀ (by positivity) (h y u) 2⟩⟩
theorem w820943 (z : ℂ) : (fun _ => z) ∈ w296653 D Γ := ⟨0, (w605324 z).1, fun _ _ _ _ => by simp, ‖z‖ ^ 2, fun _ _ => by simp⟩
theorem w583675 (h : f ∈ w296653 D Γ) (h' : f' ∈ w296653 D Γ) : f * f' ∈ w296653 D Γ := by
  obtain ⟨k, a, b, C, c⟩ := h
  obtain ⟨k', a', b', C', c'⟩ := h'
  refine ⟨k + k', (w499379 D).mul_mem a a', fun γ u y v => by rw [Pi.mul_apply, b γ u y v, b' γ u y v, Pi.mul_apply]; ring,
    C * C', fun y v => ?_⟩
  have : 0 ≤ v376252 D y := norm_nonneg _
  rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem v407508 (ch : w832119) (hx : x ∈ D.X) {T : Set (w295602 D.n ℝ)} (hT : T.Finite) :
    T ⊆ D.X → ∃ f ∈ w457948 D, f x ≠ 0 ∧ ∀ y ∈ T, y ≠ x → f y = 0 := fun s => by
  classical
  obtain ⟨-, b, -, -, ψ, -, c⟩ := ch D
  obtain ⟨B, hB⟩ := b.exists_norm_le
  have : ∀ y ∈ T, ∃ f ∈ w457948 D, f x ≠ 0 ∧ (y ≠ x → f y = 0) := fun y u => by
    by_cases e : y = x
    · exact ⟨1, one_mem _, one_ne_zero, fun n => absurd e n⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun z : D.co D.y₀ x = D.co D.y₀ y => e (by rw [← c y (s u), ← z, c x hx])
    exact ⟨_, (w457948 D).sub_mem (x := fun z => D.co D.y₀ z i) ⟨⟨_, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩, B, 0,
      fun z v => by simpa using (norm_le_pi_norm _ i).trans (hB _ ⟨z, v, rfl⟩)⟩ (w605324 (D.co D.y₀ y i)),
      sub_ne_zero.2 hi, fun _ => sub_self _⟩
  choose! g g1 g2 w731638 using this
  exact ⟨_, w755863 (s := hT.toFinset) fun y u => g1 y (hT.mem_toFinset.1 u),
    Finset.prod_ne_zero_iff.2 fun y u => g2 y (hT.mem_toFinset.1 u),
    fun y u n => Finset.prod_eq_zero (hT.mem_toFinset.2 u) (w731638 y u n)⟩
theorem v392561 (lv : F.w249175) (ho : w444342) (nu : w181703) (le : Γ ≤ D.w499190 1) (h : f ∈ w457948 D) : ∀ᶠ k in atTop, w488423 D Γ k f ∈ D.w414667 ∧
    w403676 D Γ k (w488423 D Γ k f) ∧ w488775 D k (w488423 D Γ k f) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => f (v089970 γ.1 y) / D.w825404 (v930430 D γ.1) y ^ k := by
  have K := (nu D).2 Γ le
  obtain ⟨C, n, hν⟩ := (nu D).1
  filter_upwards [K.v832321 h.2, K.w569409 h.2] with k w475049 w303567
  have m : ∀ R : ℝ, ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R →
      ‖f (v089970 γ.1 y) / D.w825404 (v930430 D γ.1) y ^ k‖ ≤ u γ := fun R => by
    obtain ⟨w, w247127, w187560⟩ := w303567 R
    refine ⟨_, w247127.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    have w905775 : 1 ≤ √(v376252 D y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul (show 0 ≤ v376252 D y from norm_nonneg _), Real.one_le_sqrt, ← mul_assoc, mul_comm (v376252 D y)]
      exact (hν y t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r n)
        (pos_of_mul_pos_left (one_pos.trans_le (hν y t)) (by positivity)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) w905775)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (w187560 γ y t r) (by positivity)
  exact ⟨w807794 nu ((ho D).2.2 Γ _ (fun γ => (w499379 D).mul_mem (w112835 ho (v905798 lv (le γ.2)) h).1
    (w433509 ((w499379 D).pow_mem ((ho D).1 (v930430 D γ.1)) k) fun y t => pow_ne_zero _ (K.w833129 γ t))) m) (w507898.2 w475049),
    fun γ v y t => K.v008408 k ⟨γ, v⟩ t, w507898.2 w475049, fun y t => (m _).elim fun u a =>
      a.1.of_norm_bounded fun γ => a.2 γ y t le_rfl⟩
theorem w879371 : w957045 := fun lv ch ho nu D Γ le => ⟨fun _ h => v392561 lv ho nu le h, fun p hp => by
  have K := (nu D).2 Γ le
  obtain ⟨Q, w087246, w105579, w358612⟩ := v407508 ch hp ((K.fin hp).image fun γ : Γ => v089970 γ.1 p) (forall_mem_image.2 fun γ _ => K.mem γ p hp)
  obtain ⟨e, c, e0, c0, l⟩ := K.v054060 hp
  exact ⟨Q, w087246, e, e0, fun h u => ⟨(w457948 D).mul_mem u w087246, fun h0 => (l _ ((w457948 D).mul_mem u w087246).2 fun γ a b =>
    mul_eq_zero_of_right _ (w358612 _ ⟨γ, a, rfl⟩ b)).eventually_ne (mul_ne_zero c0 (mul_ne_zero h0 w105579))⟩⟩⟩
theorem w398010 : w210211 := fun lv ch ho nu D Γ le => by
  have K := (nu D).2 Γ le
  have s : w296653 D Γ ⊆ D.w414667 := fun f ⟨_, a, _, b⟩ => w807794 nu a b
  refine ⟨s, fun W => ⟨fun ⟨T, t, e⟩ => ⟨⟨T, t.trans s, e⟩, w341202.2 fun γ u x v => e.ge ⟨K.mem ⟨γ, u⟩ x (e.le v).1,
    fun f b => (t b).elim fun k c => by rw [c.2.1 γ u x (e.le v).1, (e.le v).2 f b, mul_zero]⟩⟩, fun ⟨h, e⟩ =>
      w844588.2 ⟨(w844588.1 h).1, fun x u z => ?_⟩⟩, fun y hy T t1 t2 n => ?_⟩
  · obtain ⟨f, w747348, w583709, w462446⟩ := (w844588.1 h).2 x u z
    obtain ⟨Q, -, d, d0, q⟩ := (w879371 lv ch ho nu D Γ le).2 x u
    obtain ⟨m, m1, w066881⟩ := (((q f w747348).2 w583709).and ((tendsto_id.const_mul_atTop' d0).eventually
      (v392561 lv ho nu le (q f w747348).1))).exists
    exact ⟨_, ⟨_, w066881.1.1, w066881.2.1, w066881.2.2.1⟩, m1, fun y t => (tsum_congr fun γ : Γ => div_eq_zero_iff.2
      (.inl (mul_eq_zero_of_left (w462446 _ (w341202.1 e γ.1 γ.2 y t)) _))).trans tsum_zero⟩
  have : ∀ t ∈ T, ∃ f ∈ w296653 D Γ, f y ≠ 0 ∧ f t = 0 := fun t u => by
    have ht := t1 u
    have F := ((K.fin hy).image fun γ : Γ => v089970 γ.1 y).union ((K.fin ht).image fun γ : Γ => v089970 γ.1 t)
    have F' := union_subset (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(v376252 D y) ≤ √(v376252 D (v089970 γ.1 y))}) => K.mem γ y hy)
      (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(v376252 D t) ≤ √(v376252 D (v089970 γ.1 t))}) => K.mem γ t ht)
    obtain ⟨P, p1, p2, w042049⟩ := v407508 ch hy F F'
    obtain ⟨Q, w087246, w105579, w358612⟩ := v407508 ch ht F F'
    obtain ⟨d, c, d0, c0, l⟩ := K.v054060 hy
    obtain ⟨e, c', e0, w090228, l'⟩ := K.v054060 ht
    have n1 : ∀ γ : Γ, v089970 γ.1 t ≠ y := fun γ z => n ⟨γ.1, γ.2, t, u, z.symm⟩
    have i := tendsto_id.const_mul_atTop' d0
    have i' := tendsto_id.const_mul_atTop' e0
    have a := (((l' Q w087246.2 fun γ a => w358612 _ (.inr ⟨γ, a, rfl⟩)).comp i).mul
      ((l P p1.2 fun γ a => w042049 _ (.inl ⟨γ, a, rfl⟩)).comp i')).sub
      (((l' P p1.2 fun γ a _ => w042049 _ (.inr ⟨γ, a, rfl⟩) (n1 γ)).comp i).mul
      ((l Q w087246.2 fun γ a _ => w358612 _ (.inl ⟨γ, a, rfl⟩) fun z => n1 γ⁻¹ (z ▸ w303234 γ.1 y)).comp i'))
    rw [w042049 t (.inr ⟨1, (congrArg (fun z => √(v376252 D z)) (v834731 t)).ge, v834731 t⟩) (v834731 t ▸ n1 1 :), mul_zero,
      zero_mul, sub_zero] at a
    obtain ⟨m, m1, ⟨a1, a2, a3, -⟩, w747348, w583709, w462446, -⟩ := ((a.eventually_ne (mul_ne_zero (mul_ne_zero w090228 w105579)
      (mul_ne_zero c0 p2))).and ((i.comp i').eventually ((v392561 lv ho nu le p1).and (v392561 lv ho nu le w087246)))).exists
    simp only [Function.comp, id, mul_left_comm e] at m1 a1 a2 a3 w747348 w583709 w462446
    obtain ⟨A, a3⟩ := w507898.1 a3
    obtain ⟨B, w462446⟩ := w507898.1 w462446
    generalize d * (e * m) = k at *
    refine ⟨fun z => w488423 D Γ k Q t * w488423 D Γ k P z - w488423 D Γ k P t * w488423 D Γ k Q z, ⟨k, (w499379 D).sub_mem
      ((w499379 D).mul_mem (w605324 _).1 a1.1) ((w499379 D).mul_mem (w605324 _).1 w747348.1), fun γ v z w => by
        simp only [a2 γ v z w, w583709 γ v z w]; ring, w507898.2 ⟨‖w488423 D Γ k Q t‖ * A + ‖w488423 D Γ k P t‖ * B, fun z w => ?_⟩⟩, m1,
      sub_eq_zero.2 (mul_comm _ _)⟩
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (a3 z w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (w462446 z w) (norm_nonneg _))
  clear t1 n
  induction T, t2 using Set.Finite.induction_on with
  | empty => exact ⟨_, w820943 1, one_ne_zero, nofun⟩
  | insert _ _ ih =>
    obtain ⟨⟨f, a, b, c⟩, h⟩ := forall_mem_insert.1 this
    obtain ⟨f', a', b', c'⟩ := ih h
    exact ⟨_, w583675 a a', mul_ne_zero b b', forall_mem_insert.2 ⟨mul_eq_zero_of_left c _,
      fun t u => mul_eq_zero_of_right _ (c' t u)⟩⟩
theorem w540123 (h : w403676 D Γ k f) (n : ℕ) : w403676 D Γ (n * k) (f ^ n) := fun γ u y v => by
  rw [Pi.pow_apply, h γ u y v, Pi.pow_apply]
  ring
theorem w095070 : w220525 := fun lv w603763 D M κ _ θ 𝒯 _ _ b W => by
  obtain ⟨s, c, -⟩ := w603763 D (D.w499190 M) fun _ u => w648609 lv (v905798 lv u)
  obtain ⟨k, w450000, w338389⟩ := b.full
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, w341202.2 fun γ u x v => e.ge ⟨w893910 lv u (e.le v).1, fun f z => ?_⟩⟩,
    fun h => w844588.2 ⟨(w844588.1 h.1).1, fun x u z => ?_⟩⟩
  · obtain ⟨j, P, p, -, rfl⟩ := t u
    exact ((w338389 j _).2 ⟨P, p, fun _ _ => rfl⟩).1
  · obtain ⟨j, P, p, -, rfl⟩ := t z
    exact (((w338389 j _).2 ⟨P, p, fun _ _ => rfl⟩).2 γ u x (e.le v).1).trans (mul_eq_zero_of_right _ ((e.le v).2 _ z))
  · obtain ⟨f, f1, f2, w207706⟩ := (w844588.1 ((c W).2 h)).2 x u z
    obtain ⟨j, -, l, -⟩ := id f1
    obtain ⟨P, p, e⟩ := (w338389 j (f ^ k)).1 ⟨(w457948 D).pow_mem (s f1) k, w540123 l k⟩
    exact ⟨_, ⟨j, P, p, fun _ => trivial, rfl⟩, (e x u).symm.trans_ne (pow_ne_zero k f2), fun y v =>
      (e y ((w844588.1 h.1).1 v)).symm.trans ((pow_eq_zero_iff w450000.ne').2 (w207706 y v))⟩

theorem w676138 : w400997 := fun lv fr ho D Γ le W => by
  obtain ⟨B, T, d, c, c0, w464246, ⟨E, e⟩, h⟩ := fr D
  have w293545 : ∀ (F : Matrix (Fin D.n) (Fin (w581521.w293545 D.L D.y₀)) ℂ) (u : w427199 (w581521.w293545 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  have up : ∀ f k, w232148 D.L D.y₀ Γ k f → (fun y => f (v795964 D B y)) ∈ w296653 D Γ ∧ ∀ y ∈ D.X, f (v795964 D B y) = 0 ↔
      ∀ F, w012146 D.L D.y₀ y F → f F = 0 := fun f k a => by
    obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨k, ⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((w559466 ξ).mul (w174642.w484517.w964983.const _)).v361912.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y u => ⟨fun z F b => ?_, fun z => z _ (h y u).1⟩⟩
    · have u' := w893910 lv (le v) u
      obtain ⟨w, w579066, w247127, w187560⟩ := ((h _ u').2.2.2.2.2 _ (w677642 (v905798 lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w w579066).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (w187560.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f w247127.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, w579066, w247127, -⟩ := ((h y u).2.2.2.2.2 F b).2
      exact (congrArg f w247127).trans ((mul_eq_zero_iff_right (pow_ne_zero k w579066)).1 ((a.wt _ _ (h y u).1 w w579066).trans z))
  have w807418 : ∀ f ∈ w296653 D Γ, ∃ f' k, w232148 D.L D.y₀ Γ k f' ∧ ∀ y ∈ D.X, f y = 0 ↔ f' (v795964 D B y) = 0 := by
    rintro f ⟨k, a, l, C, hC⟩
    obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, w012146 D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((w464246 F).2 (v y F b).2)).div ((w464246 F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (w120596 b u0)).1, (v y F b).1, w293545, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, w247127, w187560⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (w677642 (v905798 lv (le t)) b)
      have a3 : d (w656176 ℂ γ * of F :) = D.w825404 (v930430 D γ) y * d F :=
        (congrArg d ((congrArg (w656176 ℂ γ * ·) w247127).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((w293545 _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) w187560.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, w579066, w247127, w187560⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 w579066
      have g : ‖((of F)ᴴ * w825663 D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * w964983.v376252 D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (w581521.w293545 D.L D.y₀)) ℂ => ‖(Gᴴ * w825663 D.L ℂ * G).det‖) w247127).trans
          ((w174642.w370419.v376252 (v795964 D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * w825663 D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, w187560, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · simp only [(v y _ (h y u).1).1, div_eq_zero_iff, pow_ne_zero k (v y _ (h y u).1).2, or_false]
  refine ⟨fun ⟨S, s, e⟩ => ⟨(fun f y => f (v795964 D B y)) '' S, forall_mem_image.2 fun f u => (s f u).elim fun k a =>
    (up f k a).1, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩, fun ⟨S, s, e⟩ => ?_⟩
  · rw [forall_mem_image]
    exact forall₂_congr fun f v => (s f v).elim fun k a => ((up f k a).2 y u).symm
  · choose! g k g1 g2 using w807418
    refine ⟨g '' S, forall_mem_image.2 fun f u => ⟨_, g1 f (s u)⟩, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩
    rw [forall_mem_image]
    exact forall₂_congr fun f v => (g2 f (s v) y u).trans ((up _ _ (g1 f (s v))).2 y u)

end w581521.v568754
