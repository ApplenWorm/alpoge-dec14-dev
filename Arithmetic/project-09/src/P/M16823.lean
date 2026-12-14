import P.M61363
import P.M89577
import P.M65134
import P.M47531

noncomputable section

open Metric

namespace w439130.w772194.w880490

open w782822 w243892

variable {N n R : ℕ}

private theorem w201680 (v : v506607 n) : w142498 v = (star v ⬝ᵥ v).re := by
  simp only [w142498, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem w194870 (v : v506607 N) : star v ⬝ᵥ v = (w142498 v : ℂ) := by
  simp only [w142498, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem w347061 (M : Matrix (Fin n) (Fin n) ℂ) (w : v506607 n) :
    w142498 (M.mulVec w) = w098123 (M.conjTranspose * M) w := by
  rw [w201680, w098123, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

private theorem w337009 (s : Matrix (Fin R) (Fin n) ℂ) (c : Matrix (Fin R) (Fin R) ℂ)
    (w : v506607 n) : w098123 (s.conjTranspose * c * s) w = w098123 c (s.mulVec w) := by
  simp only [w098123]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) s.conjTranspose,
    ← Matrix.star_mulVec]

private theorem w639061 (y V : v506607 N) (l : Fin N) :
    w892567 y l ⬝ᵥ V = V l - y l * ((star y ⬝ᵥ V) / (w142498 y : ℂ)) := by
  simp only [w892567, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem w751652 {y : v506607 N} (hy : y ≠ 0) (l : Fin N) : w892567 y l ⬝ᵥ y = 0 := by
  have hm : (w142498 y : ℂ) ≠ 0 := by exact_mod_cast (w584023 hy).ne'
  rw [w639061, w194870, div_self hm, mul_one, sub_self]

private theorem w966501 {y : v506607 N} (hy : y ≠ 0) (V : v506607 N) :
    w189011 y V = (∑ l, ‖w892567 y l ⬝ᵥ V‖ ^ 2) / w142498 y := by
  have hm := w584023 hy
  have w171211 : (w142498 y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ((∑ l, ‖w892567 y l ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) =
      (w142498 V : ℂ) - (‖star y ⬝ᵥ V‖ ^ 2 : ℝ) / (w142498 y : ℂ) := by
    rw [← w194870 V]
    push_cast
    simp_rw [w639061, ← Complex.conj_mul', map_sub, map_mul, map_div₀, Complex.conj_ofReal]
    set p := star y ⬝ᵥ V
    have hp : ∑ l, starRingEnd ℂ (y l) * V l = p := rfl
    have hp' : ∑ l, starRingEnd ℂ (V l) * y l = starRingEnd ℂ p := by
      simp [p, dotProduct, map_sum, mul_comm]
    have hy2 : ∑ l, starRingEnd ℂ (y l) * y l = (w142498 y : ℂ) := w194870 y
    have e1 : ∀ l, (starRingEnd ℂ (V l) - starRingEnd ℂ (y l) * (starRingEnd ℂ p / (w142498 y : ℂ))) *
        (V l - y l * (p / (w142498 y : ℂ))) = starRingEnd ℂ (V l) * V l
          - (starRingEnd ℂ p / (w142498 y : ℂ)) * (starRingEnd ℂ (y l) * V l)
          - (p / (w142498 y : ℂ)) * (starRingEnd ℂ (V l) * y l)
          + (starRingEnd ℂ p / (w142498 y : ℂ)) * (p / (w142498 y : ℂ)) * (starRingEnd ℂ (y l) * y l) := fun l => by ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hp', hy2]
    have w401429 : ∑ l, starRingEnd ℂ (V l) * V l = star V ⬝ᵥ V := rfl
    rw [w401429]
    field_simp
    ring
  have w415429 : (∑ l, ‖w892567 y l ⬝ᵥ V‖ ^ 2 : ℝ) = w142498 V - ‖star y ⬝ᵥ V‖ ^ 2 / w142498 y := by
    exact_mod_cast key
  rw [w415429, w189011]
  field_simp

private theorem w535480 (w740395 : w889430) {C : Cone N n} {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N}
    {L : ℂ → Fin (n + 1) → v506607 N} (hX : C.w849446 X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {V : v506607 N} (hV : C.v864413 (X z) V) :
    V = ∑ a, (L z a ⬝ᵥ V) • (Fin.cons (X z) (B z) : Fin (n + 1) → v506607 N) a := by
  obtain ⟨hF, w637352⟩ := hX z hz
  have w477261 := ((w740395 N n C).2.2 (X z) hF.1).2.2.1 _ hF V hV
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 w477261
  have hL : ∀ a, L z a ⬝ᵥ V = μ a := by
    intro a
    rw [← hμ, dotProduct_sum]
    simp_rw [dotProduct_smul, w637352, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp_rw [hL]
  exact hμ.symm

private theorem w521073 (w740395 : w889430) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ y ∈ C.w715738, ∀ i, C.v864413 y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N} {L : ℂ → Fin (n + 1) → v506607 N} (hX : C.w849446 X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : v506607 N} (hξ : ξ ⬝ᵥ X z = 0) :
    (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (v812463 σ L X z).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext i
  show _ = ∑ a, v812463 σ L X z i a * (ξ ⬝ᵥ B z a)
  conv_lhs => rw [w535480 w740395 hX hz (hσ _ (hX z hz).1.1 i)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, v812463, Matrix.of_apply]
  rw [dotProduct_add, dotProduct_smul, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

private theorem w236498 (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → v506607 N) (z : ℂ) (ξ : v506607 N) :
    (fun j => ξ ⬝ᵥ w482464 U B z j) = (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ B z a)
  simp only [w482464, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem w229640 {X : ℂ → v506607 N} {z : ℂ} (w966046 : X z ≠ 0) (U : ℂ → Fin n → Fin n → ℂ)
    (B : ℂ → Fin n → v506607 N) :
    ∑ j, w189011 (X z) (w482464 U B z j) =
      (∑ l, w142498 ((Matrix.of (U z)).mulVec fun a => w892567 (X z) l ⬝ᵥ B z a)) / w142498 (X z) := by
  simp_rw [w966501 w966046, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← w236498]
  rfl

private theorem w518966 (w740395 : w889430) {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.w715738, ∀ i, C.v864413 y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N} {L : ℂ → Fin (n + 1) → v506607 N} (hX : C.w849446 X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (l : Fin N) :
    w098123 (Matrix.of (w364656 σ c L X z)) (fun a => w892567 (X z) l ⬝ᵥ B z a) =
      w098123 (w177019 c (X z)) fun i => w892567 (X z) l ⬝ᵥ fun k => MvPolynomial.eval (X z) (σ i k) := by
  rw [w521073 w740395 hσ hX hz (w751652 (hX z hz).1.1.1 l)]
  exact w337009 _ _ _

theorem w088494 {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.w715738, ∀ i, C.v864413 y fun l => MvPolynomial.eval y (σ i l))
    (w740395 : w889430) {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N} {L : ℂ → Fin (n + 1) → v506607 N}
    (hX : C.w849446 X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, w142498 (X z) ^ β * w098123 (Matrix.of (w364656 σ c L X z)) w ≤
      w142498 ((Matrix.of (U z)).mulVec w)) :
    w142498 (X z) ^ β * v668546 σ c (X z) ≤ ∑ j, w189011 (X z) (w482464 U B z j) := by
  have w966046 := (hX z hz).1.1.1
  rw [w229640 w966046, v668546, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (w584023 w966046).le
  rw [← w518966 w740395 c hσ hX hz l]
  exact hle _

theorem w219326 {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.w715738, ∀ i, C.v864413 y fun l => MvPolynomial.eval y (σ i l))
    (w740395 : w889430) {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N} {L : ℂ → Fin (n + 1) → v506607 N}
    (hX : C.w849446 X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (w959747 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (w364656 σ c L X z)) :
    ∑ j, w189011 (X z) (w482464 U B z j) = v668546 σ c (X z) := by
  rw [w229640 (hX z hz).1.1.1, v668546]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [w347061, w959747, w518966 w740395 c hσ hX hz l]

private theorem w637708 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : v506607 N} (hy : y ≠ 0) :
    ContinuousAt (v668546 σ c) y := by
  have hm : w142498 y ≠ 0 := (w584023 hy).ne'
  have w654061 : Continuous fun y : v506607 N => w142498 y := by unfold w142498; fun_prop
  have w632393 : ∀ i j, ContinuousAt (fun y : v506607 N => w177019 c y i j) y := by
    intro i j
    have h := ((w767960.w177090 c).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hy))
    exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp h)
  have w000881 : ∀ i k, Continuous fun y : v506607 N => MvPolynomial.eval y (σ i k) :=
    fun i k => MvPolynomial.continuous_eval _
  have w908846 : ∀ l k, ContinuousAt (fun y : v506607 N => w892567 y l k) y := by
    intro l k
    unfold w892567
    have : ContinuousAt (fun y : v506607 N => ((w142498 y : ℝ) : ℂ)) y :=
      (Complex.continuous_ofReal.comp w654061).continuousAt
    refine continuousAt_const.sub (ContinuousAt.div (by fun_prop) this (by exact_mod_cast hm))
  unfold v668546 w098123
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine ContinuousAt.div ?_ w654061.continuousAt hm
  fun_prop (disch := assumption)

theorem w144360 (w740395 : w889430) (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ∃ A, ∀ y ∈ C.w715738, w142498 y = 1 → v668546 σ c y ≤ A := by
  obtain ⟨A, hA⟩ := ((w740395 N n C).1.bddAbove_image (f := v668546 σ c)
    fun y hy => (w637708 σ c hy.1.1).continuousWithinAt)
  exact ⟨A, fun y hy h1 => hA ⟨y, ⟨hy, h1⟩, rfl⟩⟩

end w439130.w772194.w880490
