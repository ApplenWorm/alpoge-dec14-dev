import P.M23005
import P.M59757

set_option autoImplicit false

noncomputable section
namespace w228282.B
open Matrix Complex w810138

variable {g r : ℕ}

def w916375 (y : w613553 (g + r) → ℚ) (n : Fin g → ℤ) : Fin (g + r) → ℝ :=
  fun j => Fin.addCases (fun i => (n i : ℝ)) (fun _ => 0) j - y (.inr j)
def v054026 {κ : Type} (u : κ → ℝ) : κ → ℂ := fun j => (u j : ℂ)
def w827376 {κ : Type} (u : κ → ℚ) : κ → ℝ := fun j => (u j : ℝ)
def w633501 (T : w300491 (g + r)) (y : w613553 (g + r) → ℚ) (n : Fin g → ℤ) : ℂ :=
  ex (v054026 (w916375 y n) ⬝ᵥ T *ᵥ v054026 (w916375 y n) / 2 + ((w916375 y n ⬝ᵥ w827376 (y ∘ .inl) + w827376 (y ∘ .inr) ⬝ᵥ w827376 (y ∘ .inl) / 2 : ℝ) : ℂ))
def w351761 (y : w613553 (g + r) → ℚ) : w613553 g → ℚ := fun i => y (w694113 g r (.inl i))
def w128421 (y : w613553 (g + r) → ℚ) : Fin r → ℚ := fun j => y (.inl (Fin.natAdd g j))
def v817012 (y : w613553 (g + r) → ℚ) : Fin r → ℚ := fun j => -y (.inr (Fin.natAdd g j))

theorem w389724 {κ : Type} [Fintype κ] (u v : κ → ℝ) : ((u ⬝ᵥ v : ℝ) : ℂ) = v054026 u ⬝ᵥ v054026 v := by simp [dotProduct, v054026]

theorem w948258 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℝ) (v : κ → ℝ) : v054026 (A *ᵥ v) = v708981 A *ᵥ v054026 v := by
  ext i; simp [mulVec, dotProduct, v054026, v708981]

theorem w717227 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℚ) (v : κ → ℚ) : w827376 (A *ᵥ v) = w343542 A *ᵥ w827376 v := by
  ext i; simp [mulVec, dotProduct, w827376, w343542]

theorem w171396 (T : w300491 (g + r)) (y : w613553 (g + r) → ℚ) : v956908 T y = ∑' n, w633501 T y n := by
  refine tsum_congr fun n => ?_
  have hu : (fun j => Fin.addCases (motive := fun _ => ℂ) (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      v054026 (w916375 y n) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [v054026, w916375, sub_eq_add_neg]
  have ha : (fun j => -(y (.inr j) : ℂ)) = -v054026 (w827376 (y ∘ .inr)) := by funext j; simp [v054026, w827376]
  have hb : (fun j => (y (.inl j) : ℂ)) = v054026 (w827376 (y ∘ .inl)) := by funext j; simp [v054026, w827376]
  simp only []
  rw [hu, ha, hb, w633501, ofReal_add, ofReal_div, w389724, w389724, neg_dotProduct]
  congr 1
  push_cast; ring

theorem w152066 {R : Type} [CommRing R] (u v : Fin (g + r) → R) :
    u ⬝ᵥ v = (u ∘ Fin.castAdd r) ⬝ᵥ (v ∘ Fin.castAdd r) + (u ∘ Fin.natAdd g) ⬝ᵥ (v ∘ Fin.natAdd g) :=
  Fin.sum_univ_add _

theorem w494401 {T : w300491 (g + r)} (hT : T.IsSymm) (y : w613553 (g + r) → ℚ) (n : Fin g → ℤ) :
    w633501 T y n = w741193 (v918804 T) (w827376 (w351761 y)) (w476996 T *ᵥ v054026 (w827376 (v817012 y))) n *
      ex (v054026 (w827376 (v817012 y)) ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ v054026 (w827376 (v817012 y)) + v054026 (w827376 (w128421 y))) / 2) := by
  have e1 : v054026 (w916375 y n) ∘ Fin.castAdd r = v722287 n - v799816 (w827376 (w351761 y)) := by
    funext i; simp only [v054026, w916375, Function.comp, Fin.addCases_left, ofReal_sub, ofReal_intCast]; rfl
  have e2 : v054026 (w916375 y n) ∘ Fin.natAdd g = v054026 (w827376 (v817012 y)) := by funext i; simp [v054026, w916375, w827376, v817012]
  have w694113 : v054026 (w827376 (y ∘ .inr)) ∘ Fin.natAdd g = -v054026 (w827376 (v817012 y)) := by funext i; simp [v054026, w827376, v817012]
  have w033666 : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.castAdd r =
      v918804 T *ᵥ (u ∘ Fin.castAdd r) + w476996 T *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => w152066 _ _
  have w574061 : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.natAdd g = (w476996 T)ᵀ *ᵥ (u ∘ Fin.castAdd r) +
      T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => by
    refine (w152066 _ _).trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg (· * _) (hT.apply _ _)
  rw [w633501, w741193, ← w958366, ofReal_add, ofReal_div, w389724, w389724, w152066, w152066 (v054026 (w916375 y n)),
    w152066 (v054026 (w827376 (y ∘ .inr))), w033666, w574061, e1, e2, w694113,
    show v054026 (w827376 (y ∘ .inl)) ∘ Fin.castAdd r = v452230 (w827376 (w351761 y)) from rfl,
    show v054026 (w827376 (y ∘ .inr)) ∘ Fin.castAdd r = v799816 (w827376 (w351761 y)) from rfl,
    show v054026 (w827376 (y ∘ .inl)) ∘ Fin.natAdd g = v054026 (w827376 (w128421 y)) from rfl]
  generalize v722287 n - v799816 (w827376 (w351761 y)) = u
  generalize v054026 (w827376 (v817012 y)) = m
  congr 1
  have h : m ⬝ᵥ (w476996 T)ᵀ *ᵥ u = u ⬝ᵥ w476996 T *ᵥ m := by rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  simp only [dotProduct_add, neg_dotProduct, h]
  push_cast; ring

theorem w535391 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (y : w613553 (g + r) → ℚ) :
    Summable fun n => ‖w633501 T y n‖ := by
  have e : ∀ (x : w613553 g → ℝ) z n, w741193 (v918804 T) x z n =
      w994896.term (v918804 T) (Sum.elim (v452230 x + z) (v799816 x)) n * ex (-(v799816 x ⬝ᵥ z) / 2) := fun x z n => by
    show _ = ex ((v722287 n - v799816 x) ⬝ᵥ v918804 T *ᵥ (v722287 n - v799816 x) / 2 + (v722287 n - v799816 x) ⬝ᵥ (v452230 x + z) +
      v799816 x ⬝ᵥ (v452230 x + z) / 2) * _
    rw [w741193, ← w958366, dotProduct_add (v799816 x)]
    congr 1; ring
  simp only [w494401 hT.1, e, norm_mul]
  exact ((w994896.w942234 hT.2 _).mul_right _).mul_right _

theorem w893089 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (m : Fin r → ℝ) : w391663 (v918804 T) (w340883 T *ᵥ m) = w476996 T *ᵥ v054026 m := by
  have hu : IsUnit ((v918804 T).map im).det := hT.2.2.det_pos.ne'.isUnit
  refine funext fun j => Complex.ext ((congrFun (w492695 _ _) j).trans ?_) ((congrFun (w113290 _ _) j).trans ?_)
  · show ((((w476996 T).map re - (v918804 T).map re * (((v918804 T).map im)⁻¹ * (w476996 T).map im)) *ᵥ m) -
      (v918804 T).map re *ᵥ ((-(((v918804 T).map im)⁻¹ * (w476996 T).map im)) *ᵥ m)) j = _
    rw [mulVec_mulVec, ← sub_mulVec, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
    simp [mulVec, dotProduct, re_sum, v054026]
  · show (-((v918804 T).map im *ᵥ ((-(((v918804 T).map im)⁻¹ * (w476996 T).map im)) *ᵥ m))) j = _
    rw [mulVec_mulVec, Matrix.mul_neg, neg_mulVec, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
    simp [mulVec, dotProduct, im_sum, v054026]

theorem w924391 {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (y : w613553 (g + r) → ℚ) :
    v956908 T y = v269580 (v918804 T) (w827376 (w351761 y)) (w340883 T *ᵥ w827376 (v817012 y)) *
      ex (v054026 (w827376 (v817012 y)) ⬝ᵥ (w833695 T *ᵥ v054026 (w827376 (v817012 y)) + v054026 (w827376 (w128421 y))) / 2) := by
  rw [w171396, tsum_congr (w494401 hT.1 y), tsum_mul_right, v255247 (τ := v918804 T) hT.2.1, w893089 hT, mul_comm (ex _), mul_assoc,
    ← w958366, show v799816 (w340883 T *ᵥ w827376 (v817012 y)) = v054026 ((w340883 T).toRows₂ *ᵥ w827376 (v817012 y)) from rfl, w948258, w833695]
  generalize v054026 (w827376 (v817012 y)) = m
  generalize v708981 (w340883 T).toRows₂ = V
  have h1 : m ⬝ᵥ (Vᵀ * w476996 T) *ᵥ m = V *ᵥ m ⬝ᵥ w476996 T *ᵥ m := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : m ⬝ᵥ ((w476996 T)ᵀ * V) *ᵥ m = V *ᵥ m ⬝ᵥ w476996 T *ᵥ m := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  refine congrArg (w326395 _ _ _ * ex ·) ?_
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, h1, h2, smul_eq_mul]
  ring

theorem w186915 (hA : w468798.w073886) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (y : w613553 (g + r) → ℚ) :
    AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => v956908 (Matrix.of T') y) T := by
  obtain ⟨lam, hl, hY⟩ := w994896.w982392 hT.2.2
  let ℓ : (Fin g → ℤ) → (Fin (g + r) → Fin (g + r) → ℂ) →L[ℂ] ℂ := fun n => LinearMap.toContinuousLinearMap
    { toFun := fun T' => Real.pi * I * (v054026 (w916375 y n) ⬝ᵥ Matrix.of T' *ᵥ v054026 (w916375 y n))
      map_add' := fun A B => by rw [← Matrix.of_add_of, add_mulVec, dotProduct_add, mul_add]
      map_smul' := fun s A => by rw [← Matrix.smul_of, smul_mulVec, dotProduct_smul]; simp; ring }
  have hℓ : ∀ n T', ℓ n T' = Real.pi * I * (v054026 (w916375 y n) ⬝ᵥ Matrix.of T' *ᵥ v054026 (w916375 y n)) := fun _ _ => rfl
  let c : (Fin g → ℤ) → ℂ := fun n => ex ((w916375 y n ⬝ᵥ w827376 (y ∘ .inl) + w827376 (y ∘ .inr) ⬝ᵥ w827376 (y ∘ .inl) / 2 : ℝ) : ℂ)
  have e : ∀ T' n, w633501 (Matrix.of T') y n = c n * exp (ℓ n T') := fun T' n => by
    rw [w633501, w958366, mul_comm, hℓ]
    congr 1
    rw [ex]; congr 1; ring
  have hn : ∀ n, ‖ℓ n‖ ≤ Real.pi * ((g + r + 1 : ℕ) * (w916375 y n ⬝ᵥ w916375 y n)) := fun n => by
    have h0 : 0 ≤ w916375 y n ⬝ᵥ w916375 y n := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h1 : ‖v054026 (w916375 y n) ⬝ᵥ Matrix.of A *ᵥ v054026 (w916375 y n)‖ ≤ (∑ a, |w916375 y n a|) ^ 2 * ‖A‖ := by
      rw [sq, mul_assoc, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, v054026, Complex.norm_real, Real.norm_eq_abs, Finset.sum_mul, mulVec, dotProduct]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (abs_nonneg _)
      rw [norm_mul, v054026, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (A a) b).trans (norm_le_pi_norm A a)) (abs_nonneg _)
    refine h1.trans (mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq.trans ?_) (norm_nonneg _))
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (by exact_mod_cast Nat.le_succ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => sq _))
      (by positivity) (by positivity)
  have hT₁ : T - (I * (lam / 2 : ℝ)) • (1 : w300491 (g + r)) ∈ w982834 g r := by
    have hs : (T - (I * (lam / 2 : ℝ)) • (1 : w300491 (g + r))).IsSymm := hT.1.sub (isSymm_one.smul _)
    have e1 : ((T - (I * (lam / 2 : ℝ)) • (1 : w300491 (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r)).map im =
        (T.submatrix (Fin.castAdd r) (Fin.castAdd r)).map im - (lam / 2) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    refine ⟨hs, hs.submatrix _, ?_⟩
    rw [e1]
    refine PosDef.of_dotProduct_mulVec_pos (hT.2.2.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all _)))
      fun x hx => ?_
    have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h => hx (dotProduct_self_eq_zero.1 h.symm)
    have h2 := hY x
    rw [show ∑ i, x i ^ 2 = x ⬝ᵥ x from Finset.sum_congr rfl fun _ _ => sq _] at h2
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith
  simp only [w171396, e]
  refine (hA _ _ c ℓ T (lam / 2 / (g + r + 1 : ℕ)) (by positivity)
    (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (w535391 hT₁ y))).1
  rw [show w633501 (T - (I * (lam / 2 : ℝ)) • (1 : w300491 (g + r))) y n = _ from e _ n, norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have e2 : ℓ n (T - (I * (lam / 2 : ℝ)) • (1 : w300491 (g + r))) =
      ℓ n T + ((Real.pi * (lam / 2 * (w916375 y n ⬝ᵥ w916375 y n)) : ℝ) : ℂ) := by
    show Real.pi * I * (v054026 (w916375 y n) ⬝ᵥ (T - (I * (lam / 2 : ℝ)) • (1 : w300491 (g + r))) *ᵥ v054026 (w916375 y n)) =
      Real.pi * I * (v054026 (w916375 y n) ⬝ᵥ T *ᵥ v054026 (w916375 y n)) + _
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, ← w389724, smul_eq_mul]
    generalize w916375 y n ⬝ᵥ w916375 y n = w
    push_cast
    linear_combination (-(Real.pi : ℂ) * (lam / 2) * w) * I_mul_I
  refine le_trans ?_ (congrArg re e2).ge
  rw [add_re, ofReal_re]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hn n) (by positivity)).trans (le_of_eq ?_))
  field_simp

end w228282.B
