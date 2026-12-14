module
public import P.M48005

noncomputable section

namespace w439130.w611278

open Complex Matrix Real

variable {g : ℕ}

private lemma w402575 :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have w220781 := w402575 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) w220781 (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma w371924 {lam C : ℝ} (w605702 : 0 < lam) (hC : 0 ≤ C) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-lam * ((n : ℝ) + a) ^ 2 + C * |(n : ℝ) + a|) := by
  have hs := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * lam * |a| + C) / (2 * π))
    (div_pos w605702 pi_pos) 0).mul_left (Real.exp (C * |a|))
  refine hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by rw [← abs_mul]; exact neg_abs_le _
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (n : ℝ) a) hC
  have h3 := mul_le_mul_of_nonneg_left h1 w605702.le
  have hpi : π ≠ 0 := pi_pos.ne'
  have h4 : -π * (lam / π * (n : ℝ) ^ 2 - 2 * ((2 * lam * |a| + C) / (2 * π)) * |(n : ℝ)|) =
      -lam * (n : ℝ) ^ 2 + (2 * lam * |a| + C) * |(n : ℝ)| := by
    field_simp
    ring
  rw [Int.cast_abs, h4]
  nlinarith [mul_nonneg w605702.le (sq_nonneg a)]

private lemma w885829 (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, w159613⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := w159613 hxS
  have w269974 : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := w269974.symm

private def w210298 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ)
    (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  cexp (π * I * a * ((fun j => (n j : ℂ) + (u j : ℂ) / a) ⬝ᵥ τ *ᵥ
      fun j => (n j : ℂ) + (u j : ℂ) / a) +
    2 * π * I * a * ((fun j => (n j : ℂ) + (u j : ℂ) / a) ⬝ᵥ z))

private lemma w544248 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ)
    (z : Fin g → ℂ) : w330729 a τ u z = ∑' n, w210298 a τ u z n := rfl

private lemma w453876 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ)
    (z : Fin g → ℂ) (n : Fin g → ℤ) :
    ‖w210298 a τ u z n‖ = Real.exp (-(π * a) *
      ((fun j => (n j : ℝ) + u j / a) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (n j : ℝ) + u j / a) -
      2 * π * a * ∑ j, ((n j : ℝ) + u j / a) * (z j).im) := by
  have hw : (fun j => (n j : ℂ) + (u j : ℂ) / a) = fun j => (((n j : ℝ) + u j / a : ℝ) : ℂ) := by
    funext j
    push_cast
    rfl
  rw [w210298, Complex.norm_exp, hw]
  congr 1
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma w450040 {a : ℕ} (ha : 0 < a) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (u : Fin g → ℤ) (z : Fin g → ℂ) :
    Summable fun n => ‖w210298 a τ u z n‖ := by
  obtain ⟨lam, w605702, hq⟩ := w885829 _ hτ.2
  set R : ℝ := ∑ j, |(z j).im|
  have w484762 : ∀ j, |(z j).im| ≤ R := fun j =>
    Finset.single_le_sum (f := fun j => |(z j).im|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  have w221876 : 0 ≤ R := Finset.sum_nonneg fun j _ => abs_nonneg _
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set C : ℝ := 2 * π * a * R
  have hC : 0 ≤ C := by positivity
  have w078144 : 0 < π * a * lam := by positivity
  have hs := w402575 g
    (fun j k => Real.exp (-(π * a * lam) * ((k : ℝ) + u j / a) ^ 2 + C * |(k : ℝ) + u j / a|))
    (fun j k => (Real.exp_pos _).le)
    (fun j => w371924 w078144 hC _)
  refine hs.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
  rw [w453876, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  set r : Fin g → ℝ := fun j => (n j : ℝ) + u j / a
  have w220495 : ∀ j, -(r j * (z j).im) ≤ R * |r j| := fun j => by
    calc -(r j * (z j).im) ≤ |r j * (z j).im| := neg_le_abs _
      _ = |r j| * |(z j).im| := abs_mul _ _
      _ ≤ |r j| * R := mul_le_mul_of_nonneg_left (w484762 j) (abs_nonneg _)
      _ = R * |r j| := mul_comm _ _
  have h1 : -∑ j, r j * (z j).im ≤ R * ∑ j, |r j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => w220495 j
  have h3 := mul_le_mul_of_nonneg_left (hq r) (mul_pos pi_pos ha').le
  show -(π * a) * (r ⬝ᵥ τ.map Complex.im *ᵥ r) - 2 * π * a * ∑ j, r j * (z j).im ≤
    ∑ j, (-(π * a * lam) * r j ^ 2 + C * |r j|)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π * a)
  nlinarith

private lemma w644647 {α β : ℂ} (hαβ : α + β ≠ 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (x y : Fin g → ℂ) :
    α * (x ⬝ᵥ τ *ᵥ x) + β * (y ⬝ᵥ τ *ᵥ y) = α * β / (α + β) * ((x - y) ⬝ᵥ τ *ᵥ (x - y)) +
      (α + β) * ((fun j => (α * x j + β * y j) / (α + β)) ⬝ᵥ
        τ *ᵥ fun j => (α * x j + β * y j) / (α + β)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

private lemma w357525 {α β : ℂ} (hαβ : α + β ≠ 0) (x y z : Fin g → ℂ) :
    α * (x ⬝ᵥ z) + β * (y ⬝ᵥ z) =
      (α + β) * ((fun j => (α * x j + β * y j) / (α + β)) ⬝ᵥ z) := by
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private lemma w872732 {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ) (z : Fin g → ℂ) (d m : Fin g → ℤ) :
    w210298 a τ u z (d + m) * w210298 b τ v z m =
      w307526 a b τ u v d * w210298 (a + b) τ (u + v + (a : ℤ) • d) z m := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hab : (a : ℂ) + b ≠ 0 := by exact_mod_cast (Nat.add_pos_left ha b).ne'
  set x : Fin g → ℂ := fun j => ((d + m) j : ℂ) + (u j : ℂ) / a with hx
  set y : Fin g → ℂ := fun j => (m j : ℂ) + (v j : ℂ) / b with hy
  have hxy : (fun j => (d j : ℂ) + (u j : ℂ) / a - (v j : ℂ) / b) = x - y := by
    funext j
    simp only [hx, hy, Pi.sub_apply, Pi.add_apply, Int.cast_add]
    ring
  have hw : (fun j => (m j : ℂ) + ((u + v + (a : ℤ) • d) j : ℂ) / ((a + b : ℕ) : ℂ)) =
      fun j => ((a : ℂ) * x j + b * y j) / (a + b) := by
    funext j
    simp only [hx, hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Nat.cast_add]
    field_simp
    ring
  rw [w210298, w210298, w210298, w307526, ← Complex.exp_add,
    ← Complex.exp_add]
  rw [hxy, hw]
  congr 1
  have hq := w644647 hab τ x y
  have hl := w357525 hab x y z
  push_cast
  linear_combination (π * I) * hq + (2 * π * I) * hl

public theorem w417382 : w929700 := by
  intro g a b τ ha hb hτ u v z
  have hf := w450040 ha hτ u z
  have hg := w450040 hb hτ v z
  rw [w544248, w544248, tsum_mul_tsum_of_summable_norm hf hg]
  let e : (Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → ℤ) × (Fin g → ℤ) :=
    { toFun := fun q => (q.1 + q.2, q.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun q => by simp
      right_inv := fun p => by simp }
  have hs : Summable fun p : (Fin g → ℤ) × (Fin g → ℤ) =>
      w210298 a τ u z p.1 * w210298 b τ v z p.2 := (hf.mul_norm hg).of_norm
  rw [← e.tsum_eq]
  refine ((e.summable_iff.mpr hs).tsum_prod).trans (tsum_congr fun d => ?_)
  simp only [e, Equiv.coe_fn_mk, Function.comp_apply]
  simp only [w872732 ha hb]
  rw [tsum_mul_left, w544248]

end w439130.w611278
