module
public import P.M88718
public import P.M83029

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428.w362550
open MvPolynomial

def w529298 (r : ℝ) : ℕ → ℕ → ℝ := fun i j =>
  if i = 3 ∧ j = 1 then 1 else if i = 0 ∧ j = 3 then -r else 0

def w605156 (g : w260135) : ℕ → ℕ → ℝ := fun i j =>
  ((g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℚ) : ℝ)

theorem w764559 (r : ℝ) : w476273 (w529298 r) 54 := by
  intro i j h
  simp only [w529298] at h
  split_ifs at h with h1 h2
  · omega
  · omega
  · exact absurd rfl h

theorem w648435 (r u v : ℝ) : w650713 (w529298 r) u v = u ^ 3 * v - r * v ^ 3 := by
  simp [w650713, w529298, Finset.sum_range_succ]
  ring

theorem w626463 (r u v : ℝ) :
    w593185 (w529298 r) 1 0 u v = 3 * u ^ 2 * v := by
  simp [w593185, w529298, Finset.sum_range_succ]

theorem w282194 (r u v : ℝ) :
    w593185 (w529298 r) 0 1 u v = u ^ 3 - 3 * r * v ^ 2 := by
  simp [w593185, w529298, Finset.sum_range_succ]
  ring

theorem w506774 (r u v : ℝ) :
    w593185 (w529298 r) 2 0 u v = 3 * u * v := by
  simp [w593185, w529298, Finset.sum_range_succ]

theorem w776680 (r u v : ℝ) :
    w593185 (w529298 r) 1 1 u v = 3 * u ^ 2 := by
  simp [w593185, w529298, Finset.sum_range_succ]

theorem w110604 (r u v : ℝ) :
    w593185 (w529298 r) 0 2 u v = -(3 * r * v) := by
  simp only [w593185, w529298, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  exact Or.inl (mul_comm r 3)

theorem w753170 (i j : ℕ) :
    (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = i ∧
      (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by
  simp

theorem w136059 {g : w260135} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) :
    w476273 (w605156 g) 48 := by
  intro i j h
  have hc : g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
    intro h0
    exact h (by simp [w605156, h0])
  have hm := hg _ (MvPolynomial.mem_support_iff.mpr hc)
  obtain ⟨h0, h1⟩ := w753170 i j
  rw [h0, h1] at hm
  omega

theorem v626171 {g : w260135} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (a b : ℚ) :
    eval ![a, b] g = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 4,
      g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j := by
  classical
  set e : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  have he : Set.InjOn e ↑(Finset.range 5 ×ˢ Finset.range 4) := by
    intro p _ q _ h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp only [e, (w753170 _ _).1, (w753170 _ _).2] at h0 h1
    exact Prod.ext h0 h1
  have hsub : g.support ⊆ (Finset.range 5 ×ˢ Finset.range 4).image e := by
    intro m hm
    have := hg m hm
    refine Finset.mem_image.mpr ⟨(m 0, m 1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · ext k
      fin_cases k <;> simp [e]
  rw [MvPolynomial.eval_eq', ← Finset.sum_product' (f := fun i j =>
    g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j)]
  rw [Finset.sum_subset hsub, Finset.sum_image he]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [e, Fin.prod_univ_two, (w753170 _ _).1,
      (w753170 _ _).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

theorem v994837 {g : w260135} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (r : ℚ) (z : ℤ × ℤ) :
    ((val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z : ℚ) : ℝ) =
      w650713 (w529298 r + w605156 g) (z.1 : ℝ) (z.2 : ℝ) := by
  rw [w829128, w648435]
  have w107972 : val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z =
      (z.2 : ℚ) * ((z.1 : ℚ) ^ 3 - r * (z.2 : ℚ) ^ 2) + eval ![(z.1 : ℚ), (z.2 : ℚ)] g := by
    simp [val, ev]
  rw [w107972, v626171 hg]
  simp only [w650713, w605156]
  push_cast
  ring

def w923736 (e s u v : ℝ) : Prop :=
  e * s ^ 12 ≤ u ∧ e * u ≤ s ^ 12 ∧ e * s ^ 18 ≤ v ∧ e * v ≤ s ^ 18

theorem w442872 {e t x : ℝ} (he : 0 < e) (ht : 0 ≤ t) (hx : e * t ≤ x)
    (hx' : e * x ≤ t) : |x| ≤ (1 + 1 / e) * t := by
  have hx0 : 0 ≤ x := le_trans (mul_nonneg he.le ht) hx
  rw [abs_of_nonneg hx0]
  have h1 : x ≤ 1 / e * t := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ he, mul_comm]
    exact hx'
  nlinarith

theorem w923736.v434802 {e s u v : ℝ} (he : 0 < e) (hs : 1 ≤ s) (h : w923736 e s u v) :
    |u| ≤ (1 + 1 / e) * s ^ 12 ∧ |v| ≤ (1 + 1 / e) * s ^ 18 := by
  have hs0 : 0 ≤ s := by linarith
  exact ⟨w442872 he (pow_nonneg hs0 _) h.1 h.2.1,
    w442872 he (pow_nonneg hs0 _) h.2.2.1 h.2.2.2⟩

theorem w021077 {γ : ℕ → ℕ → ℝ} (hγ : w476273 γ 48) {e : ℝ} (he : 0 < e) (r : ℝ) :
    ∃ K₁ : ℝ, ∀ s u v : ℝ, 1 ≤ s → w923736 e s u v → |w650713 (w529298 r + γ) u v| ≤ s ^ 27 →
      |u ^ 3 - r * v ^ 2| ≤ K₁ * s ^ 30 := by
  set K : ℝ := 1 + 1 / e with w423438
  set B : ℝ := w560409 γ * K ^ 7 with w332491
  refine ⟨(1 + B) / e, fun s u v hs w046396 w107972 => ?_⟩
  obtain ⟨hu, w573381⟩ := w046396.v434802 he hs
  have hK : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hP : |w650713 γ u v| ≤ B * s ^ 48 := by
    have := w422631 hγ 0 0 hK hs hu w573381
    simpa [w558051, w332491] using this
  have hsplit : w650713 (w529298 r + γ) u v = v * (u ^ 3 - r * v ^ 2) + w650713 γ u v := by
    rw [w829128, w648435]
    ring
  have hs0 : 0 < s := by linarith
  have w162504 : 0 < e * s ^ 18 := by positivity
  have w961853 : 0 < v := lt_of_lt_of_le w162504 w046396.2.2.1
  have w353514 : s ^ 27 ≤ s ^ 48 := pow_le_pow_right₀ hs (by norm_num)
  have w137697 : v * |u ^ 3 - r * v ^ 2| ≤ (1 + B) * s ^ 48 := by
    have habs : |v * (u ^ 3 - r * v ^ 2)| ≤
        |w650713 (w529298 r + γ) u v| + |w650713 γ u v| := by
      have : v * (u ^ 3 - r * v ^ 2) = w650713 (w529298 r + γ) u v - w650713 γ u v := by
        rw [hsplit]
        ring
      rw [this]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos w961853] at habs
    linarith
  have w800715 : e * s ^ 18 * |u ^ 3 - r * v ^ 2| ≤ v * |u ^ 3 - r * v ^ 2| :=
    mul_le_mul_of_nonneg_right w046396.2.2.1 (abs_nonneg _)
  have hgoal : |u ^ 3 - r * v ^ 2| * (e * s ^ 18) ≤ (1 + B) / e * s ^ 30 * (e * s ^ 18) := by
    have w759487 : (1 + B) / e * s ^ 30 * (e * s ^ 18) = (1 + B) * s ^ 48 := by
      field_simp
    rw [w759487]
    linarith
  exact le_of_mul_le_mul_right hgoal w162504

end w439130.v648205.w626428.w362550
