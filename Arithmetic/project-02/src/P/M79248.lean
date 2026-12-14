module
public import P.M30898
public import P.M81123

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267.w753611
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580 w667230
open w439130.v875870.w753611 MvPolynomial

theorem w852230 (hPL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem w667597 (hPL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w852230 hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

private theorem w710203 {K F : Type} [Field K] [Field F] (z : v294081 K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem w390056 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [w710203 z (zero_mem _)]
  exact map_zero z.φ

private theorem w300251 {K F : Type} [Field K] [Field F] (z : v294081 K F) {c : K} (h : c ∈ z.A) (n : ℕ) :
    z.val (c ^ n) = z.val c ^ n := by
  rw [w710203 z (pow_mem h n), w710203 z h, ← map_pow]
  rfl

private theorem w773996 {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    v992012 g (X i ^ a * X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem w942416 {G : ℕ → ℕ} (hS : v074912.v602443 G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : w854558 g y κ) (hφ : w854558 g y φ) (hh : w854558 g y h) (hj : w854558 g y j)
    (w018247 : φ ≠ 0) (hj0 : j ≠ 0) :
    w854558 (G (2 * g)) y ((κ / (φ * j)) ^ d * h ^ m) := by
  let E : w198150 := ⟨K, Fin n, y, hy⟩
  have h2 : g ≤ 2 * g := by omega
  refine ((hS.2.1 E (2 * g) (Fin 4)).1 ![κ, φ, h, j] _ (fun l => ?_) ?_ :)
  · fin_cases l
    exacts [w968506 h2 hκ, w968506 h2 hφ, w968506 h2 hh, w968506 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      w773996 _ _ (by omega),
      w773996 _ _ (by omega), ?_, ?_⟩
    · simp [w018247, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

private theorem w499352 {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (w513829 : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have w728137 : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have w632629 : 0 < J := by
    rcases w513829.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at w728137
      exact absurd w728137 (lt_irrefl 0)
  have w427098 : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at w728137
      exact absurd w728137 (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have w463900 := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' w728137.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) w427098.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at w463900
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have w802658 : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at w427098
          exact absurd w427098 (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log w802658 hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have w579870 : (0 : ℝ) < den := by linarith
  have w894817 : 0 ≤ Real.log B := Real.log_nonneg hB
  have w600512 : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have w137697 : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right w579870).1 w137697
  linarith

variable {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}

theorem w731343 (hPL : w110534) (w528673 : w682922) {G : ℕ → ℕ} (hG : w767388 G)
    (hS : v074912.v602443 G) (w239323 : w676429 G) {g : ℕ} (𝒜 : V.v420879 q s) (h𝒜 : 𝒜.v074912 g)
    (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (w197245 : ∀ a b, w107538 b (𝒜.τ a) = if a = b then 1 else 0) {K : V.v211053} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.w943873 (φ • v633096 𝒜.τ)) (hφ : w854558 g 𝒜.τ φ) (hκ : 𝒜.w148481 g K i κ)
    (hU : ∃ x, x ∈ (𝒜.U i).1) {Y W : V.X.IdealSheafData} {c : ℚ≥0} {h j : Fin g → V.K}
    (hYW : w959603 Y c W) (hc : c.num + c.den ≤ g) (hY : w085055 Y (𝒜.U i) h)
    (hW : w085055 W (𝒜.U i) j) (w190862 : ∀ l, w854558 g 𝒜.τ (h l) ∧ w854558 g 𝒜.τ (j l))
    {F : Type} [Field F] [NumberField F] (z : v294081 V.K F) (hz : w845992 (G (w983284 G g)) 𝒜.τ z)
    (w : w877358 F) (hb : ∀ l, w.norm (z.val (𝒜.t i l)) ≤ w.bound (v038148 (w983284 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, w854558 (G (w983284 G g)) 𝒜.τ (u l)) ∧
      (w300384 𝒜 w107538).w965591 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) - (c : ℝ) * Real.log (⨆ l, w.norm (z.val (h l))) +
          Real.log (⨆ l, w.norm (z.val (j l))) ≤
        Real.log (w.norm (z.val ((w300384 𝒜 w107538).w965591 u))) +
          Real.log (w.bound (v038148 (G (w983284 G g)))) := by
  obtain ⟨hm, w700477, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hg1 : g ≤ w983284 G g := by have := (w169921 hG (fun _ _ => 0) g 0).1; omega
  have w048693 : G g ≤ G (w983284 G g) := hG.1 hg1
  have h2g : G (2 * g) ≤ w983284 G g := by
    have h1 : 2 * g ≤ G (g + 1) := by
      have h3 := hG.2 (g + 1)
      have h4 : (g + 1 + 2) * (g + 1 + 2) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
        rw [← sq]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have h2 := w424165 hG (G (G (g + 1)))
    have h5 := hG.1 (hG.1 h1)
    show G (2 * g) ≤ G (G (G (g + 1)))
    have w911673 : G (2 * g) ≤ G (G (g + 1)) := hG.1 h1
    omega
  have w931373 : w845992 (G g) 𝒜.τ z := w584223 w048693 hz
  have w839725 : g ≤ G g := (Nat.le_succ g).trans (w424165 hG g)
  have w018247 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have w336326 : κ ≠ 0 := w049252 hU hκ.1
  obtain ⟨w332812, -, -, w613610⟩ := v422543 hG hS 𝒜.independent w931373 hκ.2 w336326
  obtain ⟨-, w256617, w813769, w103759⟩ := v422543 hG hS 𝒜.independent w931373 hφ w018247
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := w528673 k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ w107538 K φ κ Y W c h j hU
    (𝒜.w817967 i) w197245 hK hκ.1 hYW hY hW
  have : Nonempty (Fin g) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have w035802 : 0 < w.norm (z.val (j l₀)) :=
    hpos _ (v422543 hG hS 𝒜.independent w931373 (w190862 l₀).2 hl₀).2.2.2
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, w390056, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  obtain ⟨-, w139142, w958560, w173450⟩ := v422543 hG hS 𝒜.independent w931373 (w190862 l).2 hjl
  have w390733 : (⨆ l', w.norm (z.val (j l'))) = w.norm (z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (z.val (j l'))) (Set.finite_range _).bddAbove l)
  set b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num with w860044
  have hbs : ∀ i', w854558 (w983284 G g) 𝒜.τ (b i') := fun i' =>
    w968506 h2g (w942416 hS 𝒜.independent (by omega) hκ.2 hφ (w190862 i').1 (w190862 l).2 w018247 hjl)
  have w055743 : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero w336326 (mul_ne_zero w018247 hjl))) (pow_ne_zero _ hi₀)
  obtain ⟨u, i', hu, w513829, hle⟩ := w239323 (w983284 G g) (w300384 𝒜 w107538) (w247776 𝒜) s g c.den (𝒜.t i) b
    (w413701 h𝒜 (w169921 hG (fun _ _ => 0) g 0).1 w107538) (w401419 𝒜 w107538 w197245)
    (by have := h𝒜.1; omega) hg1 (by omega) (fun l' => w968506 hg1 (h𝒜.2 i l')) hbs ⟨i₀, w055743⟩
    (fun O w494166 w791811 => hO l hjl O w494166 w791811) F z w hz hb
  refine ⟨u, hu, w513829, ?_⟩
  have w147219 : h i' ∈ z.A := w931373 _ (w968506 w839725 (w190862 i').1)
  have w155652 : b i' = (κ * φ⁻¹ * (j l)⁻¹) ^ c.den * h i' ^ c.num := by
    rw [w860044, div_eq_mul_inv, mul_inv, ← mul_assoc]
  have w004919 : κ * φ⁻¹ * (j l)⁻¹ ∈ z.A := mul_mem (mul_mem w332812 w256617) w139142
  have hbv : z.val (b i') = (z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den * z.val (h i') ^ c.num := by
    rw [w155652, v939105 z (pow_mem w004919 _) (pow_mem w147219 _), w300251 z w004919, w300251 z w147219,
      v939105 z (mul_mem w332812 w256617) w139142, v939105 z w332812 w256617, w813769, w958560, div_eq_mul_inv]
  have w872332 : w.norm (z.val (b i')) =
      (w.norm (z.val κ / z.val φ) * (w.norm (z.val (j l)))⁻¹) ^ c.den * w.norm (z.val (h i')) ^ c.num := by
    rw [hbv, (hm w ((z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den) (z.val (h i') ^ c.num)).1,
      w667597 hPL, w667597 hPL, (hm w (z.val κ / z.val φ) (z.val (j l))⁻¹).1,
      (hm w (z.val (j l)) (z.val (j l))).2.1]
  have hle' : 1 ≤ w.bound (v038148 (G (w983284 G g))) *
      (w.norm (z.val (b i')) * w.norm (z.val ((w300384 𝒜 w107538).w965591 u)) ^ c.den) := hle
  rw [w872332] at hle'
  have hH : w.norm (z.val (h i')) ≤ ⨆ l', w.norm (z.val (h l')) :=
    le_ciSup (f := fun l' => w.norm (z.val (h l'))) (Set.finite_range _).bddAbove i'
  have key := w499352 (hpos _ (div_ne_zero w613610 w103759)) (hpos _ w173450) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (w700477 w _ 1).1 c.den_pos hle'
  rw [w390733, NNRat.cast_def]
  exact key

end w439130.v875870.w604267.w753611
