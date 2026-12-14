module

public import P.M01155
import P.M27372

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

namespace w678855
variable {R : w913560} (W : w678855 R) {σ : Type} [Fintype σ] {𝔭 : v921748}

theorem Top.v645221 {W : w678855 R} (w233979 : 𝔭.v364617 R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ w530770 w Θ) (x : W.X) : W.w427330 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + w530770 x Θ := by
  set p := W.ν 𝔭 (w ⊞ Θ)
  have hcol : ∀ y y', (W.w427330 𝔭 y p - W.D y) + (W.w427330 𝔭 y' p - W.D y') ≤
      W.w427330 𝔭 (y ⊞ y') p - W.D (y ⊞ y') := by
    intro y y'
    have := W.col (fun _ : Unit => 𝔭) (fun _ => p) y y' (fun _ => w233979)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    simp only [Finset.univ_unique, Finset.sum_singleton, hd, one_mul] at this
    linarith
  have w055743 : ∀ q, W.w427330 𝔭 0 q = 0 := fun q => by
    simpa [w593988.zero_smul'] using W.w110835 𝔭 0 x q w233979
  have w974735 : ∀ y, W.w427330 𝔭 y p - W.D y ≤ w225675 y * w225675 Θ := by
    intro y
    have hl := W.w200129 𝔭 y 0 p (W.ν 𝔭 w) w233979
    rw [w055743, w055743, sub_zero, sub_zero] at hl
    have w683248 : dist p (W.ν 𝔭 w) ≤ w225675 Θ :=
      (W.w623901 𝔭 _ _ w233979).trans (by rw [dist_comm]; exact w593988.w919409 w Θ)
    have := hw y
    nlinarith [mul_le_mul_of_nonneg_left w683248 (dist_nonneg : 0 ≤ dist y 0)]
  have hΘ : w225675 Θ ^ 2 ≤ W.w427330 𝔭 Θ p - W.D Θ := by
    rw [hD, sub_zero, w593988.w803044]
    refine le_trans ?_ (W.w908617 𝔭 Θ _ w233979)
    have := w593988.w445646 Θ w Θ
    rw [w593988.w044525 Θ w] at this
    linarith
  refine w255221.w392126 (w225675 x ^ 2 / 2) fun ς w772462 _ => ?_
  have h1 := hcol Θ (ς • x)
  simp only [W.w110835 𝔭 ς x p w233979, W.w179796] at h1
  have h2 := w974735 (Θ ⊞ ς • x)
  have hn2 : w225675 (Θ ⊞ ς • x) ^ 2 = w225675 Θ ^ 2 + ς ^ 2 * w225675 x ^ 2 + 2 * ς * w530770 x Θ := by
    simp only [w593988.w803044, w593988.w666272, w593988.w335579, w593988.w760490,
      w593988.w044525 Θ x]
    ring
  have w805662 : w225675 (Θ ⊞ ς • x) * w225675 Θ ≤ (w225675 (Θ ⊞ ς • x) ^ 2 + w225675 Θ ^ 2) / 2 := by
    nlinarith [sq_nonneg (w225675 (Θ ⊞ ς • x) - w225675 Θ)]
  have hm : (ς : ℝ) * (W.w427330 𝔭 x p - W.D x) ≤ ς * (w530770 x Θ + ς * (w225675 x ^ 2 / 2)) := by nlinarith
  have := le_of_mul_le_mul_left hm (NNReal.coe_pos.2 w772462)
  linarith

private theorem w180861 (w233979 : 𝔭.v364617 R) {Z : σ → w453644} (h : w889322 R Z)
    (hc : W.v599355 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * w225675 (W.K Z b) := by
  have ht : a + t • b = (a + s • b) + (t - s) • b := by
    rw [add_assoc, ← add_smul, add_tsub_cancel_of_le hst]
  have hx := W.w648077 h (a + s • b) ((t - s) • b)
  rw [W.w340089 h, ← ht] at hx
  have hm : ∀ c, W.K Z c ∈ Set.range (W.K Z) := fun c => ⟨c, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (W.w623901 𝔭 _ _ w233979).trans ?_
    rw [hx, ← NNReal.coe_sub hst, ← w593988.w889675]
    exact w593988.w919409 _ _
  ·
    have w055743 : ∀ p, W.w427330 𝔭 0 p = 0 := fun p => by
      simpa [w593988.zero_smul'] using W.w110835 𝔭 0 (W.K Z b) p w233979
    have hl := W.w200129 𝔭 (W.K Z b) 0 (W.ν 𝔭 (W.K Z (a + t • b))) (W.ν 𝔭 (W.K Z (a + s • b))) w233979
    have c1 := hc _ (hm (a + t • b)) _ (hm b)
    have c2 := hc _ (hm (a + s • b)) _ (hm b)
    simp only [w678855.v811181, sub_eq_zero] at c1 c2
    rw [w055743, w055743, c1, c2, sub_zero, sub_zero] at hl
    have hip : w530770 (W.K Z (a + t • b)) (W.K Z b) - w530770 (W.K Z (a + s • b)) (W.K Z b) =
        (t - s) * w225675 (W.K Z b) ^ 2 := by
      rw [w593988.w803044, ht]
      simp only [W.w152492 h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_sub hst, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ring
    have hd : dist (W.K Z b) 0 = w225675 (W.K Z b) := rfl
    rw [hip, hd, dist_comm (W.ν 𝔭 _)] at hl
    rcases (dist_nonneg : 0 ≤ dist (W.K Z b) 0).eq_or_lt with h0 | h0
    · rw [hd] at h0; rw [← h0, mul_zero]; exact dist_nonneg
    · rw [sq, ← mul_assoc] at hl
      exact le_of_mul_le_mul_right (by linarith) h0

theorem w270567 (w233979 : 𝔭.v364617 R) {Z : σ → w453644} (h : w889322 R Z)
    (hc : W.v599355 𝔭 (Set.range (W.K Z))) (a b) :
    W.v977017 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  let γ : ℝ≥0 → W.B 𝔭 := fun u => W.ν 𝔭 (W.K Z (a + u • b))
  have h0 : γ 0 = W.ν 𝔭 (W.K Z a) := by simp [γ]
  have h1 : γ 1 = W.ν 𝔭 (W.K Z a ⊞ W.K Z b) := by simp [γ, W.w648077 h]
  have w800715 : ∀ T : ℝ≥0, w530770 x (W.K Z a) + T * w530770 x (W.K Z b) ≤ W.w427330 𝔭 x (γ T) := fun T => by
    refine le_trans ?_ (W.w908617 𝔭 x _ w233979)
    rw [W.w648077 h, W.w340089 h, ← w593988.w760490]
    exact w593988.w445646 _ _ _
  have key : W.w427330 𝔭 x (γ 0) + w530770 x (W.K Z b) ≤ W.w427330 𝔭 x (γ 1) := by
    refine w255221.w392126 (W.w427330 𝔭 x (γ 0) - w530770 x (W.K Z a)) fun ε hε w316566 => ?_
    have he : (ε : ℝ) * ((ε⁻¹ : ℝ≥0) : ℝ) = 1 := by
      rw [NNReal.coe_inv]; exact mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hε.ne')
    have w857782 : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε).2 w316566
    have w360091 : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg _, by exact_mod_cast w316566⟩
    have hg : γ 1 = v767560.w281695 (γ 0) (γ ε⁻¹) ε := by
      refine v767560.w626702 w360091 ?_ ?_
      · show dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) ≤
          ε * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.w180861 w233979 h hc a b zero_le_one,
          W.w180861 w233979 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, one_mul]
        rw [← mul_assoc, he, one_mul]
      · show dist (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ≤
          (1 - ε) * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.w180861 w233979 h hc a b w857782, W.w180861 w233979 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero]
        exact le_of_eq (by linear_combination (w225675 (W.K Z b)) * he)
    have w144612 := W.w144505 𝔭 x w233979 (γ 0) (γ ε⁻¹) ε w360091
    rw [← hg] at w144612
    have hm := mul_le_mul_of_nonneg_left (w800715 ε⁻¹) (NNReal.coe_nonneg ε)
    rw [mul_add, ← mul_assoc, he, one_mul] at hm
    have ha := W.w908617 𝔭 x (W.K Z a) w233979
    linarith
  rwa [h0, h1] at key

end w678855

namespace w370565
variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c) {σ : Type} [Fintype σ] {𝔭 : v921748}

theorem w442600 (hn : 0 < R.n) {Z : σ → w453644} {z} (h : R.v490046 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.v115716 (z α)) {w : σ × Fin R.n → ℝ≥0}
    (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = w530770 (W.K Z w) (W.K Z (w308083 o t)) := by
  rw [W.w553336 hn h, W.tow678855.w152492 (w678855.w889322.w845256 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [v296260, w308083, w939442, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [hj']) (by simp), ← ht α]
  simp only [↓reduceIte]
  rcases le_or_gt (j : ℕ) (o α) with hj | hj
  · rw [min_eq_left hj]; ring
  · rcases hw α j (Fin.lt_def.2 hj) with h0 | h0 <;> simp [h0]

theorem w847965 (hn : 0 < R.n) (w233979 : 𝔭.v364617 R) (hd : 𝔭.depth R = 1) {Z : σ → w453644} {z}
    (h : R.v490046 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.v115716 (z α)) :
    W.tow678855.Top 𝔭 (W.K Z (w308083 o t)) := by
  intro x
  set w := W.K Z (w308083 o t)
  have w188873 : W.D w = w530770 w w := W.w442600 hn h o (fun α => (ht α).2) (w := w308083 o t)
    fun α j hj => Or.inl (by simp [w308083, w939442, ne_of_gt hj])
  have w799057 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - w530770 x w) := by
    intro ς
    have hl := W.w616899 h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have hb := w593988.w445646 w w (ς • x)
    rw [w593988.w760490, w593988.w044525 w x, w593988.w044525 w (w ⊞ ς • x)] at hb
    rw [W.w179796, w188873]
    linarith
  have hcd := W.tow678855.w299766 (fun _ : Unit => 𝔭) (fun _ => w233979)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) w x _ (Filter.Eventually.of_forall w799057)
    fun _ => 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, hd, one_mul, w678855.v811181] at hcd
  rw [w593988.w044525 w x] at hcd
  linarith

private theorem w869492 (hn : 0 < R.n) (w233979 : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) (o : Fin R.n)
    {Z Y : w453644} {z}
    (w512847 : R.v322820 Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.v115716 z) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.v721114 Y) :
    dist (W.ν 𝔭 (W.tow678855.w907214 o ρ Z)) (W.ν 𝔭 (W.tow678855.w907214 o ρ (Z + (𝔭.v490912 ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.tow678855.w020316 := by
  have hz : R.w300071 z := w512847.2.1 ()
  have hb' : R.w098372 Y fun i => Real.exp (w255221.w473205 R 𝔭 z ρ i) / R.J i :=
    w255221.w088464 hb (w255221.w174033 w233979 hz ρ) (by nlinarith)
  have hZ' : R.v322820 Z (w255221.w473205 R 𝔭 z 0) := by rwa [w255221.w961964]
  exact W.tow678855.w680698 (o := o) w233979 (W.w798046 hn w233979 hd)
    (w255221.w078492 W hn w233979 hd hz hρ) hZ' hY hi hb'

private theorem w382777 (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (v921748.inf u).v364617 R) {r : ℝ≥0}
    (hd : r * (v921748.inf u).depth R = 1) (o : Fin R.n) {Z Y : w453644} {z} (w512847 : R.v322820 Z z)
    (hZ' : R.v322820 (Z + Y) z) {t : ℝ≥0} (w285409 : t ≤ R.v115716 z) (w098450 : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.v721114 Y) :
    dist (W.ν (.inf u) (r • W.tow678855.w907214 o t (Z + Y))) (W.ν (.inf u) (r • W.tow678855.w907214 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.tow678855.w020316 := by
  have w579870 : 0 < (v921748.inf u).depth R := by
    by_contra hc
    nlinarith [NNReal.coe_nonneg r]
  have w304552 : 2 ≤ ⌊r * t⌋₊ := Nat.le_floor (by exact_mod_cast w098450)
  set ρ := ⌊r * t⌋₊ - 2 with hρ
  have w586188 : (ρ : ℝ) + 2 = ⌊r * t⌋₊ := by rw [hρ, Nat.cast_sub w304552]; push_cast; ring
  have hle : ((⌊r * t⌋₊ : ℝ≥0) : ℝ) ≤ r * t := by
    exact_mod_cast Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ r * t)
  have hlt : (r * t : ℝ) < ⌊r * t⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one (r * t)
  push_cast at hle
  have w910240 : ∀ X, R.v322820 X z → dist (W.ν (.inf u) (r • W.tow678855.w907214 o t X))
      (W.ν (.inf u) (W.tow678855.w907214 o ρ X)) ≤ 3 * √W.tow678855.w020316 := by
    intro X hX
    have e1 := W.tow678855.w707442 (o := o) hX (r * t) 1
    have e2 := W.tow678855.w707442 (o := o) hX ρ 1
    rw [mul_one] at e1 e2
    refine (W.w623901 _ _ _ hu).trans ?_
    rw [← W.tow678855.w707442 hX r t, e1, e2, w593988.w800711]
    have hn1 := W.tow678855.w655186 (o := o) hX 1
    rw [NNReal.coe_one, one_mul] at hn1
    have habs : |((r * t : ℝ≥0) : ℝ) - ((ρ : ℝ≥0) : ℝ)| ≤ 3 := by
      rw [abs_le]; push_cast; constructor <;> linarith
    exact mul_le_mul habs hn1 (dist_nonneg) (by norm_num)
  have hmid := W.w869492 hn hu w579870 o w512847 (ρ := ρ) ?_ hY hi hb
  · simp only [v921748.v490912, one_pow, one_smul] at hmid
    calc _ ≤ dist (W.ν (.inf u) (r • W.tow678855.w907214 o t (Z + Y)))
            (W.ν (.inf u) (W.tow678855.w907214 o ρ (Z + Y)))
          + dist (W.ν (.inf u) (W.tow678855.w907214 o ρ (Z + Y))) (W.ν (.inf u) (W.tow678855.w907214 o ρ Z))
          + dist (W.ν (.inf u) (W.tow678855.w907214 o ρ Z)) (W.ν (.inf u) (r • W.tow678855.w907214 o t Z)) :=
          dist_triangle4 _ _ _ _
      _ ≤ 3 * √W.tow678855.w020316 + 4 * (o : ℕ) * √W.tow678855.w020316 + 3 * √W.tow678855.w020316 := by
          refine add_le_add (add_le_add (w910240 _ hZ') ?_) ?_
          · rw [dist_comm]; exact hmid
          · rw [dist_comm]; exact w910240 _ w512847
      _ = _ := by ring
  · have e : (r : ℝ) * t * (v921748.inf u).depth R = t := by rw [mul_right_comm, hd, one_mul]
    have := mul_le_mul_of_nonneg_right (show (ρ : ℝ) + 1      ≤ r * t - 1 by linarith) w579870.le
    nlinarith

theorem w977634 (hn : 0 < R.n) (hs : W.tow678855.w816080) {u : ℕ → ℕ} (hu : (v921748.inf u).v364617 R)
    (hd : (v921748.inf u).depth R = 1) (o : Fin R.n) {Z Y : w453644} {z} (w512847 : R.v322820 Z z)
    {t : ℝ≥0} (ht : 0 < t)
    (w285409 : t ≤ R.v115716 z) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.v721114 Y) :
    W.ν (.inf u) (W.tow678855.w907214 o t (Z + Y)) = W.ν (.inf u) (W.tow678855.w907214 o t Z) := by
  have hZ' : R.v322820 (Z + Y) z :=
    w255221.w684383 w512847 (lt_of_lt_of_le (NNReal.coe_pos.2 ht) w285409) hY hi hb
  set A := W.tow678855.w907214 o t (Z + Y)
  set B := W.tow678855.w907214 o t Z
  have hAB : w225675 A ^ 2 = w225675 B ^ 2 := by
    rw [W.tow678855.w230254 hZ' t, W.tow678855.w230254 w512847 t]
  have w055743 : ∀ 𝔮 p, 𝔮.v364617 R → W.w427330 𝔮 0 p = 0 := fun 𝔮 p w857772 => by
    simpa [w593988.zero_smul'] using W.w110835 𝔮 0 B p w857772
  have key : dist (W.ν (.inf u) A) (W.ν (.inf u) B) ^ 2 ≤ 0 := by
    refine w255221.w392126 (w225675 B * ((4 * (o : ℕ) + 6) * √W.tow678855.w020316) * t)
      fun ε hε w316566 => ?_
    have w276637 : 0 < t * ε := mul_pos ht hε
    set r : ℝ≥0 := 2 / (t * ε) with hr
    have hr0 : 0 < r := div_pos two_pos w276637
    have w227885 : (r : ℝ) * (t * ε) = 2 := by
      rw [hr, NNReal.coe_div]; push_cast; field_simp
    obtain ⟨v, w573381, w624778⟩ := w255221.w078645 (R := R) (s := 1 / (r : ℝ)) (by positivity)
    have hrd : (r : ℝ) * (v921748.inf v).depth R = 1 := by rw [w624778]; field_simp
    have w098450 : 2 ≤ r * t := by
      have : (2 : ℝ) ≤ r * t := by nlinarith [NNReal.coe_nonneg t, NNReal.coe_nonneg ε]
      exact_mod_cast this
    have w890153 := W.w382777 hn w573381 hrd o w512847 hZ' w285409 w098450 hY hi hb
    have hS : ∀ x w, W.w427330 (.inf u) x (W.ν (.inf u) w) =
        (1 / (r : ℝ)) * W.w427330 (.inf v) x (W.ν (.inf v) (r • w)) := by
      intro x w
      have := hs u v 1 r x w hu w573381 (by rw [hd, w624778, NNReal.coe_one]; field_simp)
      rwa [hd, one_mul, one_smul, w624778] at this
    have hlip := W.w200129 (.inf v) B 0 (W.ν (.inf v) (r • B)) (W.ν (.inf v) (r • A)) w573381
    rw [w055743 _ _ w573381, w055743 _ _ w573381, sub_zero, sub_zero, dist_comm (W.ν _ (r • B))] at hlip
    have hq : (1 / (r : ℝ)) * (W.w427330 (.inf v) B (W.ν (.inf v) (r • B)) -
        W.w427330 (.inf v) B (W.ν (.inf v) (r • A))) ≤
        (1 / (r : ℝ)) * (w225675 B * ((4 * (o : ℕ) + 6) * √W.tow678855.w020316)) :=
      mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left w890153 dist_nonneg))
        (by positivity)
    have hsq := W.w534185 (.inf u) B (W.ν (.inf u) A) hu
    rw [W.w791263 _ _ hu, hS B A] at hsq
    have w808111 := W.w908617 (.inf u) B B hu
    rw [hS B B, ← w593988.w803044] at w808111
    have w291124 : 2 * (1 / (r : ℝ)) = t * ε := by
      field_simp; linarith [w227885]
    nlinarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := W.ν (.inf u) A) (y := W.ν (.inf u) B)])

theorem w060251 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R) {o : Fin R.n}
    (ho : (o : ℕ) = 0) {Z Y : w453644} {z} (w512847 : R.v322820 Z z) (hz : 2 * (v921748.fin u).depth R < R.v115716 z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.v721114 Y) :
    W.ν (.fin u) (W.tow678855.w907214 o 1 (Z + w220534 u • Y)) = W.ν (.fin u) (W.tow678855.w907214 o 1 Z) := by
  have hdist := W.w869492 (Fin.pos o) hu hd o w512847 (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, Nat.cast_zero, mul_zero, zero_mul] at hdist
  simp only [Nat.cast_one, pow_one, v921748.v490912] at hdist
  exact (dist_le_zero.1 hdist).symm

end w370565
end w357961.w075803
