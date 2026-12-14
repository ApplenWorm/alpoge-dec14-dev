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
  have upper : ∀ y, W.w427330 𝔭 y (W.ν 𝔭 (w ⊞ Θ)) - W.D y ≤ w225675 y * w225675 Θ := fun y => by
    have w305471 : dist (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w) ≤ w225675 Θ := by
      rw [dist_comm]
      exact (W.w623901 𝔭 _ _ w233979).trans (w593988.w919409 w Θ)
    linarith [W.w091637 w233979 y (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left w305471 (dist_nonneg : 0 ≤ w225675 y)]
  have lower : w225675 Θ ^ 2 ≤ W.w427330 𝔭 Θ (W.ν 𝔭 (w ⊞ Θ)) := by
    linarith [w593988.w803044 Θ, w593988.w445646 Θ w Θ, W.w908617 𝔭 Θ (w ⊞ Θ) w233979, w593988.w044525 w Θ]
  refine w255221.w392126 (w225675 x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 (w ⊞ Θ)) Θ (ς • x) (fun _ => w233979) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.w179796, W.w110835 𝔭 ς x _ w233979] at col
  have box : w225675 (Θ ⊞ ς • x) ^ 2 = w225675 Θ ^ 2 + ς ^ 2 * w225675 x ^ 2 + 2 * (ς * w530770 x Θ) := by
    rw [w593988.w803044, w593988.w666272, ← w593988.w803044, ← w593988.w803044, w593988.w889675, w593988.w760490,
      mul_pow, w593988.w044525]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper (Θ ⊞ ς • x), sq_nonneg (w225675 (Θ ⊞ ς • x) - w225675 Θ)]

private theorem w180861 (w233979 : 𝔭.v364617 R) {Z : σ → w453644} (h : w889322 R Z) (hc : W.v599355 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * w225675 (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * w225675 (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.w662604 w233979 hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, w593988.w803044, W.w526279 h, W.w152492 h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem w270567 (w233979 : 𝔭.v364617 R) {Z : σ → w453644} (h : w889322 R Z) (hc : W.v599355 𝔭 (Set.range (W.K Z))) (a b) :
    W.v977017 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine w255221.w392126 (W.w427330 𝔭 x (W.ν 𝔭 (W.K Z a)) - w530770 x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have w012600 := W.w180861 w233979 h hc a b (zero_le (a := ε⁻¹))
  have first := W.w180861 w233979 h hc a b zero_le_one
  have second := W.w180861 w233979 h hc a b ((one_le_inv₀ pos).2 le)
  have w281695 := v767560.w626702 mem (first.trans (by rw [w012600]; push_cast; field_simp; ring)).le
    (second.trans (by rw [w012600]; push_cast; field_simp; ring)).le
  have w034263 := W.w144505 𝔭 x w233979 (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← w281695, zero_smul, add_zero, one_smul, W.w648077 h a b] at w034263
  have w278090 : w530770 x (W.K Z a) + (ε : ℝ)⁻¹ * w530770 x (W.K Z b) ≤ W.w427330 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.w908617 𝔭 x _ w233979)
    rw [W.w648077 h, W.w340089 h, ← NNReal.coe_inv, ← w593988.w760490]
    exact w593988.w445646 _ _ _
  have w860195 := mul_le_mul_of_nonneg_left w278090 ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at w860195
  linarith

end w678855

namespace w370565
variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c) {σ : Type} [Fintype σ] {𝔭 : v921748}

theorem w442600 (hn : 0 < R.n) {Z : σ → w453644} {z} (h : R.v490046 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.v115716 (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = w530770 (W.K Z w) (W.K Z (w308083 o t)) := by
  rw [W.w553336 hn h, W.tow678855.w152492 (.w845256 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [v296260, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [w308083, w939442, hj']) (by simp)]
  simp only [w308083, w939442, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]

theorem w847965 (hn : 0 < R.n) (w233979 : 𝔭.v364617 R) (hd : 𝔭.depth R = 1) {Z : σ → w453644} {z} (h : R.v490046 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.v115716 (z α)) :
    W.tow678855.Top 𝔭 (W.K Z (w308083 o t)) := by
  intro x
  have height := W.w442600 hn h o (fun α => (ht α).2) (w := w308083 o t) fun α j hj => by simp [w308083, w939442, hj.ne']
  set w := W.K Z (w308083 o t) with hw
  have w316019 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - w530770 x w) := fun ς => by
    have low := W.w616899 h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have add := w593988.w445646 w w (ς • x)
    rw [w593988.w760490, w593988.w044525 w x, w593988.w044525 w (w ⊞ ς • x)] at add
    rw [W.w179796, height]
    linarith
  have bound := W.tow678855.w299766 (fun _ : Unit => 𝔭) (fun _ => w233979) Subsingleton.pairwise w x _
    (Eventually.of_forall w316019) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, w678855.v811181, w593988.w044525 w x] at bound
  linarith

private theorem w869492 (hn : 0 < R.n) (w233979 : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : w453644} {z}
    (w512847 : R.v322820 Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.v115716 z) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.v721114 Y) :
    dist (W.ν 𝔭 (W.tow678855.w907214 o ρ Z)) (W.ν 𝔭 (W.tow678855.w907214 o ρ (Z + (𝔭.v490912 ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.tow678855.w020316 :=
  W.tow678855.w680698 w233979 (W.w798046 hn w233979 hd) (w255221.w078492 W hn w233979 hd (w512847.2.1 ()) hρ) (w255221.w961964.symm ▸ w512847) hY hi
    (w255221.w088464 hb (w255221.w174033 w233979 (w512847.2.1 ()) ρ) (by linarith))

private theorem w382777 (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (v921748.inf u).v364617 R) {r : ℝ≥0}
    (hd : r * (v921748.inf u).depth R = 1) (o : Fin R.n) {Z Y : w453644} {z} (w512847 : R.v322820 Z z)
    (hZ' : R.v322820 (Z + Y) z) {t : ℝ≥0} (w285409 : t ≤ R.v115716 z) (w098450 : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.v721114 Y) :
    dist (W.ν (.inf u) (r • W.tow678855.w907214 o t (Z + Y))) (W.ν (.inf u) (r • W.tow678855.w907214 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.tow678855.w020316 := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast w098450))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (v921748.inf u).depth R < R.v115716 z := by
    calc (ρ + 1) * (v921748.inf u).depth R < r * t * (v921748.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.v115716 z := w285409
  have step := W.w869492 hn hu pos o w512847 depth hY hi hb
  rw [v921748.v490912, one_pow, one_smul] at step
  have w305471 : ∀ {X}, R.v322820 X z → dist (W.ν (.inf u) (r • W.tow678855.w907214 o t X))
      (W.ν (.inf u) (W.tow678855.w907214 o ρ X)) ≤ 3 * √W.tow678855.w020316 := fun {X} hX => by
    refine (W.w623901 _ _ _ hu).trans ?_
    rw [← W.tow678855.w707442 hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.tow678855.w707442 hX,
      W.tow678855.w707442 hX ρ, w593988.w800711]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.tow678855.w655186 hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.tow678855.w907214 o t (Z + Y)))
    (W.ν (.inf u) (r • W.tow678855.w907214 o t Z)) (W.ν (.inf u) (W.tow678855.w907214 o ρ (Z + Y)))
    (W.ν (.inf u) (W.tow678855.w907214 o ρ Z))
  rw [dist_comm] at step
  linarith [w305471 w512847, w305471 hZ']

theorem w977634 (hn : 0 < R.n) (hs : W.tow678855.w816080) {u : ℕ → ℕ} (hu : (v921748.inf u).v364617 R)
    (hd : (v921748.inf u).depth R = 1) (o : Fin R.n) {Z Y : w453644} {z} (w512847 : R.v322820 Z z) {t : ℝ≥0} (ht : 0 < t)
    (w285409 : t ≤ R.v115716 z) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.v721114 Y) :
    W.ν (.inf u) (W.tow678855.w907214 o t (Z + Y)) = W.ν (.inf u) (W.tow678855.w907214 o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := w255221.w684383 w512847 (ht'.trans_le w285409) hY hi hb
  have norm : w225675 (W.tow678855.w907214 o t (Z + Y)) = w225675 (W.tow678855.w907214 o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.tow678855.w230254 hZ', W.tow678855.w230254 w512847]
  refine W.tow678855.w221981 hu norm ?_
  rw [← norm]
  set x := W.tow678855.w907214 o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.tow678855.w020316 with hC
  refine w255221.w392126 (t / 2 * (w225675 x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, w573381, w269440⟩ := w255221.w078645 (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (v921748.inf v).depth R = 1 := by
    rw [w269440, hr]
    push_cast
    field_simp
  have w865349 : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have w305471 := W.w382777 hn w573381 inv o w512847 hZ' w285409 w865349 hY hi hb
  have w994276 := W.tow678855.w091637 w573381 x (W.ν _ (r • x)) (W.ν _ (r • W.tow678855.w907214 o t Z))
  rw [W.tow678855.w352727 w573381] at w994276
  have low : r * w225675 x ^ 2 - w225675 x * C ≤ W.w427330 _ x (W.ν (.inf v) (r • W.tow678855.w907214 o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left w305471 (dist_nonneg : 0 ≤ w225675 x)]
  have scale := hs v u r 1 x (W.tow678855.w907214 o t Z) w573381 hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have w926000 := mul_le_mul_of_nonneg_left low (w573381.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, w269440] at w926000
  linarith

theorem w060251 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : w453644} {z} (w512847 : R.v322820 Z z) (hz : 2 * (v921748.fin u).depth R < R.v115716 z) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.v721114 Y) :
    W.ν (.fin u) (W.tow678855.w907214 o 1 (Z + w220534 u • Y)) = W.ν (.fin u) (W.tow678855.w907214 o 1 Z) := by
  have step := W.w869492 o.pos hu hd o w512847 (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, v921748.v490912, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm

end w370565
end w357961.w075803
