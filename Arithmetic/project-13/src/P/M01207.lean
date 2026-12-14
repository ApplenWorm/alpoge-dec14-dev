module

public import P.M69931
import P.M79394
import P.M04441
import P.M80738

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803
open w152555

theorem w864363 {n : ℕ} (o : Fin n) (i : ℕ) : w004246 (w152791 o (i + 1)) (w152791 o i) := by
  have up : ∀ l, w499190 (w152791 o (i + 1)) l ≤ w499190 (w152791 o i) l + 1 := fun l => by
    rw [w452577, w246466, w892326]
    split_ifs <;> simp
  refine fun l => ⟨?_, up l, ?_⟩
  · rw [w452577, w246466]
    exact le_self_add
  · rcases lt_or_ge l o with h | h
    · have := w865163 (w152791 o i) ⟨l, by omega⟩
      rw [w152791, ite_eq_right (Fin.ne_of_lt h), ite_eq_left (Fin.lt_def.2 h), add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [w159583 o _ (by omega)]
      exact zero_le

theorem w827861 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : w499190 (w939442 o t) l ≤ w499190 (w939442 o t') l := by
  rw [w892326, w892326]
  split_ifs
  exacts [h, le_rfl]

namespace w678855
open w913560
variable {R : w913560} (W : w678855 R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem w707442 {X z} (h : R.v322820 X z) (s t : ℝ≥0) : W.w907214 o (s * t) X = s • W.w907214 o t X := by
  rw [w907214, w907214, ← W.w340089 (w889322.w845256 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [w939442]

theorem w230254 {X z} (h : R.v322820 X z) (t : ℝ≥0) : w225675 (W.w907214 o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [w593988.w803044, w907214, W.w152492 (w889322.w845256 h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, w651089, min_self]
  ring

theorem w655186 {X z} (h : R.v322820 X z) (t : ℝ≥0) : w225675 (W.w907214 o t X) ≤ t * √W.w020316 := by
  have hκ := W.w664480.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.w230254 h, mul_pow, Real.sq_sqrt (by unfold w020316; positivity), w020316]
  gcongr

theorem w107552 {Z : σ → w453644} (h : w889322 R Z) (t : ℝ≥0) (α : σ) : W.w907214 o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.w028864 h α (w939442 o t)⟩

theorem w829382 [DecidableEq σ] {Z : σ → w453644} (h : w889322 R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = w939442 o t j) :
    W.K Z a = W.w907214 o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      w530770 (W.w907214 o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then w939442 o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [w907214, ← W.w028864 h α (w939442 o t), ← W.w648077 h, ← split, W.w152492 h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]

private theorem w361971 {X Y : w453644} {x y} (h : R.v490046 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (w667174 (w152791 o) r)) (W.w907214 o r X) ≤ (o : ℕ) * √W.w020316 := by
  have hF := w889322.w845256 h
  have hζ : W.w907214 o r X = W.K ![X, Y] fun p => w939442 o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.w028864 hF 0 (w939442 o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [w939442]
  have hκ := W.w664480.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.w526279 hF, mul_pow, Real.sq_sqrt (by unfold w020316; positivity)]
  simp only [w667174, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => w788822 o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, w020316]
  ring

theorem w504391 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.w348885 𝔭 𝔖 r z)
    {Z Y : w453644} (h : R.v490046 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.w907214 o r Z)) (W.ν 𝔭 (W.w907214 o r (Z + (𝔭.v490912 ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.w020316 := by
  obtain ⟨h', e⟩ := w902094 (w864363 o) w233979 hc hr hl h
  have d := (W.w623901 𝔭 _ _ w233979).trans (W.w361971 (o := o) h r)
  have d' := (W.w623901 𝔭 _ _ w233979).trans (W.w361971 (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.w907214 o r Z)) (W.ν 𝔭 (W.w907214 o r (Z + (𝔭.v490912 ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (w667174 (w152791 o) r)))]

theorem w680698 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hl : W.w348885 𝔭 𝔖 r z) {Z Y : w453644}
    (w512847 : R.v322820 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.w098372 Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.w907214 o r Z)) (W.ν 𝔭 (W.w907214 o r (Z + (𝔭.v490912 ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.w020316 := by
  have small : R.w098372 ((𝔭.v490912 ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine w707443.w937337 hb _ ?_
    filter_upwards [w707443.w174995 hl r le_rfl, w016296.w171240] with i h w513829
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (w707443.w688543 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) w513829.le
  have hZ' : R.v322820 (Z + (𝔭.v490912 ^ r) • Y) (z 0) :=
    (w460051 w512847 (fun _ => hY) (w721423 (w512847.1 ()) hY hi) (fun i y => (𝔭.v490912 ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.w707442 w512847, W.w707442 hZ', w593988.zero_smul', w593988.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [w512847.1 (), hY]
  obtain ⟨T, hT, hind⟩ := w215328 l (hl.1 r le_rfl).2
  have hTi := w413729 (R := R) (hT.1 ()) l hind
  obtain ⟨hT', w632190⟩ := w460051 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.v490046 ![Z, T + Y] ![z 0, z r] :=
    w112894 w512847 hT' (w632190.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.v490046 ![Z + (𝔭.v490912 ^ r) • Y, T] ![z 0, z r] :=
    w112894 hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.v490912 ^ r) i * x 1)
  have d₁ := W.w504391 (o := o) w233979 hc hr hl c₁
  have d₂ := W.w504391 (o := o) w233979 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.w907214 o r Z)) (W.ν 𝔭 (W.w907214 o r (Z + (𝔭.v490912 ^ r) • Y)))
    (W.ν 𝔭 (W.w907214 o r (Z + (𝔭.v490912 ^ r) • Y + (𝔭.v490912 ^ r) • T)))]

theorem w992132 [DecidableEq σ] {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {Z : σ → w453644} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : w453644} (h : R.v490046 Z z) (h' : R.v490046 (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = w939442 o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.w907214 o t (Z α))) (W.ν 𝔭 (W.w907214 o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * w225675 (W.K Z a) + 4 * δ ^ 2 := by
  have hF := w889322.w845256 h
  have hF' := w889322.w845256 h'
  set w433116 : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with w220781
  have w118672 : W.K (Function.update Z α Z') w433116 = W.K Z w433116 := W.w800217 hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.w829382 hF a α ha
  obtain ⟨e', p'⟩ := W.w829382 hF' a α ha
  rw [← w220781] at e p
  rw [← w220781, w118672, Function.update_self] at e' p'
  have hcd : W.v811181 𝔭 (W.K Z w433116) (W.w907214 o t (Z α)) = 0 := hc Z z h hz _ (W.w107552 hF t α) _ ⟨w433116, rfl⟩
  have h4 := w262676.w454745 W w233979 (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : w225675 (W.K Z w433116) ≤ w225675 (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [w593988.w803044 (W.K Z a), e, w593988.w666272, p, ← w593988.w803044, ← w593988.w803044]
    linarith [sq_nonneg (w225675 (W.w907214 o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr

end w678855
end w357961.w075803
