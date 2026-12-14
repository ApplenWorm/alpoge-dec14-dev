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

theorem w864363 {n : ℕ} (o : Fin n) (i : ℕ) : w004246 (w152791 o (i + 1)) (w152791 o i) :=
    fun l => by
  rw [w452577, w246466, w246466, w892326, w892326]
  refine ⟨le_self_add, add_le_add le_rfl ?_, ?_⟩
  · split_ifs <;> simp
  split_ifs with h
  · have hn : l < n := by omega
    have hw : w152791 o i ⟨l, hn⟩ = 1 := by
      simp [w152791, Fin.ext_iff, Fin.lt_def, show l ≠ (o : ℕ) by omega, show l < (o : ℕ) by omega]
    have := w865163 (w152791 o i) ⟨l, hn⟩
    rw [Fin.val_mk, hw] at this
    rw [this, add_comm]
  · rw [w159583 o i (by omega)]
    simp

theorem w827861 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) :
    w499190 (w939442 o t) l ≤ w499190 (w939442 o t') l := by
  rw [w892326, w892326]
  split_ifs
  exacts [h, le_rfl]

namespace w678855
open w913560
variable {R : w913560} (W : w678855 R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem w707442 {X z} (h : R.v322820 X z) (s t : ℝ≥0) : W.w907214 o (s * t) X = s • W.w907214 o t X := by
  rw [w907214, w907214, ← W.w340089 (w889322.w845256 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp only [w939442, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w230254 {X z} (h : R.v322820 X z) (t : ℝ≥0) :
    w225675 (W.w907214 o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [w593988.w803044, w907214, W.w152492 (w889322.w845256 h), Fintype.sum_unique,
    Finset.sum_eq_single o (fun j _ hj => by simp [w939442, hj]) (by simp),
    Finset.sum_eq_single o (fun j _ hj => by simp [w939442, hj]) (by simp)]
  simp only [w939442, ite_true, min_self]
  ring

theorem w655186 {X z} (h : R.v322820 X z) (t : ℝ≥0) : w225675 (W.w907214 o t X) ≤ t * √W.w020316 := by
  have hz : 0 ≤ W.w020316 := mul_nonneg (Nat.cast_nonneg _) W.w664480.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [W.w230254 h, mul_pow, Real.sq_sqrt hz, w020316]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho W.w664480.le) (sq_nonneg _)

theorem w107552 {Z : σ → w453644} (h : w889322 R Z) (t : ℝ≥0) (α : σ) :
    W.w907214 o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.w028864 h α (w939442 o t)⟩

theorem w829382 [DecidableEq σ] {Z : σ → w453644} (h : w889322 R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ)
    {t : ℝ≥0} (ha : ∀ j, a (α, j) = w939442 o t j) :
    W.K Z a = W.w907214 o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      w530770 (W.w907214 o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have hs : W.w907214 o t (Z α) = W.K Z fun p => if p.1 = α then w939442 o t p.2 else 0 :=
    (W.w028864 h α _).symm
  have hsum : a = (fun p => if p.1 = α then w939442 o t p.2 else 0) +
      fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α
    · subst hβ
      simp [ha]
    · simp [hβ]
  refine ⟨by rw [hs, ← W.w648077 h, ← hsum], ?_⟩
  rw [hs, W.w152492 h]
  refine Finset.sum_eq_zero fun β _ => ?_
  by_cases hβ : β = α <;> simp [hβ]

private theorem w361971 {X Y : w453644} {x y} (h : R.v490046 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (w667174 (w152791 o) r)) (W.w907214 o r X) ≤ (o : ℕ) * √W.w020316 := by
  have hF := w889322.w845256 h
  have hs : W.w907214 o r X = W.K ![X, Y] fun p => if p.1 = 0 then w939442 o r p.2 else 0 :=
    (W.w028864 hF 0 _).symm
  have hz : 0 ≤ W.w020316 := mul_nonneg (Nat.cast_nonneg _) W.w664480.le
  have s0 : ∀ j, w939442 o ((0 : ℕ) : ℝ≥0) j = 0 := fun j => by simp [w939442]
  have e0 := mul_le_mul_of_nonneg_right (w788822 o r) W.w664480.le
  have e1 := mul_le_mul_of_nonneg_right (w788822 o 0) W.w664480.le
  simp only [Finset.sum_mul, mul_assoc, s0, NNReal.coe_zero, sub_zero] at e0 e1
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [hs, W.w526279 hF, Fin.sum_univ_two, mul_pow, Real.sq_sqrt hz, w020316]
  simp only [w667174, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, NNReal.coe_zero, sub_zero, Fin.isValue,
    mul_assoc]
  linarith

theorem w504391 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.w348885 𝔭 𝔖 r z) {Z Y : w453644} (h : R.v490046 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.w907214 o r Z)) (W.ν 𝔭 (W.w907214 o r (Z + (𝔭.v490912 ^ r) • Y))) ≤
      2 * (o : ℕ) * √W.w020316 := by
  obtain ⟨h', w118672⟩ := w902094 (W := W) (w864363 o) w233979 hc hr hl h
  have d := (W.w623901 𝔭 _ _ w233979).trans (W.w361971 (o := o) h r)
  have d' := (W.w623901 𝔭 _ _ w233979).trans (W.w361971 (o := o) h' r)
  rw [← w118672] at d'
  exact (dist_triangle_left _ _ _).trans ((add_le_add d d').trans_eq (by ring))

theorem w680698 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z}
    (hl : W.w348885 𝔭 𝔖 r z) {Z Y : w453644} (w512847 : R.v322820 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.w098372 Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.w907214 o r Z)) (W.ν 𝔭 (W.w907214 o r (Z + (𝔭.v490912 ^ r) • Y))) ≤
      4 * (o : ℕ) * √W.w020316 := by
  have small : R.w098372 ((𝔭.v490912 ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine w707443.w937337 hb _ ?_
    filter_upwards [w707443.w174995 hl r le_rfl, w016296.w171240]
      with i hi w513829
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (w707443.w688543 𝔭 i) r),
      one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) w513829.le
  have hZ' : R.v322820 (Z + (𝔭.v490912 ^ r) • Y) (z 0) :=
    (w460051 w512847 (fun _ => hY) (w721423 (w512847.1 ()) hY hi)
      (fun i y => (𝔭.v490912 ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul (1 : ℝ≥0), W.w707442 w512847, W.w707442 hZ', w593988.zero_smul',
      w593988.zero_smul', dist_self]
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
  have d₁ := W.w504391 w233979 hc hr hl c₁ (o := o)
  have d₂ := W.w504391 w233979 hc hr hl c₂ (o := o)
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  exact (dist_triangle_right _ _ _).trans ((add_le_add d₁ d₂).trans_eq (by ring))

theorem w992132 [DecidableEq σ] {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖)
    {Z : σ → w453644} {z} (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : w453644} (h : R.v490046 Z z)
    (h' : R.v490046 (Function.update Z α Z') z) (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = w939442 o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.w907214 o t (Z α))) (W.ν 𝔭 (W.w907214 o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤
      8 * δ * w225675 (W.K Z a) + 4 * δ ^ 2 := by
  have hF := w889322.w845256 h
  have hF' := w889322.w845256 h'
  obtain ⟨e, o₁⟩ := W.w829382 hF a α ha
  obtain ⟨e', o₂⟩ := W.w829382 hF' a α ha
  rw [Function.update_self] at e' o₂
  have w433116 : W.K (Function.update Z α Z') (fun p => if p.1 = α then 0 else a p) =
      W.K Z fun p => if p.1 = α then 0 else a p := by
    refine (W.w800217 hF hF' _ fun β ⟨j, hj⟩ => ?_).symm
    have hβ : β ≠ α := fun hβ => hj (by simp [hβ])
    rw [Function.update_of_ne hβ]
  rw [w433116] at e' o₂
  have clean : W.v811181 𝔭 (W.K Z fun p => if p.1 = α then 0 else a p) (W.w907214 o t (Z α)) = 0 :=
    hc Z z h hz _ (W.w107552 hF t α) _ ⟨_, rfl⟩
  have key := w262676.w454745 W w233979 (by rw [o₁, o₂]) hδ
  rw [clean, mul_zero, add_zero, ← e, ← e'] at key
  have w522544 : 0 ≤ δ := dist_nonneg.trans hδ
  have hn : w225675 (W.K Z fun p => if p.1 = α then 0 else a p) ≤ w225675 (W.K Z a) := by
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [e, w593988.w803044, w593988.w803044, w593988.w666272, o₁]
    nlinarith [w593988.w803044 (W.w907214 o t (Z α)), sq_nonneg (w225675 (W.w907214 o t (Z α)))]
  nlinarith [mul_le_mul_of_nonneg_left hn w522544]

end w678855
end w357961.w075803
