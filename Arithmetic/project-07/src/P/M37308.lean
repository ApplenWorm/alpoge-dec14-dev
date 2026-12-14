module
public import P.M75256
import P.M80197

@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w560388.w558297
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n j j' : ℕ}

structure v039339 (D : v873289 W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, w583508 W j
  w868376 : 7 ≤ p
  w740982 : w485894 p γ
  w002935 : ∀ k, w889322 D (δ k) (X k)
  lim : Tendsto (fun k => w629832 p γ (δ k)) atTop (𝓝 0)

variable {D : v873289 W} {γ γ' : ℝ → ℝ≥0}

def v039339.Z (A : v039339 D γ) (j : ℕ) : w583508 W j := fun E => limUnder atTop fun k => A.X k j E

theorem w759002 {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ k, w623087 Ξ (x k) (y k)) : w623087 Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun k => dist a (x k) + dist b (y k)) ?_ fun k => ?_)
    (w794165 _ _ _)
  · simpa using ((tendsto_const_nhds (x := a)).dist hx).add ((tendsto_const_nhds (x := b)).dist hy)
  · have h₁ := w436754 Ξ a (x k) b
    rw [(h k).w271828] at h₁
    linarith [w710531 Ξ a (x k), w710531 Ξ (y k) b, dist_comm b (y k)]

section Cone
variable {Y : Type} [MetricSpace Y] [w903466 Y] [v767560 Y] {a b : Y} {x y : ℕ → Y}
omit [v767560 Y] in
theorem w826453 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => w530770 (x k) (y k)) atTop (𝓝 (w530770 a b)) := by
  have := ((w903466.w491093 (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
theorem w369078 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) := by
  have := ((w903466.w327532 (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
end Cone

variable [W.IsDense]
variable (D) in
theorem w996550 (hp : 7 ≤ p) (h : w727035 p γ) : Nonempty (v039339 D γ) := by
  choose δ X F lt using fun k : ℕ => w287428 D hp h (Nat.one_div_pos_of_nat (n := k))
  exact ⟨⟨δ, X, hp, h.1, F, squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

theorem w153796 (hp : 7 ≤ p) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (h : w485894 p γ) (h' : w485894 p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * w629832 p γ γ' := by
  rw [v758105, ← w206583, ← w206583, w335412 hp hE h h hj, w335412 hp hE h' h' hj, w335412 hp hE h h' hj,
    w978063 h h', min_self]
  ring

namespace v039339
variable (A : v039339 D γ) {E : w131897 → ZMod (p ^ n)}

theorem w662483 (hj : j ≤ n) (hE : w369767 E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have := (A.lim.const_mul (j : ℝ)).sqrt
  simp only [← w153796 (D := D) A.w868376 hE A.w740982 (A.w002935 _).w740982 hj, Real.sqrt_sq dist_nonneg] at this
  simpa only [dist_comm, mul_zero, Real.sqrt_zero] using this

theorem w839831 {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (A.w662483 (le_refl j) hE).cauchySeq ε hε
  refine ⟨N, fun a ha b hb => ?_⟩
  have := (A.w002935 a).v930172 A.w868376 (A.w002935 b) le_rfl hE
  rw [w916114, w916114] at this
  exact this.trans_lt (hN a ha b hb)
theorem w330664 (hj : j ≤ n) (hE : w369767 E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) := A.w839831 (w551233.w185481 hj hE)

theorem w611913 (hj : j ≤ n) (hE : w369767 E) : w623087 (w532075 W n E) ((A.Z j).up n E) (low D n γ j E) :=
  w759002 (A.w330664 hj hE) (A.w662483 hj hE) fun k => (A.w002935 k).w305471 A.w868376 hj hE
theorem w305471 {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : w623087 (w532075 W j E) (A.Z j E) (w901719 D j (fun _ => γ) E) := by
  have := A.w611913 le_rfl hE
  rwa [w916114, low, w695525.w057658 (γ' := fun _ => γ) fun i hi => by simp [w043184, hi]] at this

theorem v376252 (A' : v039339 D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : w369767 E) :
    w530770 ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * w025060 p γ γ' := by
  rw [← w335412 (D := D) A.w868376 hE A.w740982 A'.w740982 hj]
  refine tendsto_nhds_unique (w826453 (A.w330664 hj hE) (A'.w330664 hj' hE)) ?_
  simp only [fun k => (A.w002935 k).w360990 A.w868376 (A'.w002935 k) hj hj' hE]
  exact w826453 (A.w662483 hj hE) (A'.w662483 hj' hE)

theorem v296260 {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : w530770 (w851296 W E) (A.Z j E) = j * w254600 p γ := by
  rw [← w750204 (D := D) A.w868376 hE A.w740982 le_rfl, ← w916114 (A.Z j)]
  refine tendsto_nhds_unique (w826453 tendsto_const_nhds (A.w330664 le_rfl hE)) ?_
  simp only [fun k => (A.w002935 k).v296260 A.w868376 le_rfl hE]
  exact w826453 tendsto_const_nhds (A.w662483 le_rfl hE)

theorem v665726 {E : w131897 → ZMod (p ^ 0)} (hE : w369767 E) : A.Z 0 E = 0 := by
  have := A.v376252 A le_rfl le_rfl hE
  rw [w916114, w206583, min_self, Nat.cast_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem w228972 (j : ℕ) : w762319 (A.Z j) where
  eqv g E hE := by
    refine tendsto_nhds_unique ((A.w839831 hE).const_smul g) ?_
    simp only [fun k => (A.w002935 k).eqv j g E hE]
    exact A.w839831 (hE.w205776 g)
  w252960 E hE := w543053 A.w868376 hE (fun _ => A.w740982) (A.w305471 hE)

omit [W.IsDense] in
theorem v791575 (β : (ZMod (p ^ j))ˣ) {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : A.Z j (fun ω => β * E ω) = A.Z j E := by
  simp only [Z, fun k => (A.w002935 k).unit j β E hE]

theorem v156606 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    w695525.w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := w250976.1 hE
  refine tendsto_nhds_unique (w369078 (A.w330664 hj (w250976.1 (w695525.w089268 hE _)).1)
    (A.w330664 hj' h₂)) ?_
  simp only [fun k => (A.w002935 k).sh n j j' i hj hj' hi E E' hE]
  exact w369078 (A.w330664 hj h₁) (A.w330664 hj' h₂)

theorem w900137 {X : ∀ j, w583508 W j} (F : w889322 D γ X) {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : A.Z j E = X j E := by
  rw [← w916114 (A.Z j), ← w916114 (X j)]
  refine tendsto_nhds_unique (A.w330664 le_rfl hE) (tendsto_iff_dist_tendsto_zero.2 ?_)
  simp only [fun k => (A.w002935 k).v930172 A.w868376 F le_rfl hE]
  exact tendsto_iff_dist_tendsto_zero.1 (A.w662483 le_rfl hE)

end v039339

end w357961.w560388.w558297
