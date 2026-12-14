module
public import P.M18411
import P.M08120

namespace w357961.w534253
end w357961.w534253
open w357961.w534253
@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w560388.w558297
open _root_.w357961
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
theorem w759002 {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, w623087 Ξ (x k) (y k)) : w623087 Ξ a b := by
  have lim : Tendsto (fun k => dist a (x k) + dist (y k) b) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))
  simp only [w623087] at h ⊢
  refine le_antisymm (ge_of_tendsto' lim fun k => ?_) (w794165 _ _ _)
  linarith [h k, w436754 Ξ a (x k) b, w436754 Ξ (x k) (y k) b, w710531 Ξ a (x k),
    w710531 Ξ (y k) b]
section Cone
variable {Y : Type} [MetricSpace Y] [w903466 Y] [v767560 Y] {a b : Y} {x y : ℕ → Y}
omit [v767560 Y] in
theorem w826453 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => w530770 (x k) (y k)) atTop (𝓝 (w530770 a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
theorem w369078 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => w933315 _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy))
end Cone
variable [W.IsDense]
variable (D) in
theorem w996550 (hp : 7 ≤ p) (h : w727035 p γ) : Nonempty (v039339 D γ) := by
  choose δ X F lt using fun k : ℕ => w287428 D hp h (Nat.one_div_pos_of_nat (n := k))
  refine ⟨⟨δ, X, hp, h.1, F, ?_⟩⟩
  exact squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
theorem w153796 (hp : 7 ≤ p) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (h : w485894 p γ)
    (h' : w485894 p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * w629832 p γ γ' := by
  rw [v758105, ← w206583, ← w206583, w335412 hp hE h h hj, w335412 hp hE h' h' hj,
    w335412 hp hE h h' hj, w978063 h h', min_self]
  ring
namespace v039339
variable (A : v039339 D γ) {E : w131897 → ZMod (p ^ n)}
theorem w662483 (hj : j ≤ n) (hE : w369767 E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : ∀ k, dist (low D n (A.δ k) j E) (low D n γ j E) = Real.sqrt (j * w629832 p γ (A.δ k)) :=
    fun k => by
      rw [dist_comm, ← w153796 (D := D) A.w868376 hE A.w740982 (A.w002935 k).w740982 hj, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using (A.lim.const_mul (j : ℝ)).sqrt
theorem w839831 {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) :
    Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  have d : ∀ k k', dist (A.X k j E) (A.X k' j E) =
      dist (low D j (A.δ k) j E) (low D j (A.δ k') j E) := fun k k' => by
    have e := (A.w002935 k).v930172 A.w868376 (A.w002935 k') le_rfl hE
    rwa [w916114, w916114] at e
  have c := (A.w662483 le_rfl hE).cauchySeq
  rw [Metric.cauchySeq_iff] at c ⊢
  simpa only [d] using c
theorem w330664 (hj : j ≤ n) (hE : w369767 E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) :=
  A.w839831 (hE.comp (w884073 hj))
theorem w611913 (hj : j ≤ n) (hE : w369767 E) : w623087 (w532075 W n E) ((A.Z j).up n E) (low D n γ j E) :=
  w759002 (A.w330664 hj hE) (A.w662483 hj hE) fun k => (A.w002935 k).w305471 A.w868376 hj hE
theorem w305471 {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) :
    w623087 (w532075 W j E) (A.Z j E) (w901719 D j (fun _ => γ) E) := by
  have h := A.w611913 le_rfl hE
  rwa [w916114, low,
    w695525.w057658 (γ' := fun _ => γ) (fun i hi => by simp [w043184, hi]) E] at h
theorem v376252 (A' : v039339 D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : w369767 E) :
    w530770 ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * w025060 p γ γ' := by
  rw [← w335412 (D := D) A.w868376 hE A.w740982 A'.w740982 hj]
  exact tendsto_nhds_unique (w826453 (A.w330664 hj hE) (A'.w330664 hj' hE)) <|
    (w826453 (A.w662483 hj hE) (A'.w662483 hj' hE)).congr fun k =>
    ((A.w002935 k).w360990 A.w868376 (A'.w002935 k) hj hj' hE).symm
theorem v296260 {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) : w530770 (w851296 W E) (A.Z j E) = j * w254600 p γ := by
  rw [← w750204 (D := D) A.w868376 hE A.w740982 le_rfl]
  refine tendsto_nhds_unique (w826453 tendsto_const_nhds (A.w839831 hE)) ?_
  refine (w826453 tendsto_const_nhds (A.w662483 le_rfl hE)).congr fun k => ?_
  have e := (A.w002935 k).v296260 A.w868376 le_rfl hE
  rw [w916114] at e
  exact e.symm
theorem v665726 {E : w131897 → ZMod (p ^ 0)} (hE : w369767 E) : A.Z 0 E = 0 := by
  have h := A.v376252 A (j := 0) (j' := 0) le_rfl le_rfl hE
  rw [w916114, w206583] at h
  simpa [w225675] using h
theorem w228972 (j : ℕ) : w762319 (A.Z j) where
  eqv g E hE := tendsto_nhds_unique
    (((isometry_smul W.M.F g).continuous.tendsto _).comp (A.w839831 hE))
    ((A.w839831 (hE.w205776 g)).congr fun k => ((A.w002935 k).eqv j g E hE).symm)
  w252960 _ hE := w543053 A.w868376 hE (fun _ => A.w740982) (A.w305471 hE)
omit [W.IsDense] in
theorem v791575 (β : (ZMod (p ^ j))ˣ) {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) :
    A.Z j (fun ω => β * E ω) = A.Z j E :=
  congrArg (limUnder atTop) (funext fun k => (A.w002935 k).unit j β E hE)
theorem v156606 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    w695525.w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := w250976.1 hE
  have h₃ := (w250976.1 (w695525.w089268 hE ((p : ZMod (p ^ n)) ^ (i : ℕ)))).1
  exact tendsto_nhds_unique (w369078 (A.w330664 hj h₃) (A.w330664 hj' h₂))
    ((w369078 (A.w330664 hj h₁) (A.w330664 hj' h₂)).congr fun k =>
      ((A.w002935 k).sh n j j' i hj hj' hi E E' hE).symm)
theorem w900137 {X : ∀ j, w583508 W j} (F : w889322 D γ X) {E : w131897 → ZMod (p ^ j)} (hE : w369767 E) :
    A.Z j E = X j E := by
  refine tendsto_nhds_unique (A.w839831 hE) <| tendsto_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 (A.w662483 le_rfl hE)).congr fun k => ?_
  have e := (A.w002935 k).v930172 A.w868376 F le_rfl hE
  rw [w916114, w916114] at e
  exact e.symm
end v039339
end w357961.w534253.w357961.w560388.w558297
