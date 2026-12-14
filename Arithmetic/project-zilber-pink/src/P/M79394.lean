module

public import P.M07581
public import P.M61727

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w262676
open w913560 w678855

variable {R : w913560} (W : w678855 R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then top n t p.2 else 0

theorem w819993 [DecidableEq σ] {Z : σ → w453644} (h : w889322 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) :=
  W.w028864 h α (top R.n t)

theorem w274755 {Z : σ → w453644} (h : w889322 R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, w819993 W h t α⟩

theorem w271929 {Z : σ → w453644} (h : w889322 R Z) {α γ : σ} (w713276 : α ≠ γ) (s t : ℝ≥0) :
    w530770 (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← w819993 W h s α, ← w819993 W h t γ, W.w152492 h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α <;> simp_all [only]

theorem w402547 {X Y : w453644} (h : w889322 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y :=
  W.w500686 h _

theorem w575233 (X V : w453644) (β : v998482) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : v998482) • ![X, V] 1) = ![V + β • X, V] := by
  funext j
  fin_cases j <;> simp [add_comm]

private theorem w208837 : R.v860484 1 := ⟨0, Eventually.of_forall fun i => by simp⟩

theorem w668151 {X V : w453644} (h : w889322 R ![X, V]) {β : v998482} (hβ : R.v860484 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.v322820 (V + β • X) z) :
    w889322 R ![V + β • X, V] := by
  have := h.w381272 (α := 0) (γ := 1) (by decide) (χ := 1) hβ h0 ⟨z, by simpa [add_comm] using hs⟩
  rwa [w575233] at this

theorem w809404 {X V : w453644} (h : w889322 R ![X, V]) {β : v998482} (hβ : R.v860484 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.v322820 (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← w402547 W (w668151 h hβ h0 hs) t, ← w402547 W h t, ← w575233 X V β]
  exact W.w941383 _ 0 1 β 1 _ (by decide) h.1 h.2 hβ w208837 h0
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem w975524 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (t : ℝ≥0) (z x : W.X) :
    W.v811181 𝔭 (t • z) x = t * W.v811181 𝔭 z x := by
  simp only [v811181, W.w110835 𝔭 t z _ w233979, w593988.w760490]
  ring

theorem w454745 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {x' x'' ω : W.X} (h : w530770 x' ω ≤ w530770 x'' ω)
    {δ : ℝ} (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * w225675 ω + 4 * δ ^ 2 + 8 * W.v811181 𝔭 ω x' := by
  nlinarith [W.w171854 w233979 x' x'' ω h,
    mul_le_mul_of_nonneg_right hδ (dist_nonneg : 0 ≤ w225675 ω),
    pow_le_pow_left₀ dist_nonneg hδ 2]

structure w672538 (R : w913560) (𝔭 : v921748) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : w453644) (w922789 w982633 : ℕ → ℝ)
    (β : v998482) : Prop where
  w544112 : R.v322820 X w922789
  w830289 : R.v322820 L w982633
  w442218 : ∀ i, Loc (Y i)
  exp : R.v860484 β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.w327375 L (β • X + (𝔭.v490912 ^ r) • Y)
  below : R.w098372 Y fun i => Real.exp (z r i) / R.J i
  w641148 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (w922789 i) ≤ Real.exp (z 0 i)

variable {𝔭 : v921748} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : w453644} {w922789 w982633 : ℕ → ℝ}
  {β : v998482}

theorem w672538.v807956 (d : w672538 R 𝔭 r z X L Y w922789 w982633 β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.w544112.1 () i, d.w830289.1 () i, d.w442218 i]

theorem w672538.w109183 (d : w672538 R 𝔭 r z X L Y w922789 w982633 β) (hV : R.v322820 V (z 0))
    (hi : R.w172008 V ![X, L, Y]) : R.v322820 (V + β • X) (z 0) ∧ R.w172008 (V + β • X) ![X, L, Y] := by
  refine w599847 hV d.v807956 hi β 0 (w937337 d.w544112.v746011 ?_)
  filter_upwards [d.w641148, w508728.eventually_gt_atTop 0] with i hi w513829
  rw [le_div_iff₀ w513829]
  push_cast at hi ⊢
  linarith

theorem w672538.w296123 (d : w672538 R 𝔭 r z X L Y w922789 w982633 β) (V : w453644) :
    R.w327375 (V + L) (V + β • X + (𝔭.v490912 ^ r) • Y) := by
  rw [add_assoc]
  exact w527621 V d.form

theorem w672538.w526591 (d : w672538 R 𝔭 r z X L Y w922789 w982633 β) (hl : W.w348885 𝔭 𝔖 r z)
    (hV : R.v322820 V (z 0)) (hi : R.w172008 V ![X, L, Y]) :
    R.v322820 (V + β • X + (𝔭.v490912 ^ r) • Y) (z 0) := by
  obtain ⟨hs, hn⟩ := d.w109183 hV hi
  refine (w599847 hs d.v807956 hn (𝔭.v490912 ^ r) 2 (w937337 d.below ?_)).1
  filter_upwards [w174995 (w688543 𝔭) fun α hα => (hl.2 α hα).2,
    w508728.eventually_gt_atTop 0] with i hi w513829
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi w513829.le

private theorem w735781 {A B : w453644} (hA : ∀ i, Loc (A i)) (hB : ∀ i, Loc (B i)) (i : ℕ) :
    Loc ((A + B) i) :=
  ((hA i).v908891 (hB i)).comp fun p : ℤ × ℤ => p.1 + p.2

theorem w672538.v791119 (d : w672538 R 𝔭 r z X L Y w922789 w982633 β) (w233979 : 𝔭.v364617 R) (hc : W.w451201 𝔭 𝔖)
    (hl : W.w348885 𝔭 𝔖 r z) (hV : R.v322820 V (z 0)) (hi : R.w172008 V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.w020316 + 8 * r * W.v811181 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hs, hn⟩ := d.w109183 hV hi
  have hS := d.w526591 W hl hV hi
  have w403742 : R.v322820 (V + (1 : v998482) • L) (z 0) := by
    rw [one_smul]
    exact w481502 hS (w735781 (fun i => hV.1 () i) fun i => d.w830289.1 () i)
      (d.w296123 V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : v998482) i ≠ 0 := .of_forall fun _ => one_ne_zero
  have hX : w889322 R ![X, V] := w889322.w845256 (w595833 (w286778 hV d.v807956 hi 0 d.w544112))
  have hL : w889322 R ![L, V] := w889322.w845256 (w595833 (w286778 hV d.v807956 hi 1 d.w830289))
  have eA : W.ζ r (V + (1 : v998482) • L) = W.ζ r (V + β • X + (𝔭.v490912 ^ r) • Y) :=
    W.w098475 _ _ _ (fun _ => ⟨_, w403742⟩) (fun _ i => hS.1 () i) fun _ => by
      rw [one_smul]
      exact d.w296123 V
  have w802905 := w271929 W (w668151 hX d.exp d.ne hs) (α := 0) (γ := 1) (by decide) r r
  have w538570 := w271929 W (w668151 hL w208837 h1 w403742) (α := 0) (γ := 1) (by decide) r r
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eA] at w802905 w538570
  have key := w454745 W w233979 (w802905.trans w538570.symm).le
    (W.v695098 w233979 hc hl hs d.w442218 (w291607 (fun i => hs.1 () i) d.v807956 hn 2) d.below)
  rw [w809404 W hX d.exp d.ne hs, ← eA, w809404 W hL w208837 h1 w403742, W.w818913 hV, W.w177956 hV r,
    w975524 W w233979, NNReal.coe_natCast] at key
  rw [W.w177956 hV r]
  have hz := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg R.n) W.w664480.le)
  exact key.trans_eq (by unfold w020316; linear_combination (32 * R.n * r + 64 * R.n ^ 2 : ℝ) * hz)

theorem w380379 (w233979 : 𝔭.v364617 R) {V' : w453644} {v} (h : R.v490046 ![V, X] ![v, w922789])
    (h' : R.v490046 ![V', X] ![v, w922789]) (hs : R.v322820 (V + β • X) v) (t : ℝ≥0) :
    W.v811181 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.v811181 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.v308409 h.1 h'.1 (h.w456177 h')
  have e1 := hg (ρ := Unit) (fun _ _ y => y 0) (fun _ => ⟨v, h.w905906 0⟩) fun p => top R.n 1 p.2
  have e2 := hg (ρ := Unit) (fun _ i y => y 0 + β i * y 1) (fun _ => ⟨v, hs⟩) fun p => top R.n t p.2
  calc W.v811181 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.v811181 𝔭 (g • W.ζ 1 V) (g • W.ζ t (V + β • X)) :=
        (congrArg₂ (W.v811181 𝔭) e1 e2).symm
    _ = _ := W.w254240 w233979 g _ _

theorem w565708 (w233979 : 𝔭.v364617 R) (hc : W.w451201 𝔭 𝔖) (hX : R.v322820 X w922789) (hL : R.v322820 L w982633)
    (hX' : w922789 ∈ 𝔖) (hL' : w982633 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (w573381 : R.w300071 v) (hv' : v ∈ 𝔖)
    (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.v322820 V v → R.w172008 V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := by
    intro α i
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.w220357 w233979 _ _ e (t * √W.w020316) fun m => ?_
  obtain ⟨C, hC, hind, w855606⟩ := w069119 l (τ := Fin m) (w := fun _ => v) fun _ => w573381
  have w766565 := w855606 (ρ := Unit) (fun _ _ y => y 0) (fun _ => w922789) hX
  have w809109 := w855606 (ρ := Unit) (fun _ _ y => y 1) (fun _ => w982633) hL
  have w539497 := w889322.w845256 w766565
  have fL := w889322.w845256 w809109
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun k => only R.n t (.inr k), fun k => only R.n t (.inr k), w539497, fL,
    hc _ _ w766565 (Sum.forall.2 ⟨fun _ => hX', fun _ => hv'⟩),
    hc _ _ w809109 (Sum.forall.2 ⟨fun _ => hL', fun _ => hv'⟩),
    w819993 W w539497 t _, w819993 W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [w819993 W w539497, w819993 W fL]
    rfl
  · rw [w819993 W w539497]
    exact (W.w818913 (hC.w905906 k) t).le
  · dsimp only
    rw [w819993 W w539497, w819993 W w539497]
    exact w271929 W w539497 (by simpa using hk) t t
  · dsimp only
    rw [W.w648077 w539497, W.w648077 fL, w819993 W w539497, w819993 W w539497, w819993 W fL, w819993 W fL]
    exact h (C k) (hC.w905906 k) (w413729 (fun i => hC.1 k i) l fun i =>
      (hind i).comp (measurable_pi_apply k) measurable_id)

end w357961.w075803.w262676
