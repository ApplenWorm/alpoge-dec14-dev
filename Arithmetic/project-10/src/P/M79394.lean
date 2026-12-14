module

public import P.M07581
public import P.M61727

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w262676
open w913560 w678855

variable {R : w913560} (W : w678855 R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0

theorem w819993 [DecidableEq σ] {Z : σ → w453644} (h : w889322 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.w028864 h α (top R.n t)

theorem w274755 {Z : σ → w453644} (h : w889322 R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, w819993 W h t α⟩

theorem w271929 {Z : σ → w453644} (h : w889322 R Z) {α γ : σ} (w713276 : α ≠ γ) (s t : ℝ≥0) :
    w530770 (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← w819993 W h, ← w819993 W h, W.w152492 h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, w713276]
  · simp [only, hδ]

theorem w402547 {X Y : w453644} (h : w889322 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y := W.w500686 h _

theorem w575233 (X V : w453644) (β : v998482) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : v998482) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp

theorem w668151 {X V : w453644} (h : w889322 R ![X, V]) {β : v998482} (hβ : R.v860484 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.v322820 (V + β • X) z) : w889322 R ![V + β • X, V] := by
  rw [← w575233]
  exact h.w381272 zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩

theorem w809404 {X V : w453644} (h : w889322 R ![X, V]) {β : v998482} (hβ : R.v860484 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.v322820 (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← w402547 W h, ← w402547 W (w668151 h hβ h0 hs), ← w575233]
  exact W.w941383 _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (w058786 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl

theorem w975524 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (t : ℝ≥0) (z x : W.X) : W.v811181 𝔭 (t • z) x = t * W.v811181 𝔭 z x := by
  rw [v811181, v811181, W.w110835 _ _ _ _ w233979, w593988.w760490, mul_sub]

theorem w454745 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {x' x'' ω : W.X} (h : w530770 x' ω ≤ w530770 x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * w225675 ω + 4 * δ ^ 2 + 8 * W.v811181 𝔭 ω x' := by
  refine (W.w171854 w233979 x' x'' ω h).trans ?_
  gcongr

structure w672538 (R : w913560) (𝔭 : v921748) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : w453644) (w922789 w982633 : ℕ → ℝ) (β : v998482) : Prop where
  w544112 : R.v322820 X w922789
  w830289 : R.v322820 L w982633
  w442218 : ∀ i, Loc (Y i)
  exp : R.v860484 β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.w327375 L (β • X + (𝔭.v490912 ^ r) • Y)
  below : R.w098372 Y fun i => Real.exp (z r i) / R.J i
  w641148 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (w922789 i) ≤ Real.exp (z 0 i)

variable {𝔭 : v921748} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : w453644} {w922789 w982633 : ℕ → ℝ} {β : v998482}

theorem w672538.v807956 (d : w672538 R 𝔭 r z X L Y w922789 w982633 β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.w544112.1 () i, d.w830289.1 () i, d.w442218 i]

theorem w672538.w109183 (d : w672538 R 𝔭 r z X L Y w922789 w982633 β) (hV : R.v322820 V (z 0))
    (hi : R.w172008 V ![X, L, Y]) : R.v322820 (V + β • X) (z 0) ∧ R.w172008 (V + β • X) ![X, L, Y] := by
  refine w599847 hV d.v807956 hi β 0 (w937337 d.w544112.v746011 ?_)
  filter_upwards [d.w641148, w016296.w171240] with i hi w513829
  rw [le_div_iff₀ w513829]
  push_cast at hi
  linarith

theorem w672538.w296123 (d : w672538 R 𝔭 r z X L Y w922789 w982633 β) (V : w453644) :
    R.w327375 (V + L) (V + β • X + (𝔭.v490912 ^ r) • Y) := by
  rw [add_assoc]
  exact w527621 V d.form

theorem w672538.w526591 (d : w672538 R 𝔭 r z X L Y w922789 w982633 β) (hl : W.w348885 𝔭 𝔖 r z) (hV : R.v322820 V (z 0))
    (hi : R.w172008 V ![X, L, Y]) : R.v322820 (V + β • X + (𝔭.v490912 ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.w109183 hV hi
  refine (w599847 hW d.v807956 hi' _ 2 (w937337 d.below ?_)).1
  filter_upwards [w174995 (w688543 𝔭) fun α hα => (hl.2 α hα).2, w016296.w171240] with i hi w513829
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi w513829.le

theorem w672538.v791119 (d : w672538 R 𝔭 r z X L Y w922789 w982633 β) (w233979 : 𝔭.v364617 R) (hc : W.w451201 𝔭 𝔖)
    (hl : W.w348885 𝔭 𝔖 r z) (hV : R.v322820 V (z 0)) (hi : R.w172008 V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.w020316 + 8 * r * W.v811181 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.w109183 hV hi
  have hsum := d.w526591 W hl hV hi
  have w437451 : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).v908891 (d.w830289.1 () i)).comp fun c => c.1 + c.2
  have w403742 : R.v322820 (V + (1 : v998482) • L) (z 0) := by
    rw [one_smul]
    exact w481502 hsum w437451 (d.w296123 V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : v998482) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have w539497 : w889322 R ![X, V] := .w845256 (w595833 (w286778 hV d.v807956 hi 0 d.w544112))
  have fL : w889322 R ![L, V] := .w845256 (w595833 (w286778 hV d.v807956 hi 1 d.w830289))
  have h5 := W.v695098 w233979 hc hl hW d.w442218 (w291607 (hW.1 ()) d.v807956 hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.v490912 ^ r) • Y) = W.ζ r (V + (1 : v998482) • L) := by
    rw [one_smul]
    exact W.w098475 _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => w437451) fun _ => (d.w296123 V).symm
  rw [e] at h5
  have p₁ : w530770 (W.ζ r (V + β • X)) (W.ζ r V) = 0 := w271929 W (w668151 w539497 d.exp d.ne hW) zero_ne_one r r
  have p₂ : w530770 (W.ζ r (V + (1 : v998482) • L)) (W.ζ r V) = 0 :=
    w271929 W (w668151 fL (w058786 1) h1 w403742) zero_ne_one r r
  have h4 := w454745 W w233979 (p₁.trans p₂.symm).le h5
  rw [w809404 W w539497 d.exp d.ne hW, w809404 W fL (β := 1) (w058786 1) h1 w403742, W.w818913 hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.w020316 ^ 2 = W.w020316 := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.w664480.le)
  rw [W.w177956 hV r, w975524 W w233979, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem w380379 (w233979 : 𝔭.v364617 R) {V' : w453644} {v} (h : R.v490046 ![V, X] ![v, w922789]) (h' : R.v490046 ![V', X] ![v, w922789])
    (hs : R.v322820 (V + β • X) v) (t : ℝ≥0) :
    W.v811181 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.v811181 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.v308409 h.1 h'.1 (h.w456177 h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.w905906 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) :=
    hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.w254240 w233979]

theorem w565708 (w233979 : 𝔭.v364617 R) (hc : W.w451201 𝔭 𝔖) (hX : R.v322820 X w922789) (hL : R.v322820 L w982633)
    (hX' : w922789 ∈ 𝔖) (hL' : w982633 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (w573381 : R.w300071 v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.v322820 V v → R.w172008 V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.w220357 w233979 _ _ e (t * √W.w020316) fun m => ?_
  obtain ⟨V, hV, hi, w651147⟩ := w069119 l (w := fun _ : Fin m => v) fun _ => w573381
  have w766565 : R.v490046 (Sum.elim (fun _ : Unit => X) V) _ := w651147 (fun _ _ x => x 0) _ hX
  have w809109 : R.v490046 (Sum.elim (fun _ : Unit => L) V) _ := w651147 (fun _ _ x => x 1) _ hL
  have w539497 := w889322.w845256 w766565
  have fL := w889322.w845256 w809109
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun l => only R.n t (.inr l), fun l => only R.n t (.inr l), w539497, fL,
    hc _ _ w766565 (by rintro (_ | _) <;> assumption), hc _ _ w809109 (by rintro (_ | _) <;> assumption),
    w819993 W w539497 t _, w819993 W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [w819993 W w539497, w819993 W fL]
    rfl
  · rw [w819993 W w539497]
    exact (W.w818913 (hV.w905906 k) t).le
  · simp only [w819993 W w539497]
    exact w271929 W w539497 (Sum.inr_injective.ne hk) t t
  · rw [W.w648077 w539497, W.w648077 fL, w819993 W w539497, w819993 W w539497, w819993 W fL, w819993 W fL]
    exact h (V k) (hV.w905906 k) (w413729 (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

end w357961.w075803.w262676
