module

public import P.M07581
import P.M79394

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

open w913560 w262676

private theorem w405455 (n r : ℕ) : 0 ≤ v874003 n r := Real.sqrt_nonneg _

private theorem w197759 (n : ℕ) {r : ℕ} (hr : 0 < r) : (v874003 n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, v874003, Real.sq_sqrt (by positivity)]
  field_simp

private theorem w052438 (n r : ℕ) : v874003 n r ≤ w507849 n r := by
  have h0 := w405455 n r
  have h : v874003 n r ≤ √(8 * v874003 n r + 4 * v874003 n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [w507849]
  linarith

namespace w678855
variable {R : w913560} (W : w678855 R)

private theorem w410449 : 0 ≤ W.w020316 := mul_nonneg R.n.cast_nonneg W.w664480.le

theorem w210681 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hl : W.w348885 𝔭 𝔖 r z) {X L Y V : w453644}
    {w922789 w982633} (hX : R.v322820 X w922789) (hL : R.v322820 L w982633) (hX' : w922789 ∈ 𝔖) (hL' : w982633 ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : v998482} (hβ : R.v860484 β) (w814361 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (w649543 : R.w327375 L (β • X + (𝔭.v490912 ^ r) • Y)) (hb : R.w098372 Y fun i => Real.exp (z r i) / R.J i)
    (w619423 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (w922789 i) ≤ Real.exp (z 0 i))
    (hV : R.v322820 V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) w682678) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.w020316 + 8 * r * W.v811181 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : w672538 R 𝔭 r z X L Y w922789 w982633 β := ⟨hX, hL, hY, hβ, w814361, w649543, hb, w619423⟩
  have hi' : R.w172008 V ![X, L, Y] := w413729 (hV.1 ()) d.v807956 fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.w020316 + 8 * r * W.v811181 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.w410449
    have := W.w522736 w233979 (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (w565708 W w233979 hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← w380379 W w233979 (X := X) (w286778 hV d.v807956 hi' 0 hX) (w286778 hV' d.v807956 hi'' 0 hX)
    (d.w109183 hV hi').1]
  exact d.v791119 W w233979 hc hl hV' hi''

def v298554 (R : w913560) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem v298554.v509008 {𝔖} {z : ℕ → ℝ} (h : v298554 R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

private theorem w866230 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) (hg : W.w767388 𝔖 P)
    {z} (hz : v298554 R 𝔖 z) (hs : R.w300071 z) (r : ℕ) :
    W.w348885 (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * w473205 R i := by
  refine ⟨fun α _ => ⟨hz _, w128868 hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * w473205 R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * w473205 R i) := by
    filter_upwards [w508728.eventually_ge_atTop 1] with i w513829
    rw [← w054213 w513829, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, w508728.eventually_ge_atTop 1] with i hi hPi w513829
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.w164950 hPi w513829).2.2.2
  calc R.J i * ((v921748.fin P).v490912 i : ℝ) = R.J i * P i := by simp [v921748.v490912]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ w513829 two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

private theorem w187312 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * w473205 R i) := by
  filter_upwards [w508728.eventually_ge_atTop 1] with i w513829
  rw [Real.exp_add, Real.exp_nat_mul, w054213 w513829, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (w449097 w513829) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ w513829 two_ne_zero, w034508 w513829]

theorem w340701 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) (hg : W.w767388 𝔖 P) {z}
    (hz : v298554 R 𝔖 z) {X X₂ : w453644} (h : R.v322820 X z) (h₂ : R.v322820 X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.v341837 (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ v874003 R.n r * r * √W.w020316 := by
  have hl := W.w866230 hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have w369714 := w764005 Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, v687809 Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, w369714 i]
  obtain ⟨V, hV, hi⟩ := w215328 l (hl.1 0 r.zero_le).2
  have w619423 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * w473205 R i) := by
    filter_upwards [w187312 (R := R) z (k := r + 1 - 0) (by omega), w016296.w171240] with i hi w513829
    linarith [mul_pos w513829 (Real.exp_pos (z i))]
  have d : w672538 R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * w473205 R i) X X₂ (v687809 Q X X₂) z z 1 := by
    refine ⟨h, h₂, w369714, w058786 1, Eventually.of_forall fun _ => one_ne_zero, ?_, w698971 Q h h₂ ?_, ?_⟩
    · have e : (v921748.fin P).v490912 ^ r = w220534 Q := funext fun i => by simp [v921748.v490912, Q]
      rw [one_smul, e]
      exact w225397 hc
    · filter_upwards [w187312 (R := R) z (k := r + 1 - r) (by omega), w016296.w171240] with i hi w513829
      rw [le_div_iff₀ w513829]
      linarith
    · simpa using w619423
  have w911673 := W.w210681 (w280348 hP) hg.1 hl h h₂ hz.v509008 hz.v509008 w369714 d.exp d.ne d.form d.below d.w641148 hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.w172008 V ![X, X₂, v687809 Q X X₂] := w413729 (hV.1 ()) l hi
  have w246706 : R.v490046 ![V, X] _ := w286778 hV l hi' 0 h
  have w002935 : w889322 R ![V + (1 : v998482) • X, V] :=
    w668151 (.w845256 (w595833 w246706)) d.exp d.ne (d.w109183 hV hi').1
  rw [one_smul] at w002935 w911673
  have clean : W.v599355 (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ w246706 (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.v509008⟩) w619423
  have hcd : W.v811181 (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (w274755 W w002935 r 0) _ (w274755 W w002935 1 1)
  rw [hcd, mul_zero, add_zero, ← w197759 R.n hr, ← Real.sq_sqrt W.w410449, ← mul_pow] at w911673
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (w405455 _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 w911673

private theorem w473928 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) (hg : W.w767388 𝔖 P) {x y}
    (hx : v298554 R 𝔖 x) (hy : v298554 R 𝔖 y) {X X' Y : w453644} (h : R.v490046 ![X, Y] ![x, y])
    (h' : R.v490046 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.v341837 (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * v874003 R.n r + 4 * v874003 R.n r ^ 2) * r * √W.w020316 := by
  have w002935 := w889322.w845256 h
  have p : w530770 (W.ζ r X) (W.ζ r Y) = 0 := w271929 W w002935 zero_ne_one r r
  have p' : w530770 (W.ζ r X') (W.ζ r Y) = 0 := w271929 W (.w845256 h') zero_ne_one r r
  have hcd : W.v811181 (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.v509008, hy.v509008⟩) _ (w274755 W w002935 r 0) _ (w274755 W w002935 r 1)
  have h4 := w454745 W (w280348 hP) (p.trans p'.symm).le (W.w340701 hP hg hx (h.w905906 0) (h'.w905906 0) hr hc)
  rw [hcd, show w225675 (W.ζ r Y) = _ from W.w818913 (h.w905906 1) r, NNReal.coe_natCast] at h4
  have h0 := w405455 R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring

private theorem w668438 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) (hg : W.w767388 𝔖 P) {x y}
    (hx : v298554 R 𝔖 x) (hy : v298554 R 𝔖 y) {X Y X₂ Y₂ : w453644} (h : R.v490046 ![X, Y] ![x, y])
    (h₂ : R.v490046 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.v341837 (fun i => P i ^ r) X X₂)
    (hY : R.v341837 (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ w507849 R.n r * r * √W.w020316 := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := w232567 h h₂ _ (w903420 hP (h.2.1 0) r) hX
  have s₁ := W.w473928 hP hg hx hy h c₁ hr e₁
  have s₂ := W.w473928 hP hg hy hx (w595833 c₁) (w595833 c₂) hr hY
  have s₃ := W.w473928 hP hg hx hy c₂ h₂ hr e₂
  rw [w593988.w661912 (W.ζ r Y), w593988.w661912 (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [w507849]
  ring

theorem w733652 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) (hg : W.w767388 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, v298554 R 𝔖 (z α) ∧ 0 < R.v115716 (z α))
    {Z Z₂ : σ → w453644} (h : R.v490046 Z z) (h₂ : R.v490046 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.v341837 (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ w507849 R.n r * r * √W.w020316 := by
  have scale : ∀ {Z : σ → w453644}, w889322 R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun w512847 => by
    rw [← W.w340089 w512847]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have w002935 := w889322.w845256 h
  have w256560 := w889322.w845256 h₂
  rw [scale w002935, scale w256560]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((w405455 _ _).trans (w052438 _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.w460050 w002935 e, ← W.w460050 w256560 e]
    refine (W.w340701 hP hg (hz (e ())).1 (h.w905906 _) (h₂.w905906 _) hr (hc _)).trans ?_
    gcongr
    exact w052438 _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.v490046 (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.v490046 (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.w460050 w002935 e, ← W.w460050 w256560 e]
    rw [pair, pair] at c c₂
    rw [pair, pair, w402547 W (.w845256 c), w402547 W (.w845256 c₂)]
    exact W.w668438 hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end w678855
theorem w525006 (n : ℕ) : Tendsto (w507849 n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (v874003 n) atTop (𝓝 0) := by
    unfold v874003
    simpa using inner.sqrt
  unfold w507849
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3

end w357961.w075803
