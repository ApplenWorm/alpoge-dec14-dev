module

public import P.M01207
public import P.M84580
public import P.M79394

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w046331
open w913560 w678855 w262676

variable {R : w913560} (W : w678855 R) {σ : Type} [Fintype σ] (o : Fin R.n)

def w546900 [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then w939442 o t p.2 else 0

theorem w365740 [DecidableEq σ] {Z : σ → w453644} (h : w889322 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (w546900 o t α) = W.w907214 o t (Z α) :=
  W.w028864 h α (w939442 o t)

theorem w615974 {Z : σ → w453644} (h : w889322 R Z) {α γ : σ} (w713276 : α ≠ γ) (s t : ℝ≥0) :
    w530770 (W.w907214 o s (Z α)) (W.w907214 o t (Z γ)) = 0 := by
  classical
  rw [← w365740 W o h s α, ← w365740 W o h t γ, W.w152492 h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α <;> simp [w546900, hδ, w713276]

theorem w829609 {X Y : w453644} (h : w889322 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => w939442 o t p.2) = W.w907214 o t X ⊞ W.w907214 o t Y :=
  W.w500686 h _

theorem w382327 {X V : w453644} (h : w889322 R ![X, V]) {z}
    (hs : R.v322820 (V + (1 : v998482) • X) z) (t : ℝ≥0) :
    (W.w907214 o t (V + (1 : v998482) • X) ⊞ W.w907214 o t V : W.X) = W.w907214 o t X ⊞ W.w907214 o t V := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : v998482) i ≠ 0 := .of_forall fun _ => one_ne_zero
  rw [← w829609 W o h, ← w829609 W o (w668151 h (β := 1) (w058786 1) h1 hs),
    ← w575233]
  exact W.w941383 _ 0 1 1 1 _ zero_ne_one h.1 h.2 (w058786 1) (w058786 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem w410449 : 0 ≤ W.w020316 :=
  mul_nonneg (Nat.cast_nonneg _) W.w664480.le

variable {𝔭 : v921748} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : w453644} {w922789 w982633 : ℕ → ℝ}

theorem w836614 (d : w672538 R 𝔭 r z X L Y w922789 w982633 1) (w233979 : 𝔭.v364617 R) (hc : W.w451201 𝔭 𝔖)
    (hl : W.w348885 𝔭 𝔖 r z) (hV : R.v322820 V (z 0)) (hi : R.w172008 V ![X, L, Y])
    (hcd : W.v811181 𝔭 (W.w907214 o r V) (W.w907214 o r (V + (1 : v998482) • X)) = 0) :
    dist (W.ν 𝔭 (W.w907214 o r X ⊞ W.w907214 o r V)) (W.ν 𝔭 (W.w907214 o r L ⊞ W.w907214 o r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.w020316 := by
  obtain ⟨hW, hi'⟩ := d.w109183 hV hi
  have hsum := d.w526591 W hl hV hi
  have w437451 : ∀ i, Loc ((V + L) i) := fun i =>
    ((hV.1 () i).v908891 (d.w830289.1 () i)).comp fun c => c.1 + c.2
  have w403742 : R.v322820 (V + (1 : v998482) • L) (z 0) := by
    rw [one_smul]
    exact w481502 hsum w437451 (d.w296123 V).symm
  have w539497 : w889322 R ![X, V] := .w845256 (w595833 (w286778 hV d.v807956 hi 0 d.w544112))
  have fL : w889322 R ![L, V] := .w845256 (w595833 (w286778 hV d.v807956 hi 1 d.w830289))
  have hloc := W.w680698 (o := o) w233979 hc hl hW d.w442218
    (w291607 (hW.1 ()) d.v807956 hi' 2) d.below
  have e : W.w907214 o r (V + (1 : v998482) • X + (𝔭.v490912 ^ r) • Y) = W.w907214 o r (V + L) :=
    W.w098475 _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => w437451) fun _ => (d.w296123 V).symm
  rw [e, ← one_smul v998482 L] at hloc
  have key := w454745 W w233979
    ((w615974 W o (w668151 w539497 d.exp d.ne hW) zero_ne_one r r).trans
    (w615974 W o (w668151 fL (β := 1) (w058786 1) (.of_forall fun _ => one_ne_zero) w403742)
      zero_ne_one r r).symm).le hloc
  dsimp at key
  rw [w382327 W o w539497 hW, w382327 W o fL w403742, hcd, mul_zero, add_zero] at key
  have hN := W.w655186 (o := o) hV r
  rw [NNReal.coe_natCast] at hN
  have ho : ((o : ℕ) : ℝ) ≤ R.n := by exact_mod_cast o.2.le
  have hs : √W.w020316 ^ 2 = W.w020316 := Real.sq_sqrt (w410449 W)
  refine key.trans ?_
  calc _ ≤ 8 * (4 * (o : ℕ) * √W.w020316) * (r * √W.w020316) + 4 * (4 * (o : ℕ) * √W.w020316) ^ 2 := by
        gcongr
    _ = (32 * (o : ℕ) * r + 64 * ((o : ℕ) : ℝ) ^ 2) * W.w020316 := by
        linear_combination (32 * ((o : ℕ) : ℝ) * r + 64 * ((o : ℕ) : ℝ) ^ 2) * hs
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (w410449 W)

theorem w988089 (w233979 : 𝔭.v364617 R) (hc : W.w451201 𝔭 𝔖) (hX : R.v322820 X w922789)
    (hL : R.v322820 L w982633) (hX' : w922789 ∈ 𝔖) (hL' : w982633 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v}
    (w573381 : R.w300071 v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.v322820 V v → R.w172008 V ![X, L, Y] →
      dist (W.ν 𝔭 (W.w907214 o t X ⊞ W.w907214 o t V)) (W.ν 𝔭 (W.w907214 o t L ⊞ W.w907214 o t V)) ≤ e) :
    dist (W.ν 𝔭 (W.w907214 o t X)) (W.ν 𝔭 (W.w907214 o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.w220357 w233979 _ _ e (t * √W.w020316) fun m => ?_
  obtain ⟨V, hV, hi, w651147⟩ := w069119 l (w := fun _ : Fin m => v) fun _ => w573381
  have w766565 : R.v490046 (Sum.elim (fun _ : Unit => X) V) _ := w651147 (fun _ _ x => x 0) _ hX
  have w809109 : R.v490046 (Sum.elim (fun _ : Unit => L) V) _ := w651147 (fun _ _ x => x 1) _ hL
  have w539497 := w889322.w845256 w766565
  have fL := w889322.w845256 w809109
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, w546900 o t (.inl ()), w546900 o t (.inl ()),
    fun k => w546900 o t (.inr k), fun k => w546900 o t (.inr k), w539497, fL,
    hc _ _ w766565 (by rintro (_ | _) <;> assumption), hc _ _ w809109 (by rintro (_ | _) <;> assumption),
    w365740 W o w539497 t _, w365740 W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_,
    fun k => ?_⟩
  · simp only [w365740 W o w539497, w365740 W o fL]
    rfl
  · rw [w365740 W o w539497]
    exact W.w655186 (hV.w905906 k) t
  · simp only [w365740 W o w539497]
    exact w615974 W o w539497 (Sum.inr_injective.ne hk) t t
  · simp only [W.w648077 w539497, W.w648077 fL, w365740 W o w539497, w365740 W o fL]
    exact h (V k) (hV.w905906 k) (w413729 (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

theorem w030057 {z : ℕ → ℝ} (h : v298554 R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

theorem w866230 {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i)
    (hg : W.w767388 𝔖 P) {z} (hz : v298554 R 𝔖 z) (hs : R.w300071 z) (r : ℕ) :
    W.w348885 (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * w473205 R i := by
  refine ⟨fun α _ => ⟨hz _, w128868 hs _⟩, fun α hα => ?_⟩
  have e : ∀ i, 1 ≤ R.J i → Real.exp (z i + (r + 1 - α : ℕ) * w473205 R i) =
      2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * w473205 R i) := fun i w513829 => by
    rw [← w054213 w513829, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) ?_, ?_⟩
  · filter_upwards [w508728.eventually_ge_atTop 1] with i w513829
    exact (e i w513829).ge
  · filter_upwards [hP, w508728.eventually_ge_atTop 1] with i hPi w513829
    have hm : ((v921748.fin P).v490912 i : ℝ) = P i := by simp [v921748.v490912]
    have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.w164950 hPi w513829).2.2.2
    rw [e i w513829, hm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hJ2 : R.J i ≤ R.J i ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hle (zero_le_one.trans w513829),
      mul_le_mul_of_nonneg_right hJ2 (Nat.cast_nonneg (α := ℝ) (R.P₀ i))]

theorem w187312 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * w473205 R i) := by
  filter_upwards [w508728.eventually_ge_atTop 1] with i w513829
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by
    nlinarith [mul_le_mul_of_nonneg_left (w034508 w513829) (sq_nonneg (R.J i))]
  rw [Real.exp_add, Real.exp_nat_mul, w054213 w513829, mul_comm (Real.exp _)]
  gcongr
  exact h2.trans (le_self_pow₀ (w449097 w513829) (by omega))

theorem w096538 {P : ℕ → ℕ} {x} {X₂ : w453644} (h : R.v322820 X x)
    (h₂ : R.v322820 X₂ x) (hc : R.v341837 (fun i => P i ^ r) X X₂) :
    w672538 R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * w473205 R i) X X₂
      (v687809 (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, w764005 _ (h.1 ()) (h₂.1 ()), w058786 1, .of_forall fun _ => one_ne_zero,
    ?_, w698971 _ h h₂ ?_, ?_⟩
  · rw [one_smul]
    convert w225397 hc using 3
    funext i
    simp [v921748.v490912]
  · filter_upwards [w187312 (R := R) x (k := r + 1 - r) (by omega),
      w508728.eventually_ge_atTop 1] with i hi w513829
    rw [le_div_iff₀ (by linarith)]
    linarith
  · filter_upwards [w187312 (R := R) x (k := r + 1 - 0) (by omega),
      w508728.eventually_ge_atTop 1] with i hi w513829
    have := mul_pos (show 0 < R.J i by linarith) (Real.exp_pos (x i))
    simp only [Pi.one_apply, Int.cast_one, abs_one, mul_one]
    linarith

theorem w883353 {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i)
    (hg : W.w767388 𝔖 P) {x} (hx : v298554 R 𝔖 x) {X₂ : w453644} (h : R.v322820 X x)
    (h₂ : R.v322820 X₂ x) (r : ℕ) (hc : R.v341837 (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.w907214 o r X)) (W.ν (.fin P) (W.w907214 o r X₂)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.w020316 := by
  have hl := w866230 W hP hg hx (h.2.1 ()) r
  have d := w096538 (P := P) (r := r) h h₂ hc
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.w020316 := mul_nonneg (by positivity) (w410449 W)
  obtain ⟨w333658, w809678⟩ := hl.1 0 r.zero_le
  refine (Real.le_sqrt dist_nonneg h0).1 <| w988089 W o (w280348 hP) hg.1 h h₂
    (w030057 hx) (w030057 hx) d.w442218 w809678 w333658 r fun V hV hi => Real.le_sqrt_of_sq_le ?_
  have w246706 : R.v490046 ![V, X] _ := w286778 hV d.v807956 hi 0 h
  have w002935 : w889322 R ![V + (1 : v998482) • X, V] :=
    w668151 (.w845256 (w595833 w246706)) d.exp d.ne (d.w109183 hV hi).1
  rw [one_smul] at w002935
  have clean := hg.2.1 _ _ w246706 (Fin.forall_fin_two.2 ⟨w333658, w030057 hx⟩)
    (d.w641148.mono fun i hi => by simpa using hi)
  refine w836614 W o d (w280348 hP) hg.1 hl hV hi ?_
  rw [one_smul]
  exact clean _ (W.w107552 (o := o) w002935 r 0) _ (W.w107552 (o := o) w002935 r 1)
end w357961.w075803.w046331
