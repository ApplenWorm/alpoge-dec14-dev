module

public import P.M07581
import P.M79394

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

open w913560 w262676

private theorem w405455 (n r : ℕ) : 0 ≤ v874003 n r := by
  unfold v874003
  exact Real.sqrt_nonneg _

private theorem w197759 (n : ℕ) {r : ℕ} (hr : 0 < r) : (v874003 n r * r) ^ 2 = 32 * n * r + 64 * n ^
    2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [mul_pow, v874003, Real.sq_sqrt (by positivity)]
  field_simp

private theorem w052438 (n r : ℕ) : v874003 n r ≤ w507849 n r := by
  unfold w507849
  have he := w405455 n r
  have h2 : 2 * v874003 n r ≤ √(8 * v874003 n r + 4 * v874003 n r ^ 2) := by
    calc 2 * v874003 n r = √((2 * v874003 n r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  linarith [Real.sqrt_nonneg (8 * v874003 n r + 4 * v874003 n r ^ 2)]

private theorem w865629 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans ((Real.sqrt_sq_eq_abs a).symm.le.trans
    ((Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hb).le))

private theorem w388164 (R : w913560) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  R.hU (R.w513829.eventually_ge_atTop 1)

namespace w678855
variable {R : w913560} (W : w678855 R)

private theorem w410449 : 0 ≤ W.w020316 :=
  mul_nonneg (Nat.cast_nonneg _) W.w664480.le

theorem w210681 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hl : W.w348885 𝔭 𝔖 r
    z) {X L Y V : w453644}
    {w922789 w982633} (hX : R.v322820 X w922789) (hL : R.v322820 L w982633) (hX' : w922789 ∈ 𝔖) (hL' : w982633 ∈ 𝔖) (hY : ∀ i,
             Loc (Y i))
    {β : v998482} (hβ : R.v860484 β) (w814361 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (w649543 : R.w327375 L (β • X + (𝔭.v490912 ^ r) • Y)) (hb : R.w098372 Y fun i => Real.exp (z r i) / R.J i)
    (w619423 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (w922789 i) ≤ Real.exp (z 0 i))
    (hV : R.v322820 V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y
        i ω)) w682678) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.w020316 + 8 * r * W.v811181 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have hd : w672538 R 𝔭 r z X L Y w922789 w982633 β := ⟨hX, hL, hY, hβ, w814361, w649543, hb, w619423⟩
  have hψ : Measurable fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2] := measurable_of_countable _
  have hiV : R.w172008 V ![X, L, Y] := by
    refine w413729 (hV.1 ()) hd.v807956 fun i => ?_
    have e : (fun ω α => ![X, L, Y] α i ω) =
        (fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2]) ∘ fun ω => (X i ω, L i ω, Y i ω) := by
      funext ω α
      fin_cases α <;> rfl
    rw [e]
    exact (hi i).comp measurable_id hψ
  have hs := (hd.w109183 hV hiV).1
  have w093242 : R.v490046 ![V, X] ![z 0, w922789] := w286778 hV hd.v807956 hiV 0 hX
  have key := fun V' (h1 : R.v322820 V' (z 0)) (h2 : R.w172008 V' ![X, L, Y]) => by
    have hst := hd.v791119 W w233979 hc hl h1 h2
    rwa [w380379 W w233979 w093242 (w286778 h1 hd.v807956 h2 0 hX) hs] at hst
  have hnn := (sq_nonneg _).trans (key V hV hiV)
  have hle := w565708 W w233979 hc hX hL hX' hL' hY (hl.1 0 (Nat.zero_le _)).2 (hl.1 0
      (Nat.zero_le _)).1
    (r : ℝ≥0) fun V' h1 h2 => (le_abs_self _).trans (Real.abs_le_sqrt (key V' h1 h2))
  rw [sq]
  exact (mul_le_mul hle hle dist_nonneg (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hnn).le

def v298554 (R : w913560) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem v298554.v509008 {𝔖} {z : ℕ → ℝ} (h : v298554 R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

private theorem w351190 (z : ℕ → ℝ) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    Real.exp (z i + ((k + 1 : ℕ) : ℝ) * w473205 R i) =
      Real.exp (z i + (k : ℝ) * w473205 R i) * (2 * R.J i ^ 2 * R.P₀ i) := by
  filter_upwards [w388164 R] with i hi
  rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.exp_add, w054213 hi]

private theorem w866230 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) (hg
    : W.w767388 𝔖 P)
    {z} (hz : v298554 R 𝔖 z) (hs : R.w300071 z) (r : ℕ) :
    W.w348885 (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * w473205 R i := by
  refine ⟨fun α _ => ⟨hz (r + 1 - α), w128868 hs _⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine hg.2.2 _ (hz (r + 1 - α)) _ (hz (r + 1 - (α + 1))) ?_
    filter_upwards [w351190 z (r + 1 - (α + 1))] with i hi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    exact le_of_eq (mul_comm _ _)
  · filter_upwards [w351190 z (r + 1 - (α + 1)), w388164 R, hP] with i hi w513829 hPi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    have w106157 := Finset.mem_Icc.1 (Finset.mem_filter.1 hPi).1
    have hle : (P i : ℝ) ≤ 2 * R.J i ^ 10 :=
      (Nat.cast_le.2 w106157.2).trans (Nat.floor_le (by positivity))
    have hP0 : R.J i ^ 10 ≤ (R.P₀ i : ℝ) := Nat.le_ceil _
    have w717890 : (P i : ℝ) ≤ 2 * R.P₀ i := by linarith
    have hJP : R.J i * (P i : ℝ) ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      have h0 : (0 : ℝ) ≤ 2 * R.J i * R.P₀ i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left w717890 (by linarith : (0 : ℝ) ≤ R.J i),
        mul_le_mul_of_nonneg_right w513829 h0]
    have hE := Real.exp_pos (z i + ((r + 1 - (α + 1) : ℕ) : ℝ) * w473205 R i)
    simp only [v921748.v490912, Int.cast_natCast]
    nlinarith

private theorem w187312 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * w473205 R i) := by
  filter_upwards [w388164 R] with i hi
  have h1 := w449097 hi
  have hP : (1 : ℝ) ≤ R.P₀ i := w034508 hi
  have hk' : Real.exp (w473205 R i) ≤ Real.exp (k * w473205 R i) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left (Real.log_nonneg h1) (by exact_mod_cast hk))
  rw [w054213 hi] at hk'
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by nlinarith
  rw [Real.exp_add]
  have hE := Real.exp_pos (z i)
  nlinarith

theorem w340701 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) (hg :
    W.w767388 𝔖 P) {z}
    (hz : v298554 R 𝔖 z) {X X₂ : w453644} (h : R.v322820 X z) (h₂ : R.v322820 X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.v341837 (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ v874003 R.n r * r * √W.w020316 := by
  have w112801 := w280348 hP
  have hs : R.w300071 z := h.2.1 ()
  have w688841 : ∀ i, Loc (X i) := h.1 ()
  have w226954 : ∀ i, Loc (X₂ i) := h₂.1 ()
  have w603626 : R.v860484 (1 : v998482) := ⟨0, .of_forall fun i => by simp⟩
  have w713276 : ∀ᶠ i in (R.U : Filter ℕ), (1 : v998482) i ≠ 0 := .of_forall fun i => one_ne_zero
  have w649543 : R.w327375 X₂ ((1 : v998482) • X + ((v921748.fin P).v490912 ^ r) • v687809 (fun i => P i ^ r) X X₂) := by
    convert w225397 hc using 2 <;> funext i ω <;> simp [v921748.v490912]
  have hb : R.w098372 (v687809 (fun i => P i ^ r) X X₂)
      fun i => Real.exp (z i + ((r + 1 - r : ℕ) : ℝ) * w473205 R i) / R.J i := by
    refine w698971 _ h h₂ ?_
    filter_upwards [w187312 (R := R) z (k := r + 1 - r) (by omega), w388164 R] with i h1 h2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have w619423 : ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * |(1 : v998482) i| * Real.exp (z i) ≤ Real.exp (z i + ((r + 1 - 0 : ℕ) : ℝ) * w473205 R i)
          := by
    filter_upwards [w187312 (R := R) z (k := r + 1 - 0) (by omega), w388164 R] with i h1 h2
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    nlinarith [Real.exp_pos (z i)]
  have hd : w672538 R (.fin P) r (fun α i => z i + ((r + 1 - α : ℕ) : ℝ) * w473205 R i) X X₂
      (v687809 (fun i => P i ^ r) X X₂) z z 1 := ⟨h, h₂, w764005 _ w688841 w226954, w603626, w713276, w649543, hb, w619423⟩
  have hpos : 0 ≤ v874003 R.n r * r * √W.w020316 :=
    mul_nonneg (mul_nonneg (w405455 _ _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  refine w565708 W w112801 hg.1 h h₂ hz.v509008 hz.v509008 (w764005 (fun i => P i ^ r) w688841 w226954)
    (w128868 hs _) (hz (r + 1 - 0)) _ fun V hV hiV => w865629 hpos ?_
  have w093242 : R.v490046 ![V, X] ![_, z] := w286778 hV hd.v807956 hiV 0 h
  have hF := w668151 (w889322.w845256 (w595833 w093242)) w603626 w713276 (hd.w109183 hV hiV).1
  have e1 : V + (1 : v998482) • X = V + X := by
    funext i ω
    simp
  rw [e1] at hF
  have w005232 := hg.2.1 ![V, X] _ w093242 (fun α => by fin_cases α; exacts [hz (r + 1 - 0), hz.v509008]) (by
    filter_upwards [w619423] with i hi
    simpa using hi)
  have hst := hd.v791119 W w112801 hg.1 (W.w866230 hP hg hz hs r) hV hiV
  have hcd : W.v811181 (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := w005232 _ (w274755 W hF (r : ℝ≥0) 0) _ (w274755
      W hF 1 1)
  rw [e1, hcd, mul_zero, add_zero] at hst
  rw [mul_pow, w197759 R.n hr, Real.sq_sqrt W.w410449]
  exact hst

private theorem w473928 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121
    i) (hg : W.w767388 𝔖 P) {x y}
    (hx : v298554 R 𝔖 x) (hy : v298554 R 𝔖 y) {X X' Y : w453644} (h : R.v490046 ![X, Y] ![x, y])
    (h' : R.v490046 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.v341837 (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * v874003 R.n r + 4 * v874003 R.n r ^ 2) * r * √W.w020316 := by
  have w112801 := w280348 hP
  have hF : w889322 R ![X, Y] := w889322.w845256 h
  have hF' : w889322 R ![X', Y] := w889322.w845256 h'
  have hδ := W.w340701 hP hg hx (X := X) (X₂ := X') (h.w905906 0) (h'.w905906 0) hr hc
  have hip : w530770 (W.ζ r X) (W.ζ r Y) ≤ w530770 (W.ζ r X') (W.ζ r Y) :=
    ((w271929 W hF (α := 0) (γ := 1) (by decide) _ _).trans (w271929 W hF' (α := 0) (γ := 1) (by decide)
        _ _).symm).le
  have hsq := w454745 W w112801 hip hδ
  have w005232 := hg.1 ![X, Y] ![x, y] h (fun α => by fin_cases α; exacts [hx.v509008, hy.v509008])
  have hcd : W.v811181 (.fin P) (W.ζ r Y) (W.ζ r X) = 0 := w005232 _ (w274755 W hF (r : ℝ≥0) 0) _ (w274755 W hF
      (r : ℝ≥0) 1)
  rw [hcd, W.w818913 (X := Y) (z := y) (h.w905906 1), mul_zero, add_zero, NNReal.coe_natCast] at hsq
  have he := w405455 R.n r
  have w376869 : 0 ≤ 8 * v874003 R.n r + 4 * v874003 R.n r ^ 2 := by nlinarith
  refine w865629 (by positivity) (hsq.trans (le_of_eq ?_))
  linear_combination (-((r : ℝ) ^ 2 * √W.w020316 ^ 2)) * Real.sq_sqrt w376869

private theorem w668438 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121
    i) (hg : W.w767388 𝔖 P) {x y}
    (hx : v298554 R 𝔖 x) (hy : v298554 R 𝔖 y) {X Y X₂ Y₂ : w453644} (h : R.v490046 ![X, Y] ![x, y])
    (h₂ : R.v490046 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.v341837 (fun i => P i ^ r) X X₂)
    (hY : R.v341837 (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ w507849 R.n r * r *
        √W.w020316 := by
  obtain ⟨X₃, h13, h23, w071522, w485119⟩ :=
    w232567 h h₂ (fun i => P i ^ r) (w903420 hP (h.2.1 0) r) hX
  have s1 := W.w473928 hP hg hx hy h h13 hr w071522
  have s2 := W.w473928 hP hg hy hx (w595833 h13) (w595833 h23) hr hY
  rw [w593988.w661912 (W.ζ r Y), w593988.w661912 (W.ζ r Y₂)] at s2
  have w624511 := W.w473928 hP hg hx hy h23 h₂ hr w485119
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add s1 s2) w624511).trans (le_of_eq ?_))
  unfold w507849
  ring

theorem w733652 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) (hg :
    W.w767388 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, v298554 R 𝔖 (z α) ∧ 0 < R.v115716 (z
        α))
    {Z Z₂ : σ → w453644} (h : R.v490046 Z z) (h₂ : R.v490046 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.v341837 (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ w507849 R.n r * r * √W.w020316 := by
  have hpos : 0 ≤ w507849 R.n r * r * √W.w020316 := by
    unfold w507849
    positivity
  rcases (by omega : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2) with h0 | h1 | h2
  · have := Fintype.card_eq_zero_iff.1 h0
    rw [show Z₂ = Z from funext fun α => isEmptyElim α, dist_self]
    exact hpos
  · obtain ⟨α, hα⟩ := Fintype.card_eq_one_iff.1 h1
    let e : Unit ≃ σ := ⟨fun _ => α, fun _ => (), fun _ => rfl, fun y => (hα y).symm⟩
    have hK : ∀ Z' : σ → w453644, R.v490046 Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' α) := fun Z' hZ' =>
      (W.w460050 (w889322.w845256 hZ') e _).symm
    rw [hK Z h, hK Z₂ h₂, ← W.w177956 (h.w905906 α), ← W.w177956 (h₂.w905906 α)]
    refine (W.w340701 hP hg (hz α).1 (h.w905906 α) (h₂.w905906 α) hr (hc α)).trans ?_
    gcongr
    exact w052438 _ _
  · let e : Fin 2 ≃ σ := (Fintype.equivFinOfCardEq h2).symm
    have e1 : ∀ {T : Type} (f : σ → T), f ∘ e.toEmbedding = ![f (e 0), f (e 1)] := fun f => by
      funext k
      fin_cases k <;> rfl
    have w009678 : ∀ Z' : σ → w453644, R.v490046 Z' z → R.v490046 ![Z' (e 0), Z' (e 1)] ![z (e 0), z (e 1)]
        := by
      intro Z' hZ'
      have := hZ'.comp e.toEmbedding
      rwa [e1 Z', e1 z] at this
    have hK : ∀ Z' : σ → w453644, R.v490046 Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' (e 0)) ⊞ W.ζ 1 (Z' (e 1)) := by
      intro Z' hZ'
      rw [← W.w460050 (w889322.w845256 hZ') e, ← w402547 W (w889322.w845256 (w009678 Z' hZ'))]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hK Z h, hK Z₂ h₂, w593988.w658576, w593988.w658576, ← W.w177956 (h.w905906 (e 0)),
      ← W.w177956 (h.w905906 (e 1)), ← W.w177956 (h₂.w905906 (e 0)), ← W.w177956 (h₂.w905906 (e 1))]
    exact W.w668438 hP hg (hz (e 0)).1 (hz (e 1)).1 (w009678 Z h) (w009678 Z₂ h₂) hr (hc (e
        0)) (hc (e 1))

end w678855

theorem w525006 (n : ℕ) : Tendsto (w507849 n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => (8 * n : ℝ) / r) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun r : ℕ => v874003 n r) atTop (𝓝 0) := by
    have h3 := ((h1.const_mul 4).add (h1.pow 2)).sqrt
    rw [show (0 : ℝ) = √(4 * 0 + 0 ^ 2) by simp]
    refine h3.congr fun r => ?_
    unfold v874003
    congr 1
    ring
  have h4 := (((h2.const_mul 8).add ((h2.pow 2).const_mul 4)).sqrt).const_mul 3
  show Tendsto (fun r => 3 * √(8 * v874003 n r + 4 * v874003 n r ^ 2)) atTop (𝓝 0)
  convert h4 using 2
  simp

end w357961.w075803
