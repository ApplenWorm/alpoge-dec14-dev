import P.M84160

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w560388 w357961.w560388.w779380 w322504 v747052

namespace w421389
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : w322504.{0} (w646443 p)} {κ : ℝ}

omit [Fintype B] [DecidableEq B] in
private theorem w878683 (β : B) : Measurable fun ω : v080436 B => (ω β).1 := (measurable_pi_apply β).fst

private theorem w910426 (X : w207321 p Ω j κ) (P : w478944) {E F : Set (v080436 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.w682062 ⊆ F) : X.v159054 P (X.C.cell E) ≤ X.v159054 P (X.C.cell F) := by
  have hM : MeasurableSet (P.w178482 : Set (v080436 B)) := P.w352401
  have hK := hM.diff P.w041753
  rw [w769042.w448424, w207321.M, w207321.v436134, ← X.C.w391559 _ _ hE hM, ← X.C.w391559 _ _ hF hM,
    ← X.C.w816944 _ _ (hF.inter hM) hK]
  refine X.C.w872841 (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.w682062
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

variable (p) in
private def v368323 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) : Set (v080436 B) :=
  {ω | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem w962544 (P : w478944) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (v368323 p P D H) := by
  have m : Measurable (w207321.v616128 (p := p) P D : v080436 B → B → ℤ) :=
    Measurable.of_eval fun β => ((w878683 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p B) in
private def w804132 (P : w478944) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem w452884 (P : w478944) (D : ℕ) {ω : v080436 B} (hω : ω ∈ P.w682062) :
    ω ∈ v368323 p P D (w804132 B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have w483221 : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have w573381 := hω.1 β
    have hx := hω.2 β
    simp only [w340883] at w573381
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [w573381.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [w573381.2, hx.1]) hq)⟩
  refine ⟨fun β => (w207321.v616128 (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_),
    fun β => ?_⟩
  · have := w483221 β
    rw [Finset.mem_range, w207321.v616128]
    omega
  · have := w483221 β
    simp only [w207321.v616128]
    omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w577492 (P : w478944) (D : ℕ) {ω : v080436 B} {β : B} {h : ℕ} (e : w207321.v616128 (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [w207321.v616128, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', w478944.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem w556178 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ w779380.w726233 p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (w779380.w726233 p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [w779380.w726233, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem w698960 (P : w478944) {D s : ℕ} (hs : s ≤ p ^ D) {ω : v080436 B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : w207321.v616128 (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - w779380.w726233 p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ w779380.w726233 p j D d β * (p : ℝ) ^ D := by
    simpa using w556178 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : w779380.w726233 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : w779380.w726233 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [w779380.w726233, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (w577492 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

section Lift
variable {M : w322504.{0} (w646443 p)} {c s : ℕ} {w : v501792 M j c} {η : ℝ} (g : w277862 w s η)
omit [Fintype B] in
private theorem v327209 : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem v693254 : g.lift ⊥ = ⊥ :=
  w694147.w974805 (L := g.N.Sub Unit) ((g.w459166 ⊥).trans_eq (by rw [w629957, mul_zero]))
end Lift

private theorem w371369 (X : w207321 p Ω j κ) (P : w478944) (S : Ω.Sub Unit) : w553964 (X.v159054 P S) ≤ 1 := by
  have top : w553964 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.w600719, ← w230914, X.C.w950659 _ .univ, X.law, probReal_univ]
  have h₁ : w553964 (S ⊓ X.M P) ≤ w553964 (⊤ : Ω.Sub Unit) := w367611.monotone le_top
  have h₂ : 0 ≤ w553964 (S ⊓ X.v436134 P) := ENNReal.toReal_nonneg
  rw [w769042.w785871]
  linarith

private theorem w099216 (T : Finset B) (ω : v080436 B) : v957874 (w344779 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [w779380.v957874, w779380.w344779, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Window
variable {X : w207321 p Ω j κ} {P : w478944} {D c s : ℕ} {η : ℝ} {w : v501792 (X.w427199 P) j (c + 1)} (g : w277862 w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.v121055 H = X.v159054 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem w073283 (d : B → ℕ) :
    MeasurableSet (P.w682062 ∩ {ω : v080436 B | ∀ β, |P.y ω β - w779380.w726233 p j D d β| ≤ 2}) := by
  refine P.w041753.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.w880542).sub_const _).abs measurable_const

include hw
private theorem w752397 {H : Set (B → ℕ)} {F : Set (v080436 B)} (hF : MeasurableSet F)
    (h : v368323 p P D H ∩ P.w682062 ⊆ F) : w.G.v121055 H ≤ X.v159054 P (X.C.cell F) :=
  (hw H).trans_le (w910426 X P (w962544 P D H) hF h)

private theorem w280611 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.v121055 {d} ≤ g.lift (X.v159054 P (X.C.cell (P.w682062 ∩ {ω | ∀ β, |P.y ω β - w779380.w726233 p j D d β| ≤ 2}))) := by
  refine (g.w575121 d).trans (v327209 g (w752397 hw (w073283 d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => w698960 P hs (e β) (hh β)⟩

private theorem w000602 (hs : s ≤ p ^ D) (E : Set (v080436 B)) (hE : MeasurableSet E) : g.lift (X.v159054 P (X.C.cell E)) ≤
    g.a.G.v121055 {d | ∃ ω ∈ E ∩ P.w682062, ∀ β, |P.y ω β - w779380.w726233 p j D d β| ≤ 2} := by
  have cover : X.v159054 P (X.C.cell E) ≤ w.G.v121055 {h | ∃ ω ∈ E ∩ P.w682062, ∀ β, w207321.v616128 (p := p) P D ω β = h β} := by
    rw [hw]
    refine w910426 X P hE (w962544 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := w452884 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (v327209 g cover).trans ((g.w380272 _).trans (g.a.G.w020777 ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => w698960 P hs (e β) (hd β)⟩

private theorem w180739 (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    w779380.w726233 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.w682062 ∩ {ω : v080436 B | ∀ β, |P.y ω β - w779380.w726233 p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, w305471⟩ => ?_
    have h₁ := (abs_le.1 (w305471 β)).1
    have h₂ := (hω.1 β).1
    simp only [w478944.y, w340883] at h₁ h₂
    linarith [(hω.2 β).2]
  have := w280611 g hw hs d
  rw [empty, X.C.w476128, w207321.v159054, w441530, v693254 g, le_bot_iff, w779380.w420888.v121055, w779380.w420888.w861796,
    w904066.w924329] at this
  exact hd this

private theorem w609708 (u : w592318 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.v159054 P S).v945542 (w.U ξ).1 = X.v159054 P (S.v945542 (u.U ξ).1))
    (x : w846893.w300491 p B (w646443 p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (w344779 T) 0 a).v945542 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - w779380.w726233 p j D d β)) :
    (g.a.G.v121055 {d}).v945542 (w165243 g.a.T x) ≤ g.lift (X.v159054 P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.w178482 : Set (v080436 B)) := P.w352401
  have hL : MeasurableSet {ω : v080436 B | a + c / (p : ℝ) ^ D ≤ v957874 (w344779 T) 0 ω} :=
    measurableSet_le measurable_const (w261979 _ _)
  have cover : w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.v159054 P (X.M P ⊓ X.Y 0 (w344779 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (w344779 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.w178482 ∩ {ω | a + c / (p : ℝ) ^ D ≤ v957874 (w344779 T) 0 ω}) := by
      rw [X.w536150]
      exact (X.C.w391559 _ _ hM hL).symm
    rw [cut]
    refine w752397 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - w779380.w726233 p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (w577492 P D (e β))).2
      have h₂ := w556178 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ w779380.w726233 p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [w478944.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, w099216]
    linarith
  refine (g.move _ d).trans (v327209 g ((w904066.w316784 _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (w991543 _ Unit).mono ((w904066.w316784 _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]

private theorem w540678 (u : w592318 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.v159054 P S).v945542 (w.U ξ).1 = X.v159054 P (S.v945542 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - w779380.w726233 p j D d β)) :
    (g.a.G.v121055 {d}).v945542 (w165243 g.a.T (w846893.w664217 p (w646443 p) z)) ≤ g.lift (X.v159054 P (X.Y z (w344779 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (w344779 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [w344779], X.w536150, ← X.C.w600719]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [w099216] using ha)
    rw [this, w207321.v159054, w706484, g.lift_top]
    exact le_top
  exact w609708 g hw u hc hU _ hT (u.pt z T) d a ha
end Window

end w421389

open w421389 in
theorem w332265 : w421389 := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.w641148])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := w835659 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D w599326 w643909 u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := w180387 u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.v159054 P S)
    mono := (v327209 g).comp (w991543 (X.w598573 P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, w207321.v159054, w965844 _ ((Sub.w972527 _).trans_le h)]
    w895121 S := congrArg g.lift (w769042.w354963 _ S)
    lift_top := by rw [w207321.v159054, w706484, g.lift_top]
    w649978 S := (w769042.w785871 _ S).ge.trans (g.w649978 _)
    w459166 S := by
      rw [← w769042.w785871 (X.w598573 P)]
      refine (g.w459166 _).trans ?_
      nlinarith [w371369 X P S]
    top := w180739 g hw (w599326.trans pow)
    w389415 := w280611 g hw (w599326.trans pow)
    w905240 := w000602 g hw (w599326.trans pow)
    move := w540678 g hw u (w643909.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact w609708 g hw u (w643909.trans pow) hU x hT hY d a ha

end w439130.w906888
