import P.M57609
import P.M17319
import P.M79861
import P.M07586
import P.M60539
import P.M53795

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504 w357961.v747052 w357961.w560388.w779380

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : w322504.{0} (w646443 p)} {κ : ℝ}

private theorem w504714 (X : w207321 p Ω j κ) {E F : Set (v080436 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.w872841 hE hF h.eventuallyLE

private theorem w910426 (X : w207321 p Ω j κ) (P : w478944) {E F : Set (v080436 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.w682062 ⊆ F) : X.v159054 P (X.C.cell E) ≤ X.v159054 P (X.C.cell F) := by
  have hM : MeasurableSet (P.w178482 : Set (v080436 B)) := P.w352401
  have hK := hM.diff P.w041753
  rw [w769042.w448424, w207321.M, w207321.v436134, ← X.C.w391559 _ _ hE hM,
    ← X.C.w391559 _ _ hF hM, ← X.C.w816944 _ _ (hF.inter hM) hK]
  refine w504714 X (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.w682062
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w664264 [Finite B] (P : w478944) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet {ω : v080436 B | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β} := by
  have m : Measurable (w207321.v616128 (p := p) P D : v080436 B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w813108 (P : w478944) (D : ℕ) {ω : v080436 B} (hω : ω ∈ P.w682062) :
    ∃ h : B → ℕ, ∀ β, w207321.v616128 (p := p) P D ω β = h β := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  refine ⟨fun β => (w207321.v616128 (p := p) P D ω β).toNat, fun β => ?_⟩
  have w573381 := hω.1 β
  have hx := hω.2 β
  simp only [w340883] at w573381
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [w573381.2, hx.1]) hq)
  simp only [w207321.v616128]
  omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w096609 (P : w478944) (D : ℕ) {ω : v080436 B} {β : B} {h : ℕ}
    (e : w207321.v616128 (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [w207321.v616128, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', w478944.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D), Int.floor_le ((ω β).1 * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem w945052 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ w560388.w779380.w726233 p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (w560388.w779380.w726233 p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β =
      d β + c * (p : ℝ) ^ j β := by
    rw [w560388.w779380.w726233, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem w716743 (P : w478944) {D s : ℕ} (hs : s ≤ p ^ D) {ω : v080436 B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : w207321.v616128 (p := p) P D ω β = h)
    (l : h * p ^ j β ≤ d β + s ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - w560388.w779380.w726233 p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have low : (h : ℝ) ≤ w560388.w779380.w726233 p j D d β * (p : ℝ) ^ D + s :=
    w945052 D (l.1.trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
  have high : w560388.w779380.w726233 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : w560388.w779380.w726233 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [w560388.w779380.w726233, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (w096609 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;>
    nlinarith [this.1, this.2]

namespace w569137
variable {M : w322504.{0} (w646443 p)} {c s : ℕ} {w : v501792 M j c} {η : ℝ} (g : w569137 w s η)

omit [Fintype B] in
private theorem v327209 : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem v693254 : g.lift ⊥ = ⊥ :=
  w694147.w974805 (L := g.N.Sub Unit) (((g.length ⊥).2).trans_eq (by rw [w629957, mul_zero]))
end w569137

private theorem w315908 (X : w207321 p Ω j κ) (P : w478944) (S : Ω.Sub Unit) : w553964 (X.v159054 P S) ≤ 1 := by
  have top : w553964 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.w600719, ← w230914, X.C.w950659 _ .univ, X.law, probReal_univ]
  have h₁ : w553964 (S ⊓ X.M P) ≤ w553964 (⊤ : Ω.Sub Unit) := w367611.monotone le_top
  have h₂ : 0 ≤ w553964 (S ⊓ X.v436134 P) := ENNReal.toReal_nonneg
  rw [w769042.w785871]
  linarith

private theorem w210708 (T : Finset B) (ω : v080436 B) : v957874 (w344779 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [v957874, w344779, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Module
variable {X : w207321 p Ω j κ} {P : w478944} {D c s : ℕ} {η : ℝ} {w : v501792 (X.w427199 P) j (c + 1)}
  (g : w569137 w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.v121055 H = X.v159054 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem w073283 [Finite B] (d : B → ℕ) :
    MeasurableSet (P.w682062 ∩ {ω : v080436 B | ∀ β, |P.y ω β - w560388.w779380.w726233 p j D d β| ≤ 2}) := by
  have := Fintype.ofFinite B
  refine P.w041753.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.w880542).sub_const _).abs
      measurable_const

include hw

private theorem w820530 {H : Set (B → ℕ)} {F : Set (v080436 B)} (hF : MeasurableSet F)
    (h : {ω | ∃ h ∈ H, ∀ β, w207321.v616128 (p := p) P D ω β = h β} ∩ P.w682062 ⊆ F) :
    w.G.v121055 H ≤ X.v159054 P (X.C.cell F) :=
  (hw H).trans_le (w910426 X P (w664264 P D H) hF h)

private theorem w007411 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.v121055 {d} ≤
      g.lift (X.v159054 P (X.C.cell
        (P.w682062 ∩ {ω | ∀ β, |P.y ω β - w560388.w779380.w726233 p j D d β| ≤ 2}))) := by
  refine (g.le_lift d).trans (g.v327209 (w820530 hw (w073283 d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => w716743 P hs (e β) (hh β)⟩

private theorem w711544 (hs : s ≤ p ^ D) (E : Set (v080436 B)) (hE : MeasurableSet E) :
    g.lift (X.v159054 P (X.C.cell E)) ≤
      g.a.G.v121055 {d | ∃ ω ∈ E ∩ P.w682062, ∀ β, |P.y ω β - w560388.w779380.w726233 p j D d β| ≤ 2} := by
  have cover : X.v159054 P (X.C.cell E) ≤
      w.G.v121055 {h | ∃ ω ∈ E ∩ P.w682062, ∀ β, w207321.v616128 (p := p) P D ω β = h β} := by
    rw [hw]
    refine w910426 X P hE (w664264 P D _) fun ω hω => ?_
    obtain ⟨h, e⟩ := w813108 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.v327209 cover).trans ((g.lift_le _).trans (g.a.G.w020777 ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => w716743 P hs (e β) (hd β)⟩

private theorem w804398 (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    w560388.w779380.w726233 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.w682062 ∩ {ω : v080436 B | ∀ β, |P.y ω β - w560388.w779380.w726233 p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, w305471⟩ => ?_
    have h₁ := (abs_le.1 (w305471 β)).1
    have h₂ := (hω.1 β).1
    simp only [w478944.y, w340883] at h₁ h₂
    linarith [(hω.2 β).2]
  have := w007411 g hw hs d
  rw [empty, X.C.w476128, w207321.v159054, w441530, w569137.v693254, le_bot_iff, w420888.v121055,
    w420888.w861796, w904066.w924329] at this
  exact hd this

private theorem w765553 (u : w592318 X D c) (hs : s + 1 ≤ p ^ D) (hc : c ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.v159054 P S).v945542 (w.U ξ).1 = X.v159054 P (S.v945542 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - w560388.w779380.w726233 p j D d β)) :
    (g.a.G.v121055 {d}).v945542 (w165243 g.a.T (w560388.w846893.w664217 p (w646443 p) z)) ≤
      g.lift (X.v159054 P (X.Y z (w344779 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hs' : (s : ℝ) + 1 ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have hc' : (c : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (w344779 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [w344779], X.w536150, ← X.C.w600719]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [w210708] using ha)
    rw [this, w207321.v159054, w706484, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.w178482 : Set (v080436 B)) := P.w352401
  have hL : MeasurableSet {ω : v080436 B | a + c / (p : ℝ) ^ D ≤ v957874 (w344779 T) 0 ω} :=
    measurableSet_le measurable_const (w261979 _ _)
  have cover : w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β + s} ≤
      X.v159054 P (X.M P ⊓ X.Y 0 (w344779 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (w344779 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.w178482 ∩ {ω | a + c / (p : ℝ) ^ D ≤ v957874 (w344779 T) 0 ω}) := by
      rw [X.w536150]
      exact (X.C.w391559 _ _ hM hL).symm
    rw [cut]
    refine w820530 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - w560388.w779380.w726233 p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (w096609 P D (e β))).2
      have h₂ : (h β : ℝ) ≤ w560388.w779380.w726233 p j D d β * (p : ℝ) ^ D + s :=
        w945052 D ((hh β).trans (Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
      have h₃ : P.y ω β ≤ w560388.w779380.w726233 p j D d β + 1 :=
        le_of_mul_le_mul_right (by nlinarith) hq
      simp only [w478944.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 hc'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, w210708]
    linarith
  refine (g.move _ d).trans (g.v327209 ((w904066.w316784 _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (w991543 _ Unit).mono
    ((w904066.w316784 _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Module

theorem w825460 : w467843 := by
  intro w247121 trace p _ B _ _ j Ω κ X P c η hη
  obtain ⟨s, hs⟩ := w247121 p B j (c + 1) η hη
  filter_upwards [eventually_ge_atTop (s + c + 1)] with D hD u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hs1 : s + 1 ≤ p ^ D := by omega
  have hs0 : s ≤ p ^ D := by omega
  have hc : c ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := w180387 u P
  obtain ⟨g⟩ := hs _ w
  have w582376 := trace p B j Ω κ X P D w.G hw
  exact ⟨{
    N := g.N
    a := g.a
    L := {
      lift S := g.lift (X.v159054 P S)
      mono := g.v327209.comp (w991543 (X.w598573 P) Unit).mono
      lift_inf S S' h := by
        rw [← g.lift_inf, w207321.v159054, w965844 _ ((Sub.w972527 _).trans_le h)]
      w895121 S := congrArg g.lift (w769042.w354963 _ S)
      length S := by
        rw [← w769042.w785871 (X.w598573 P)]
        have h₁ := g.length (X.v159054 P S)
        have h₂ := w315908 X P S
        have h₃ : 0 ≤ w553964 (X.v159054 P S) := ENNReal.toReal_nonneg
        constructor <;> nlinarith
      w582376 S hS := g.w582376 _ (w582376 S hS)
      top := w804398 g hw hs0
      le_lift := w007411 g hw hs0
      lift_le := w711544 g hw hs0 }
    move := w765553 g hw u hs1 hc hU }⟩

end w439130.w873140
