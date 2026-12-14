module

public import P.M58192
public import P.M61650
public import P.M42479
public import P.M37888
public import P.M32419
public import P.M26091

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177

theorem w545972 (E : w541013 L) (hc : 1 ≤ E.w229224) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ≤ E.sc.τ / 8 := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w665466 : E.g.β⁻¹ ≤ E.sc.τ := E.w654594.1.1.2
  have w874779 : E.sc.T ^ E.w229224 ≤ E.g.β := E.w654594.1.2.2.2.1
  have w691213 : (E.g.β * E.sc.T) ^ E.w229224 ≤ E.sc.lo := E.w654594.1.2.2.2.2.1
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) w874779
  have w813904 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) w691213
  have w053036 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.w512968
    unfold w541013.Υ
    push_cast
    exact this
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 5 ^ Fintype.card E.w.D := Nat.lt_pow_self (by norm_num)
    have h2 : (5 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast E.w982104) _
    have h3 : (Fintype.card E.w.D : ℝ) < 5 ^ Fintype.card E.w.D := by exact_mod_cast h1
    linarith [E.pow_le]
  have w814361 : 0 < E.g.β := by linarith
  have w551961 : 0 ≤ E.sc.τ := le_trans (inv_pos.2 w814361).le w665466
  have hlo : 0 < E.sc.lo := by nlinarith
  have w371036 : (0 : ℝ) < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) w053036
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * (E.Υ : ℝ) :=
    mul_le_mul w665466 (le_trans (pow_le_pow_left₀ (by positivity) w813904 2) w053036) (by positivity) w551961
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = (E.g.β⁻¹ * E.g.β) * E.g.β * E.sc.T ^ 2 := by ring
  rw [inv_mul_cancel₀ w814361.ne', one_mul] at h2
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) w195375
  rw [div_le_div_iff₀ w371036 (by norm_num)]
  nlinarith

theorem w409670 (E : w541013 L) {q q' : ℕ} (X : w131897 → w778835 E.w.D q) (Y : w131897 → w778835 E.w.D q') :
    w042137 X Y = E.w.w425505 1 X ((fun y => -w136914 (E.w.v072991 1) y) ∘ Y) := by
  funext o j
  show X o j - (((Y o j).val : ℕ) : ZMod q) =
    X o j + (((E.w.v072991 1).repr (-w136914 (E.w.v072991 1) (Y o)) j : ℤ) : ZMod q)
  rw [map_neg, Finsupp.neg_apply, E.w.w432699 1]
  push_cast
  ring

theorem w065714 (E : w541013 L) {q : ℕ} [NeZero q] (y : w778835 E.w.D q) :
    w154501 (E.w.v072991 1) (-w136914 (E.w.v072991 1) y) ≤ q := by
  unfold w154501
  refine Finset.sup_le fun j _ => ?_
  rw [map_neg, Finsupp.neg_apply, E.w.w432699 1, Int.natAbs_neg, Int.natAbs_natCast]
  exact (ZMod.val_lt _).le

theorem w262944 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, w131897 → w778835 D (q i)} {Y : ∀ i, w131897 → w778835 D (q' i)}
    (h : w369767 (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) (i : ι) : w369767 (v908891 (X i) (Y i)) := by
  obtain ⟨hX, hY, hXY⟩ := w250976.1 (show w369767 (v908891 (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
  exact w250976.2 ⟨(w834876.1 hX).1 i, (w834876.1 hY).1 i,
    hXY.mono (fun ω ω' e => congrFun e i) (fun ω ω' e => congrFun e i)⟩

theorem w490333 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, w131897 → w778835 D (q i)} {Y : ∀ i, w131897 → w778835 D (q' i)}
    (h : w369767 (fun ω => ((fun i => X i ω), (fun i => Y i ω)))) :
    w369767 (v908891 (fun ω i => w042137 (X i) (Y i) ω) (fun ω i => Y i ω)) := by
  have h' := w369767.w153800 (show w369767 (v908891 (fun ω i => X i ω) (fun ω i => Y i ω)) from h)
    (fun y i j => -(((y i j).val : ℕ) : ZMod (q i)))
  have e : (fun ω i => w042137 (X i) (Y i) ω) =
      fun ω => (fun i => X i ω) + (fun y i j => -(((y i j).val : ℕ) : ZMod (q i))) (fun i => Y i ω) := by
    funext ω i j
    simp only [w042137, Pi.add_apply, sub_eq_add_neg]
  rw [e]
  exact h'

end w621177

end w920300.w541013

end
