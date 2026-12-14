module

public import P.M95856
public import P.M09036
public import P.M18843
public import P.M68071
public import P.M37323
public import P.M88122
public import P.M07387

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w010136
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w225862 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r q : ℕ) [NeZero q] (t : ℝ) (X : w131897 → w778835 E.w.D q), 1 ≤ m → (r : ℝ) ≤ E.Z → 0 ≤ t →
      t ≤ E.g.β * E.Z → E.w450967 m r q → w369767 X →
      E.S.w907786 (E.S.v885041 (t.toNNReal • w851296 E.w.W (E.v163401 r X))) = 0 ∧
        dist (E.S.v885041 (t.toNNReal • w851296 E.w.W (E.v163401 r X))) v887503.o ≤ E.A * E.Z ^ 2 := by
  refine ⟨0, fun E _ m r q _ t X _ hr ht w959106 _ hX => ⟨(E.S.v485645.w453492 _ 0).2.1, ?_⟩⟩
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have w512847 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have hloc : Loc (E.v163401 r X) := hX.1.w966344 fun ω ω' h => by
    simp only [w541013.v163401, v690086.w178017.w623945, h]
  have hH : H (E.v163401 r X) ≤ Real.log (Fintype.card (w778835 E.w.D (E.P ^ r))) :=
    w357961.w075803.w110713.w093035 hloc
  have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
  have hcard : (Fintype.card (w778835 E.w.D (E.P ^ r)) : ℝ) = ((E.P : ℝ) ^ Fintype.card E.w.D) ^ r := by
    rw [show Fintype.card (w778835 E.w.D (E.P ^ r)) = (E.P ^ r) ^ Fintype.card E.w.D by
      simp [w778835, Fintype.card_fun, ZMod.card]]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  have w985095 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
    Real.log_le_log (pow_pos hP _) E.pow_le
  have w683104 : 0 ≤ Real.log E.Z := Real.log_nonneg w512847
  have w672429 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w463900 : Real.log (Fintype.card (w778835 E.w.D (E.P ^ r))) ≤ E.Z ^ 2 := by
    rw [hcard, Real.log_pow]
    calc (r : ℝ) * Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ E.Z * Real.log E.Z :=
          mul_le_mul hr w985095 (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast E.p.1.P.prop.one_lt.le)))
            (by linarith)
      _ ≤ E.Z * E.Z := mul_le_mul_of_nonneg_left w672429 (by linarith)
      _ = E.Z ^ 2 := by ring
  have h1 : w225675 (w851296 E.w.W (E.v163401 r X)) ^ 2 ≤ E.Z ^ 2 := by
    rw [w761826 hloc]
    exact hH.trans w463900
  have h0 := w603083 (w851296 E.w.W (E.v163401 r X))
  have hn : w225675 (w851296 E.w.W (E.v163401 r X)) ≤ E.Z := by nlinarith
  have hc' : w225675 (w851296 E.w.W (E.v163401 r X)).w219048 ≤ w225675 (w851296 E.w.W (E.v163401 r X)) := by
    have h2 := w560912.w643623 (by rw [w322504.w948958]; exact E.w.W.mass) (w851296 E.w.W (E.v163401 r X))
    have h3 := w603083 (w851296 E.w.W (E.v163401 r X)).w219048
    nlinarith [sq_nonneg (w851296 E.w.W (E.v163401 r X)).v463997]
  have htA : t ≤ (E.A : ℝ) := by
    simp only [w541013.A, Real.coe_toNNReal']
    exact w959106.trans (le_max_left _ _)
  calc dist (E.S.v885041 (t.toNNReal • w851296 E.w.W (E.v163401 r X))) v887503.o
        = w225675 (t.toNNReal • w851296 E.w.W (E.v163401 r X)).w219048 := E.S.v485645.w128974 _
    _ = t * w225675 (w851296 E.w.W (E.v163401 r X)).w219048 := by rw [w560912.w500733, w889675, Real.coe_toNNReal _ ht]
    _ ≤ t * E.Z ^ 2 := mul_le_mul_of_nonneg_left (hc'.trans (hn.trans (by nlinarith))) ht
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_right htA (by positivity)

end w920300.w541013.w010136

end
