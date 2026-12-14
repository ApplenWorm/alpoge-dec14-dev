module

public import P.M19597
public import P.M44720

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w000164
open w903466 v767560
variable {K : Type} [Field K] {G : Type} [Group G]

private theorem w050373 {M : w322504.{0} K} {y u : ℕ → M.F} {v : M.F} {B : ℝ}
    (hy : ∀ n, w225675 (y n) ≤ B) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => w530770 (y n) (u n) - w530770 (y n) v) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul B)
  have h₁ := w097848 (y n) 0 (u n) v
  have h₂ := w097848 (y n) 0 v (u n)
  have hm := mul_le_mul_of_nonneg_right (show dist (y n) 0 ≤ B from hy n)
    (dist_nonneg (x := u n) (y := v))
  simp only [w468558, dist_comm v] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

section w510657
variable {M : w322504.{0} K} {b b' : M.F} {c : ℕ → w904492.v174840 M}
  (hc : ∀ n, w195637 b b' (n + 1) (c n))
include hc
theorem w466886 :
    Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have w609506 := tendsto_natCast_atTop_atTop (R := ℝ≥0).comp (tendsto_add_atTop_nat 1)
  have lim := (tendsto_const_nhds (x := √M.v296260)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1)) |>.add
    ((tendsto_const_nhds (x := b)).dist ((w560912.w805022 b).comp w609506))
  rw [dist_self, add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).v591684 n.succ_ne_zero) lim
theorem w497803 (h : w560912.w880964 b b') (x : M.F) :
    Tendsto (fun n => w530770 ((c n).w954380.w392085 x) b) atTop (𝓝 (w530770 x b)) ∧
      Tendsto (fun n => w530770 ((c n).w954380.w392085 x) b') atTop (𝓝 (-w530770 x b)) := by
  have hw := tendsto_iff_dist_tendsto_zero.2 (w466886 hc)
  have hw' : Tendsto (fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z') atTop (𝓝 b') :=
    tendsto_iff_dist_tendsto_zero.2 ((w466886 hc).congr fun n => ((hc n).dist_le' h).symm)
  have w236842 n : w225675 ((c n).w954380.w392085 x) ≤ w225675 x := ((c n).w954380.w785356 x).le
  have sum n := ((c n).w224517.w584887 _).1 (w379489 (c n) x)
  have w305471 := (w050373 (y := fun _ => x) (fun _ => le_rfl) hw).add_const (w530770 x b)
  simp only [sub_add_cancel, zero_add] at w305471
  have l₁ := w305471.sub (w050373 w236842 hw)
  have l₂ := w305471.neg.sub (w050373 w236842 hw')
  rw [sub_zero] at l₁ l₂
  refine ⟨l₁.congr fun n => ?_, l₂.congr fun n => ?_⟩ <;>
    simp only [w659468, eq_neg_of_add_eq_zero_right (sum n), (c n).w693109] <;> ring
theorem w540916 (h : w560912.w880964 b b') {N : w322504.{0} K} {g : w322504.w976979 M N} {V' : N.F}
    (hg : w322504.w344565 g b V') (n : ℕ) (x y : M.F) :
    dist (g.w392085 x) (g.w392085 y) ≤ dist ((c n).w954380.w392085 x) ((c n).w954380.w392085 y) := by
  have w224517 := w049863 g h (by rw [w044525, hg.w360990, w044525])
  have w118672 z : g.w392085 ((c n).w954380.w392085 z) = g.w392085 z := (hc n).w593536 n.succ_ne_zero g w224517
    (hg.w360990 z).le (w740594 hg.w224517 w224517 (hg.w990904 b') ▸ hg.w990904 z)
  simpa [w118672] using g.w178083.dist_le_mul ((c n).w954380.w392085 x) ((c n).w954380.w392085 y)

end w510657

theorem w402005 {M N P : w322504.{0} K} {g : w322504.w976979 M N} {D : w322504.w976979 M P}
    {V : M.F} {V' : N.F} {W : P.F} (hg : w322504.w344565 g V V') (w224517 : w560912.w880964 (D.w392085 V) W)
    (w990904 : ∀ x, w560912.w746031 (D.w392085 V) W (D.w392085 x)) (w360990 : ∀ x, w530770 (D.w392085 x) (D.w392085 V) = w530770 x V)
    (le : ∀ x y, dist (g.w392085 x) (g.w392085 y) ≤ dist (D.w392085 x) (D.w392085 y)) :
    w322504.w344565 D V W := by
  have shift (t : ℝ≥0) z : D.w392085 (z ⊞₂ t • V) = D.w392085 z ⊞₂ t • D.w392085 V := by
    rw [D.w939713, D.w547964]
    rw [D.w547964, w659468, w659468, w360990]
  have ge x y : dist (D.w392085 x) (D.w392085 y) ≤ dist (g.w392085 x) (g.w392085 y) := by
    refine hg.w675766 x y ▸ le_ciInf fun t => ?_
    rw [← (w224517.smul t).w933315 (w224517.w305559 (w990904 x) t) (w224517.w305559 (w990904 y) t),
      ← shift, ← shift]
    simpa using D.w178083.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)
  exact ⟨w224517, w990904, w360990, fun x y => le_antisymm (ge x y) (le x y) ▸ hg.dist_eq x y⟩
theorem w690321 (S : w456370 K G) (b b' : S.src.M.F) (h : w560912.w880964 (S.d.w392085 b) (S.d.w392085 b'))
    (hb : ∀ g, S.src.a.w392085 g b = b) (hb' : ∀ g, S.src.a.w392085 g b' = b') :
    ∃ (T : w456370 K G) (E : Ext S T) (c : w202324 S.src.a T.src.a),
      w322504.w344565 c.tow976979 b (E.i.w392085 b') ∧ (∀ x, w560912.w746031 b b' x → c.w392085 x = E.i.w392085 x) ∧
      ∀ x, w530770 (S.d.w392085 x) (S.d.w392085 b) ≤ w530770 x b → w560912.w746031 (S.d.w392085 b) (S.d.w392085 b') (S.d.w392085 x) →
        T.d.w392085 (c.w392085 x) = E.i'.w392085 (S.d.w392085 x) := by
  have w825371 := w350751 S.d.tow976979 h
  choose c hc using fun n : ℕ => w362411 w825371 n.succ_ne_zero
  have w053006 := (hyperfilter_le_cofinite (α := ℕ)).trans Nat.cofinite_eq_atTop.le
  obtain ⟨T, ⟨E⟩⟩ := w196043 (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.v296260 = 1 := fun _ => S.src.one
  obtain ⟨D, hgr, w107372⟩ := E.U.w209083 one Set.univ univ_mem fun n _ => (c n).w954380
  have lim x := w107372 x _ fun _ _ => rfl
  have w403448 x (hx : w560912.w746031 b b' x) : D.w392085 x = E.i.w392085 x := by
    rw [(lim x).2, E.w555642]
    exact congrArg _ (funext fun n => w995140 (c n) ((hc n).w990904 x hx))
  have w244182 := w403448 b w825371.w472739
  have w486177 x : w530770 (D.w392085 x) (E.i.w392085 b) = w530770 x b ∧ w530770 (D.w392085 x) (E.i.w392085 b') = -w530770 x b := by
    have l := w497803 hc w825371 x
    refine ⟨tendsto_nhds_unique ?_ (l.1.mono_left w053006),
      tendsto_nhds_unique ?_ (l.2.mono_left w053006)⟩ <;>
      rw [(lim x).2, E.w555642] <;> exact E.U.w826453 one (lim x).1 (v970510.const _)
  obtain ⟨N, g, V', hg⟩ := w322504.w528901 S.src.M b
  have w224517 : w560912.w880964 (D.w392085 b) (E.i.w392085 b') := w244182 ▸ (w253856 _ _).2 w825371
  refine ⟨T, E.toExt, ⟨D, fun g ι _ A => ?_⟩,
    w402005 hg w224517 (fun x => (w224517.w584887 _).2 ?_) (fun x => w244182 ▸ (w486177 x).1)
      (fun x y => ?_), w403448, fun x hip hk => ?_⟩
  · rw [hgr ι _ _ fun _ _ => rfl, hgr ι A _ fun _ _ => rfl, E.act]
    refine congrArg _ (funext fun n => ?_)
    have fix := (hc n).v144756 w825371 _ g (hb g) (hb' g)
    exact w643814 _ _ g fix.1 fix.2 ι A
  · rw [w244182, (w486177 x).1, (w486177 x).2, add_neg_cancel]
  · rw [(lim x).2, (lim y).2]
    exact ge_of_tendsto (E.U.w844922 one (lim x).1 (lim y).1)
      (.of_forall fun n => w540916 hc w825371 hg n x y)
  · show T.d.w392085 (D.w392085 x) = _
    rw [(lim x).2, E.w370537 (lim x).1, E.w153684]
    exact congrArg _ (funext fun n => (hc n).w593536 n.succ_ne_zero S.d.tow976979 h hip hk)
theorem w630060 (O : v011500 K G) (V : O.M.F) (hV : ∀ g, O.a.w392085 g V = V) :
    ∃ (O' : v011500 K G) (c : w202324 O.a O'.a) (V' : O'.M.F),
      w322504.w344565 c.tow976979 V V' ∧ ∀ g, O'.a.w392085 g V' = V' := by
  obtain ⟨N, d, V', a', w779923, w163620, fix, -⟩ := w322504.w066405 O.M V ⟨O.a.tow696799, O.a.w553964⟩ hV
  exact ⟨⟨N, ⟨a'.tow696799, a'.w553964⟩, (w794493 d).trans O.one⟩, ⟨d, w163620⟩, V', w779923, fix⟩

end w357961.w080701.w000164
