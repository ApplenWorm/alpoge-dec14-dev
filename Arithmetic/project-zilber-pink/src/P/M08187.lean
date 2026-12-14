module
public import P.M25131
public import P.M24021
public import P.M49982
public import P.M73990
public import P.M68618
import P.M88122
import P.M65838
import P.M00188
import P.M26905
import P.M09622
import P.M52114
import P.M14974
import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace w126253
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w136977 (h : Ext L) : v296260 (h.W.M.Sub Unit) = 1 := by
  rw [w322504.w948958]; exact h.W.mass

theorem w386240 (h : Ext L) (p : v921748 L) : 0 ≤ h.w866283 p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

def w079723 (h : v166225 L) : h.v001272 := ⟨∅, fun _ => v887503.o, fun p => (h.v485645 p).w464316⟩

theorem w425228 (h : v166225 L) (y : h.W.M.F) : h.w664959 (w079723 h) y = h.v319926 y := by
  simp [v166225.w664959, w079723]

theorem w106740 (h : v166225 L) (p : v921748 L) (y y' : h.W.M.F) (n : (h.v485645 p).T.tow738040.X)
    (hn : (h.v485645 p).w907786 n = 0) :
    |(h.v485645 p).b y n - (h.v485645 p).b y' n| ≤ dist y y' * dist n v887503.o := by
  have key := ((h.v485645 p).w453492 y y').2.2.2.2 n v887503.o hn (h.v485645 p).w464316
  simp only [(h.v485645 p).w206923, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (w560912.w473092 (w136977 h.toExt) y y') dist_nonneg)

theorem w312504 (h : v166225 L) (ν : h.v001272) (y y' : h.W.M.F) (K : ℝ) (hK : h.v319926 y' ≤ h.v319926 y + K) :
    h.w664959 ν y' ≤ h.w664959 ν y + K + dist y' y * h.w606687 ν := by
  unfold v166225.w664959 v166225.w606687
  have key : ∑ p ∈ ν.supp, h.w866283 p * (h.v485645 p).b y (ν.n p) -
      ∑ p ∈ ν.supp, h.w866283 p * (h.v485645 p).b y' (ν.n p) ≤
      dist y' y * ∑ p ∈ ν.supp, h.w866283 p * dist (ν.n p) v887503.o := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hb := w106740 h p y y' (ν.n p) (ν.w907786 p)
    rw [dist_comm y y'] at hb
    have hw := w386240 h.toExt p
    calc h.w866283 p * (h.v485645 p).b y (ν.n p) - h.w866283 p * (h.v485645 p).b y' (ν.n p)
        = h.w866283 p * ((h.v485645 p).b y (ν.n p) - (h.v485645 p).b y' (ν.n p)) := by ring
      _ ≤ h.w866283 p * (dist y' y * dist (ν.n p) v887503.o) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hw
      _ = dist y' y * (h.w866283 p * dist (ν.n p) v887503.o) := by ring
  linarith

theorem w467228 {h : Ext L} {K K' : Finset v642603} {x : h.W.M.F} (hK : K ⊆ K') (hx : w964890 K x) :
    w964890 K' x :=
  fun g I' hg hd => hx g I' hg (hd.mono_left hK)

theorem w216893 {h : Ext L} {K : Finset v642603} {x : h.W.M.F} (hx : w964890 K x) : w964890 K x.w219048 := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [w058570.v050755] at e ⊢
  simp only [w560912.w219048, w058570.w136304, w058570.w882102, e]

theorem w790042 {h : Ext L} {K K' : Finset v642603} {x x' : h.W.M.F} (hx : w964890 K x) (hx' : w964890 K' x') :
    w964890 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := w467228 Finset.subset_union_left hx g I' hg hd
  have e' := w467228 Finset.subset_union_right hx' g I' hg hd
  rw [w058570.v050755] at e e' ⊢
  rw [w058570.w648701, e, e']

theorem w815648 (h : Ext L) (y : h.W.M.F) : w225675 (w962033 y) ≤ w225675 y := by
  obtain ⟨hN, w754174, -⟩ := h.w212095 y
  have hip := (h.w999140 (h.v708981 y)).1 hN _ (h.w021369 y y 0 1).1
  have hsq := w909958 (h.v708981 y) (w962033 y)
  rw [← w754174, hip] at hsq
  nlinarith [w603083 (w962033 y), w603083 y, sq_nonneg (w225675 (h.v708981 y))]

theorem w756133 (h : Ext L) (u u' : h.W.M.F) : w225675 (w962033 u) ≤ w225675 (w962033 u') + dist u u' :=
  w849039.w188791 u u'

end w126253

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w694772 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w779896 w809109 := by
  classical
  obtain ⟨c0, hc0⟩ := h.toExt.w024039
  obtain ⟨w010438, w536415⟩ := h.w631431
  have hd : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have e := Module.finrank_pos (R := ℚ) (M := L)
    rw [Module.finrank_eq_card_basis h.b] at e
    exact_mod_cast e
  set w119529 : ℝ := 8 * (Fintype.card h.D : ℝ) ^ 2 with w656227
  have w714929 : 8 ≤ w119529 := by nlinarith
  set w277002 := max w010438 0 with w590289
  have w055743 : 0 ≤ w277002 := le_max_right _ _
  have hB0 : h.w292158 w277002 := w536415 w277002 (le_max_left _ _)
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := 1 + Real.log (8 * (w119529 + 1)) / Real.log 2 with w357003
  have w179243 : 0 ≤ Real.log (8 * (w119529 + 1)) := Real.log_nonneg (by nlinarith)
  have hM : 0 ≤ M := by positivity
  set K : ℝ := w277002 * (w119529 + 1) * M + |c0| / Real.log 2 with w423438
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * w119529 + 3 + K, fun w809109 w916902 => ?_⟩
  intro y R B δ I I₀ hy hI hR hδ hδ1
  clear_value w119529 w277002 M K
  have hm := w126253.w136977 h.toExt
  have w221876 : 0 ≤ R := by linarith
  set w010263 := w225675 (w962033 y) with w790531
  have w532818 : 0 ≤ w010263 := w603083 _
  have w965683 : w010263 ≤ R :=
    (w126253.w815648 h.toExt y).trans (w936444.w152656 hm w221876 hy.range)
  obtain ⟨φ, J, w195420, w584886, w176813, w632629, w078812, hN, w208071⟩ := hc0 y I₀ hy.mean
  rw [← w790531] at w078812 w208071
  set ε := δ / 8 with w262948
  have hε : 0 < ε := by positivity
  set w588463 := w119529 * R + 2 * ε with w504923
  obtain ⟨yr, w725665, w033944, w328223, w696574, w519934⟩ :=
    w357822.w187404 h.toExt (R' := w588463) hε hy.fin hy.range (by nlinarith) hI
  obtain ⟨w101846, w638316, w741651, w112619, w323038, w197222⟩ :=
    w357822.w187404 h.toExt (R' := w588463) hε w195420 w078812 (by nlinarith) w176813
  have w775452 : ε ≤ w588463 := by nlinarith
  clear_value w010263 ε w588463
  have w046396 := hB0 yr w101846 ε w588463 hε w775452 w725665 w638316 w033944 w741651 (w126253.w079723 h) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero, w126253.w425228] at w046396
  set z := yr ⊞₂ w101846 with w080598
  have w191572 : h.w152852 z := h.w939227 w725665 w638316
  have w484762 : w032032 z (2 * w588463) := w032032.w984114 ⟨w033944.2.1, w033944.2.2⟩ ⟨w741651.2.1, w741651.2.2⟩
  have w508645 : |yr.v463997| ≤ 2 * ε := by
    have e := w560912.w869930 hm yr y
    rw [hy.mean, sub_zero] at e
    linarith
  have w099521 : |w101846.v463997| ≤ 2 * ε := by
    have e := w560912.w869930 hm w101846 φ
    rw [w584886, sub_zero] at e
    linarith
  have w172296 : |z.v463997| ≤ 4 * ε := by
    rw [w080598, w560912.w115079]
    have := abs_add_le yr.v463997 w101846.v463997
    linarith
  have hr := Ext.IsRat.w219048 (h := h.toExt) w191572 w484762
  set x := y ⊞₂ φ with w099048
  have hxm : x.v463997 = 0 := by rw [w099048, w560912.w115079, hy.mean, w584886, add_zero]
  have w441784 : dist z x ≤ 4 * ε := by
    have := w933315 yr w101846 y φ
    linarith
  have w208548 : dist z.w219048 x ≤ 4 * ε := ((w080701.w473092 hm z hxm).1).trans w441784
  have w487160 : w225675 φ ≤ w119529 * w010263 := w936444.w152656 hm (by positivity) w078812
  have w435410 : dist x y = w225675 φ := by rw [dist_comm]; exact w809199 y φ
  have hdist : dist z.w219048 y ≤ w119529 * w010263 + 4 * ε := by
    have := dist_triangle z.w219048 x y
    linarith
  have w853363 : w962033 x = 0 := (w080701.w999140 x).1 hN
  have w211003 : w225675 (w962033 z.w219048) ≤ 4 * ε := by
    have := w126253.w756133 h.toExt z.w219048 x
    rw [w853363, w986523] at this
    linarith
  set Λ := Real.log (2 * R / δ) with w629838
  have hΛ : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have w437587 : 0 ≤ Λ := w203211.le.trans hΛ
  clear_value Λ
  have w619698 : 2 * ε ≤ R := by rw [w262948]; linarith
  have w991013 : w588463 ≤ (w119529 + 1) * R := by rw [w504923]; linarith
  have w480541 : 0 < w588463 := hε.trans_le w775452
  have w831488 : Real.log (2 * w588463 / ε) ≤ Real.log (8 * (w119529 + 1)) + Λ := by
    rw [w629838, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    calc 2 * w588463 / ε = 16 * w588463 / δ := by rw [w262948]; field_simp; ring
      _ ≤ 16 * ((w119529 + 1) * R) / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
      _ = 8 * (w119529 + 1) * (2 * R / δ) := by    ring
  have hL2 : Real.log (8 * (w119529 + 1)) ≤ Real.log (8 * (w119529 + 1)) / Real.log 2 * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ w203211]
    exact mul_le_mul_of_nonneg_left hΛ w179243
  have hL : Real.log (2 * w588463 / ε) ≤ M * Λ := by
    calc Real.log (2 * w588463 / ε) ≤ Real.log (8 * (w119529 + 1)) + Λ := w831488
      _ ≤ Real.log (8 * (w119529 + 1)) / Real.log 2 * Λ + Λ := by linarith
      _ = M * Λ := by rw [w357003]; ring
  have w262360 : 0 ≤ Real.log (2 * w588463 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have w832533 : 0 ≤ w119529 + 1 := by linarith only [w714929]
  have w061219 : w277002 * w588463 * Real.log (2 * w588463 / ε) ≤ w277002 * (w119529 + 1) * M * (R * Λ) := by
    calc w277002 * w588463 * Real.log (2 * w588463 / ε) ≤ w277002 * ((w119529 + 1) * R) * (M * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left w991013 w055743) hL w262360 (mul_nonneg w055743 (mul_nonneg w832533 w221876))
      _ = w277002 * (w119529 + 1) * M * (R * Λ) := by ring
  have w117830 : h.v319926 w101846 ≤ |c0| / Real.log 2 * (R * Λ) := by
    have h1 : c0 * w010263 ≤ |c0| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) w532818).trans (mul_le_mul_of_nonneg_left w965683 (abs_nonneg _))
    have h2 : |c0| * R ≤ |c0| / Real.log 2 * (R * Λ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ w203211]
      have e := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (abs_nonneg c0) w221876)
      have e' : |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e
      calc |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e'
        _ = |c0| * (R * Λ) := by ring
    linarith only [h1, h2, w323038, w208071]
  have w597517 : 0 ≤ R * Λ := mul_nonneg w221876 w437587
  have w364990 : K ≤ w809109 := by linarith only [w916902, w714929, hK]
  have w054919 : h.v319926 z ≤ h.v319926 y + w809109 * R * Λ := by
    have e2 : K * (R * Λ) ≤ w809109 * (R * Λ) := mul_le_mul_of_nonneg_right w364990 w597517
    have w694113 : K * (R * Λ) = w277002 * (w119529 + 1) * M * (R * Λ) + |c0| / Real.log 2 * (R * Λ) := by rw [w423438]; ring
    have : w809109 * R * Λ = w809109 * (R * Λ) := by ring
    rw [this]
    linarith only [e2, w694113, w046396, w696574, w117830, w061219]
  have w774704 : h.v319926 z.w219048 ≤ h.v319926 y + w809109 * R * Λ := hr.ht.trans w054919
  have hcR : (2 * w119529 + 3) * R ≤ w809109 * R := mul_le_mul_of_nonneg_right (by linarith only [w916902, hK]) w221876
  have w703197 : w119529 * w010263 ≤ w809109 * w010263 := mul_le_mul_of_nonneg_right (by linarith only [w916902, hK, w714929]) w532818
  have w222114 : 8 * ε = δ := by rw [w262948]; ring
  refine ⟨z.w219048, J, w632629, w126253.w216893 (w126253.w790042 w328223 w112619), ?_, ?_, ?_, ?_⟩
  · refine hr.mono ?_ ?_
    · have e : 2 * w588463 = 2 * (w119529 * R) + 4 * ε := by rw [w504923]; ring
      linarith only [e, w172296, hcR, w222114, hδ1, hR]
    · linarith only [hy.ht, w054919]
  · linarith only [hdist, w703197, w222114, hε]
  · linarith only [w211003, w222114, hε]
  · intro ν
    exact w126253.w312504 h ν y z.w219048 _ w774704

end v166225


end w883580.Field
