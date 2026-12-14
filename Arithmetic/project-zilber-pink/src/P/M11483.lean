module
public import P.M52273
public import P.M05796
public import P.M42796
public import P.M93060
public import P.M68071
public import P.M52545
import P.M52114
import P.M99878

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w178017.v090508.smul {x : w.W.M.F} {R B e : ℝ} (h : w.v090508 x R B e) (c : ℝ≥0) :
    w.v090508 (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, hy.smul c, ?_⟩
  rw [w903466.v039638]
  exact mul_le_mul_of_nonneg_left hd c.coe_nonneg

theorem w178017.v090508.g {x : w.W.M.F} {R B e : ℝ} (h : w.v090508 x R B e) (g : w328301) : w.v090508 (g • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨g • y, w178017.IsRat.g w hy g, by rw [_root_.dist_smul]; exact hd⟩

theorem w532595 {x : w142571 v642603} (hx : x.v818032) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : w225675 (w.W.F x) ≤ N) : w.v090508 (w.W.F x) (10 * N ^ 2 / e) (w.w809109 * (N + 1)) e := by
  set z := w.W.F x
  have w333658 : z.v463997 = 0 := (w.W.w292090 hx).1
  have hm : v296260 (w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w.W.mass
  have w916902 : 0 ≤ w.w809109 := le_trans (by positivity) (w178017.w284840 w)
  have hδ : (0 : ℝ) < e / 4 := by positivity
  have w595136 : 0 < N := by linarith
  have w671926 : (0 : ℝ) ≤ 7 * N ^ 2 / e := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, w671926⟩
  have w350021 : (a : ℝ) = 7 * N ^ 2 / e := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_pos, w350021]; positivity
  set u := (z.v189190 (e / 4) 0 hδ).v311397 a
  obtain ⟨hfin, hD⟩ := w.w949725.w780036 x (e / 4) 0 hδ a hx
  have h1 : dist u (z.v311397 a) ≤ e / 4 := by
    have hl := (w560912.w743507 a).dist_le_mul (z.v189190 (e / 4) 0 hδ) z
    have hr := w560912.w756577 hδ (θ := 0) z
    rw [hm, Real.sqrt_one, mul_one] at hr
    simp only [NNReal.coe_one, one_mul] at hl
    calc dist u (z.v311397 a) ≤ dist (z.v189190 (e / 4) 0 hδ) z := hl
      _ = dist z (z.v189190 (e / 4) 0 hδ) := dist_comm _ _
      _ ≤ e / 4 := hr
  have h2 : dist z (z.v311397 a) ≤ 4 * e / 7 := by
    have hc := (w407632 (W := w.W) hx).w386026 hn ha0 (k := 2) (by norm_num)
    have w573381 : (a : ℝ) ^ 2 * (2 * (2 : ℕ) * N ^ 2 / (a : ℝ) ^ 2) ^ 2 = (4 * e / 7) ^ 2 := by
      rw [w350021]; field_simp; ring
    rw [w573381] at hc
    nlinarith [dist_nonneg (x := z) (y := z.v311397 a)]
  have hdu : dist u z ≤ e / 4 + 4 * e / 7 := by
    calc dist u z ≤ dist u (z.v311397 a) + dist (z.v311397 a) z := dist_triangle _ _ _
      _ ≤ e / 4 + 4 * e / 7 := by rw [dist_comm (z.v311397 a) z]; linarith
  obtain ⟨hc1, w009678⟩ := w473092 hm u w333658
  have w166399 : e ≤ 3 * N ^ 2 / e := by
    rw [le_div_iff₀ he]; nlinarith
  refine ⟨u.w219048, (Ext.IsRat.w219048 hfin (w199992 a _)).mono ?_ ?_, ?_⟩
  · rw [w350021]
    have : |u.v463997| ≤ e := by linarith
    have w754179 : 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e := by ring
    linarith
  · have : w225675 z + e / 4 ≤ N + 1 := by linarith
    exact le_trans hD (mul_le_mul_of_nonneg_left this w916902)
  · linarith

theorem w443747 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.v090508 (w851296 w.W Z) (10 * N ^ 2 / e) (w.w809109 * (N + 1)) e := by
  have hn : w225675 (w851296 w.W Z) ≤ N := by
    have h2 := w761826 (W := w.W) w512847
    have h0 := w603083 (w851296 w.W Z)
    nlinarith
  exact w532595 w (w437213 w512847) hN he he1 hn

theorem w504969 (B : w036615) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : w225675 (B.v480196 w.W) ≤ N) :
    w.v090508 (B.v480196 w.W) (10 * N ^ 2 / e) (w.w809109 * (N + 1)) e := by
  have hneg : B.v480196 w.W = B.g • w.W.F (w142571.w747705 ⊤ B.I) := rfl
  have hg : w225675 (B.g • w.W.F (w142571.w747705 ⊤ B.I)) = w225675 (w.W.F (w142571.w747705 ⊤ B.I)) := by
    have h := _root_.dist_smul B.g (w.W.F (w142571.w747705 ⊤ B.I)) (0 : w.W.M.F)
    rw [w834850] at h
    exact h
  have hn' : w225675 (w.W.F (w142571.w747705 ⊤ B.I)) ≤ N := by rw [← hg, ← hneg]; exact hn
  rw [hneg]
  exact w178017.v090508.g w (w532595 w (w497121 B.I) hN he he1 hn') B.g

theorem w239031 (p : v921748 L) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, w131897 → Γ j} (w512847 : w380137 Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.w420401 p (w392675 w.W Z t) = w392675 (w.A.res p.1.P) Z t := by
  classical
  set W := w.W
  set ζ := w392675 W Z t
  set μ := w392675 (w.A.res p.1.P) Z t
  have hKL : ∃ α : L, α ≠ 0 ∧ α ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  have hKP : ∃ α : w637941 p.1.P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w637941 p.1.P))
    exact ⟨α, fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
  have w707145 : ∀ j, w.w420401 p (w851296 W (Z j)) = w851296 (w.A.res p.1.P) (Z j) := fun j =>
    v166225.w576876 w.tov166225 p _ (w437213 (hL j))
  have hnr : ∀ y : W.M.F, w225675 (w.w420401 p y) = w225675 y := fun y => (v166225.w194888 w.tov166225 p y).2
  have hζ : w225675 ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← w206583]; exact w366109 W hKL w512847 hL t t
  have hμ : w225675 μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← w206583]; exact w366109 (w.A.res p.1.P) hKP w512847 hL t t
  have hj : ∀ j, w530770 ζ (w851296 W (Z j)) = t j * H (Z j) := by
    intro j
    have h := w366109 W hKL w512847 hL t (Pi.single j 1)
    rw [w801805, one_smul] at h
    rw [h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ w530770 (w.w420401 p ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * w530770 ζ (w851296 W (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * w530770 (w.w420401 p ζ) (w.w420401 p (w851296 W (Z j))) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (w507421.w191662 (w.res p) _ _) (t j).coe_nonneg
      _ = ∑ j, w530770 (w.w420401 p ζ) (t j • w851296 (w.A.res p.1.P) (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [w707145 j, w659468]
      _ ≤ w530770 (w.w420401 p ζ) μ := w667358 _ _ _
  have hd : dist (w.w420401 p ζ) μ ^ 2 ≤ 0 := by
    rw [w903466.v758105, hnr, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.w420401 p ζ) (y := μ)])

end w883580.Field.v690086
