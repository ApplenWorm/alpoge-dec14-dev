module
public import P.M47972
public import P.M30227
public import P.M68071
import P.M52545
import P.M52114
import P.M99878

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017)

theorem w178017.v090508.smul {x : w.A.M.F} {R B e : ℝ} (h : w.v090508 x R B e) (c : ℝ≥0) :
    w.v090508 (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, hy.smul w.w727006 c, ?_⟩
  rw [w903466.v039638]
  exact mul_le_mul_of_nonneg_left hd c.coe_nonneg

theorem w178017.v090508.g {x : w.A.M.F} {R B e : ℝ} (h : w.v090508 x R B e) (g : w328301) : w.v090508 (g • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨g • y, hy.g w.w727006 g, by rw [_root_.dist_smul]; exact hd⟩

theorem w532595 {x : w142571 v642603} (hx : x.v818032) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : w225675 (w.A.F x) ≤ N) : w.v090508 (w.A.F x) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  set z := w.A.F x
  have w333658 : z.v463997 = 0 := (w.A.tow058570.w292090 hx).1
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hδ : (0 : ℝ) < e / 4 := by positivity
  have w595136 : 0 < N := by linarith
  have w671926 : (0 : ℝ) ≤ 7 * N ^ 2 / e := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, w671926⟩
  have w350021 : (a : ℝ) = 7 * N ^ 2 / e := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_pos, w350021]; positivity
  set u := (z.v189190 (e / 4) 0 hδ).v311397 a
  obtain ⟨hfin, hD⟩ := w.w727006.w780036 x (e / 4) 0 hδ a hx
  have h1 : dist u (z.v311397 a) ≤ e / 4 := by
    have hl := (w560912.w743507 a).dist_le_mul (z.v189190 (e / 4) 0 hδ) z
    have hr := w560912.w756577 hδ (θ := 0) z
    rw [hm, Real.sqrt_one, mul_one] at hr
    simp only [NNReal.coe_one, one_mul] at hl
    calc dist u (z.v311397 a) ≤ dist (z.v189190 (e / 4) 0 hδ) z := hl
      _ = dist z (z.v189190 (e / 4) 0 hδ) := dist_comm _ _
      _ ≤ e / 4 := hr
  have h2 : dist z (z.v311397 a) ≤ 4 * e / 7 := by
    have hc := (w407632 (W := w.A.tow058570) hx).w386026 hn ha0 (k := 2) (by norm_num)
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
  refine ⟨u.w219048, (IsRat.w219048 w.w727006 hfin (w199992 a _)).mono ?_ ?_, ?_⟩
  · rw [w350021]
    have : |u.v463997| ≤ e := by linarith
    have w754179 : 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e := by ring
    linarith
  · have : w225675 z + e / 4 ≤ N + 1 := by linarith
    nlinarith
  · linarith

theorem w443747 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.v090508 (w851296 w.A.tow058570 Z) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  have hn : w225675 (w851296 w.A.tow058570 Z) ≤ N := by
    have h2 := w761826 (W := w.A.tow058570) w512847
    have h0 := w603083 (w851296 w.A.tow058570 Z)
    nlinarith
  exact w532595 w (w437213 w512847) hN he he1 hn

theorem w504969 (B : w036615) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : w225675 (B.v480196 w.A.tow058570) ≤ N) :
    w.v090508 (B.v480196 w.A.tow058570) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  have hneg : B.v480196 w.A.tow058570 = B.g • w.A.F (w142571.w747705 ⊤ B.I) := rfl
  have hg : w225675 (B.g • w.A.F (w142571.w747705 ⊤ B.I)) = w225675 (w.A.F (w142571.w747705 ⊤ B.I)) := by
    have h := _root_.dist_smul B.g (w.A.F (w142571.w747705 ⊤ B.I)) (0 : w.A.M.F)
    rw [w834850] at h
    exact h
  have hn' : w225675 (w.A.F (w142571.w747705 ⊤ B.I)) ≤ N := by rw [← hg, ← hneg]; exact hn
  rw [hneg]
  exact w178017.v090508.g w (w532595 w (w497121 B.I) hN he he1 hn') B.g

theorem w679288 (P : Nat.Primes) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, w131897 → Γ j} (w512847 : w380137 Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.A.w420401 P (w392675 w.A.tow058570 Z t) = w392675 (w.A.res P) Z t := by
  classical
  set W := w.A.tow058570
  set ζ := w392675 W Z t
  set μ := w392675 (w.A.res P) Z t
  have w552198 : ∃ α : ℚ, α ≠ 0 ∧ α ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hKP : ∃ α : w637941 P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w637941 P))
    exact ⟨α, fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
  have hζ : w225675 ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← w206583]; exact w366109 W w552198 w512847 hL t t
  have hμ : w225675 μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← w206583]; exact w366109 (w.A.res P) hKP w512847 hL t t
  have hj : ∀ j, w530770 ζ (w851296 W (Z j)) = t j * H (Z j) := by
    intro j
    have h := w366109 W w552198 w512847 hL t (Pi.single j 1)
    rw [w801805, one_smul] at h
    rw [h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ w530770 (w.A.w420401 P ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * w530770 ζ (w851296 W (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * w530770 (w.A.w420401 P ζ) (w.A.w420401 P (w851296 W (Z j))) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (v746865.w191662 P _ _) (t j).coe_nonneg
      _ = ∑ j, w530770 (w.A.w420401 P ζ) (t j • w851296 (w.A.res P) (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [w405871 P (hL j), w659468]
      _ ≤ w530770 (w.A.w420401 P ζ) μ := w667358 _ _ _
  have hd : dist (w.A.w420401 P ζ) μ ^ 2 ≤ 0 := by
    rw [w903466.v758105, v746865.w466093, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.A.w420401 P ζ) (y := μ)])

end w883580
