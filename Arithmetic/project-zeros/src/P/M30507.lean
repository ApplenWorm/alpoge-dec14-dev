module

public import P.M06094
public import P.M27767
public import P.M88122

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w872282

variable {h : v166225 L} {c : v916385 h.toExt} {p : v921748 L}

theorem w200129 (S : w379801 h c p) (y y' : h.W.M.F) {n : S.X} (hn : S.w907786 n = 0) :
    |S.b y n - S.b y' n| ≤ dist y y' * dist n v887503.o := by
  have w749115 : w357961.v296260 (h.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact h.W.mass
  have key := (S.v485645.w453492 y y').2.2.2.2 n v887503.o hn S.v485645.w464316
  rw [S.v485645.w206923, S.v485645.w206923, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (w357961.w560912.w473092 w749115 y y') dist_nonneg)

theorem w186679 (S : w379801 h c p) (y : h.W.M.F) {n : S.X} (hn : S.w907786 n = 0) : S.b y.w219048 n = S.b y n := by
  have w749115 : w357961.v296260 (h.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact h.W.mass
  have key := (S.v485645.w453492 y.w219048 y).2.2.2.2 n v887503.o hn S.v485645.w464316
  rw [S.v485645.w206923, S.v485645.w206923, sub_zero, sub_zero, w357961.w560912.w549154 w749115, dist_self, zero_mul] at key
  have := abs_nonpos_iff.mp key
  change S.v485645.b y.w219048 n = S.v485645.b y n
  linarith

theorem w232740 (S : w379801 h c p) {yp yh w989778 fa p₁ : h.W.M.F} {n : S.X} (hn : S.w907786 n = 0) :
    S.b yh n + S.b fa n - S.b (yh ⊞₂ fa) n -
        (2 * dist yp yh + 2 * dist w989778 fa + dist p₁ (yp ⊞₂ w989778)) * dist n v887503.o ≤
      S.b yp n + S.b w989778 n - S.b p₁ n := by
  have e1 := w200129 S yp yh hn
  have e2 := w200129 S w989778 fa hn
  have w694113 := w200129 S p₁ (yh ⊞₂ fa) hn
  have hd : dist p₁ (yh ⊞₂ fa) ≤ dist p₁ (yp ⊞₂ w989778) + (dist yp yh + dist w989778 fa) := by
    have := dist_triangle p₁ (yp ⊞₂ w989778) (yh ⊞₂ fa)
    have := w933315 yp w989778 yh fa
    linarith
  have w143865 : 0 ≤ dist n v887503.o := dist_nonneg
  have hm := mul_le_mul_of_nonneg_right hd w143865
  rw [abs_le] at e1 e2 w694113
  nlinarith [e1.1, e1.2, e2.1, e2.2, w694113.1, w694113.2, hm]

theorem w001140 (S : w379801 h c p) {yp yh w989778 fa F p₁ p₂ y₂ : h.W.M.F} (t ρ : ℝ≥0) (hρ : 0 < ρ)
    (h2 : yh.v463997 = 0) (h4 : fa.v463997 = 0) (hF : F.v463997 = 0) (w911673 : p₂.v463997 = 0) :
    S.b yh (S.v885041 (t • F)) + S.b fa (S.v885041 (t • F)) -
        t * (w530770 (yh ⊞₂ fa) F + w225675 (yh ⊞₂ fa) ^ 2 / (2 * ρ)) -
        (2 * dist yp yh + 2 * dist w989778 fa + dist p₁ (yp ⊞₂ w989778) + dist p₂ (p₁ ⊞₂ y₂) + 2 * dist y₂ (ρ • F)) *
          (t * w225675 F) ≤
      S.b yp (S.v885041 (t • F)) + S.b w989778 (S.v885041 (t • F)) - (S.b p₂ (S.v885041 (t • F)) - S.b y₂ (S.v885041 (t • F))) := by
  have w749115 : w357961.v296260 (h.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact h.W.mass
  have hz : (yh ⊞₂ fa).v463997 = 0 := by rw [w357961.w560912.w115079, h2, h4, add_zero]
  have hn : S.w907786 (S.v885041 (t • F)) = 0 := (S.v485645.w453492 (t • F) (t • F)).2.1
  have htF : (t • F).v463997 = 0 := by rw [w357961.w560912.w064075, hF, mul_zero]
  have w464901 : (ρ • F).v463997 = 0 := by rw [w357961.w560912.w064075, hF, mul_zero]
  have hdn : dist (S.v885041 (t • F)) v887503.o = t * w225675 F := by
    have h0 := S.v485645.w128974 (t • F)
    rw [w883580.w738729 htF, w889675] at h0
    exact h0
  have e1 : |S.b yp (S.v885041 (t • F)) - S.b yh (S.v885041 (t • F))| ≤ dist yp yh * (t * w225675 F) := by
    rw [← hdn]; exact w200129 S yp yh hn
  have e2 : |S.b w989778 (S.v885041 (t • F)) - S.b fa (S.v885041 (t • F))| ≤ dist w989778 fa * (t * w225675 F) := by
    rw [← hdn]; exact w200129 S w989778 fa hn
  have w785338 := w379801.w418987 S t ρ hρ hF hz w911673 (w357961.w560912.w432460 w749115 y₂)
  rw [w186679 S y₂ hn] at w785338
  have hy₂ : dist y₂.w219048 (ρ • F) ≤ dist y₂ (ρ • F) := by
    have := w357961.w560912.w473092 w749115 y₂ (ρ • F)
    rwa [w883580.w738729 w464901] at this
  have hd : dist p₂ ((yh ⊞₂ fa) ⊞₂ ρ • F) ≤
      dist p₂ (p₁ ⊞₂ y₂) + (dist p₁ (yp ⊞₂ w989778) + (dist yp yh + dist w989778 fa) + dist y₂ (ρ • F)) := by
    have := dist_triangle p₂ (p₁ ⊞₂ y₂) ((yh ⊞₂ fa) ⊞₂ ρ • F)
    have := w933315 p₁ y₂ (yh ⊞₂ fa) (ρ • F)
    have := dist_triangle p₁ (yp ⊞₂ w989778) (yh ⊞₂ fa)
    have := w933315 yp w989778 yh fa
    linarith
  have w143865 : 0 ≤ (t : ℝ) * w225675 F := mul_nonneg t.2 (w603083 _)
  have hm := mul_le_mul_of_nonneg_left hd w143865
  have w304552 := mul_le_mul_of_nonneg_left hy₂ w143865
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, w785338, hm, w304552]

end w872282

end w920300
