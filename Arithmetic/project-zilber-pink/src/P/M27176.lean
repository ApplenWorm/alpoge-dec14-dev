module

public import P.M03228

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (v480196)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w899499 w705388 w665127 w508889 w512204 w292716)
export _root_.w357961.w080701 (w222774 w824000)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.Sc
export _root_.w357961.w080701.Sc (v066965)
end w357961.w534253.w357961.w080701.Sc
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.Lift
open _root_.w357961 _root_.w357961.w080701
open w903466

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem w048583 : H (w886509 B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have u := B.w405995 h h'
  have e : H (w886509 B.I) = H (v908891 B.X B.Y) :=
    le_antisymm (w899499 u.1 (B.w945478 h h').2) (w899499 (w824000 _).1 (B.w945478 h h').1)
  rw [e, u.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]
theorem w664140 (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : v050344 (v908891 B.X B.Y) z) : w430135 θ B z =
    w831599 (w886509 B.I) (w512847 p (fun v => (w074350 v : ℤ)) (fun v => B.g (w074350 v) • z) 6 ⊞₂ θ • w457746 W B.I) := by
  have fix : ∀ v, v050344 (w886509 B.I) (B.g (w074350 v) • z) := fun v => (hz.smul _).mono fun ω ω' e => by
    obtain ⟨ex, w445233⟩ := Prod.ext_iff.1 ((B.w945478 h h').1 ω ω' e)
    change (w205776 _ B.X ω, w205776 _ B.Y ω) = (w205776 _ B.X ω', w205776 _ B.Y ω')
    rw [B.w315688, B.w188252]
    simp only [v156606, w136914, show v724479 q B.w688841 ω = _ from ex, show v724479 q' B.w369714 ω = _ from w445233]
  rw [w430135, w705388 (B := w036615.v114596 B.I) (w787874 _) (w118409 (w085346 hp) fix 6), w036615.v480196, w036615.v114596,
    one_smul]

end Shadow

theorem w775217 {K : Type} [Field K] {W : w058570 K} {Γ : Type} (Z : w131897 → Γ) (u : W.M.F) :
    w225675 (w831599 Z u) ≤ w225675 u := by
  have cc := (w140289 (X := W.M.F) Z).1.w014900 (w140289 Z).2
  have z0 : w831599 Z (0 : W.M.F) = 0 := v767560.w999090 cc fun g _ => w834850 g
  have := (v767560.w576907 cc).dist_le_mul u 0
  rw [NNReal.coe_one, one_mul] at this
  change dist (w831599 Z u) (w831599 Z 0) ≤ dist u 0 at this
  simpa [w225675, z0] using this

theorem w608626 {s : Sc} (h : 0 ≤ s.lam) : (w938979 s.v066965 s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.v066965 := by unfold Sc.v066965; positivity
  rw [w938979, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by linarith)

variable {A : v746865} {d : v622112 A} {C : ℝ} {C₀ : ℕ}

theorem w271423 (hA : w339979 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset v642603) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) →
    R ≤ s.lam ^ c → D ≤ s.J → H (w886509 I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      w225675 w ≤ ∑ v, w225675 (y v) + 2 * s.lam * √(H (w886509 I)) + 8 ∧
      w953472 (s.w109547 c) fun p : w353565 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.w420401 p.1 w) (w512847 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (w074350 v : ℤ)) yb 6 ⊞₂
          θ • w457746 (A.res p.1) I) ≤ ∑ v, dist (A.w420401 p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, w042391⟩ := w410713 hA h₀ (c + 1)
  obtain ⟨C₂, neg⟩ := w512204 hA (c + 2)
  obtain ⟨C₃, box⟩ := w508889 hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  filter_upwards [w042391, neg, box, w580555, w194841 18, w687751 2 (C₁ + C₂ + 1), w665127 2 0 c,
    w665127 2 1 c, w705811] with s w042391 neg box ⟨t2, w344057, w446294⟩ w164113 w226225 ti1 ti2 ⟨_, _, tpos, w983119⟩
    y R D I θ hy hR hD hH hθ
  replace ti1 : 2 * s.w109547 (c + 1) ≤ s.w109547 c := by simpa using ti1
  replace ti2 : 2 * s.lam * s.w109547 (c + 2) ≤ s.w109547 c := by simpa using ti2
  have w857491 : ∀ a b, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun a b => pow_le_pow_right₀ (by linarith)
  have w389279 : s.w109547 c ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have lc := w857491 0 c c.zero_le
  have w010263 : (0 : ℝ) ≤ θ := θ.2
  have w635797 : (θ : ℝ) * s.t ^ 2 ≤ 2 * s.lam * s.t ^ 2 := by gcongr
  have w285968 : 2 * s.lam * s.t ^ 2 ≤ s.lam ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) w344057 2) (by positivity :
      (0 : ℝ) ≤ 2 * s.lam), mul_le_mul_of_nonneg_right w164113 (by positivity : (0 : ℝ) ≤ s.lam ^ 3)]
  have w632061 : 18 ≤ s.lam ^ 4 := w164113.trans (le_self_pow₀ (by linarith) (by norm_num))
  have w507425 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul w446294 w446294 (by linarith) (by linarith)]
  obtain ⟨w₁, r₁, n₁, m₁⟩ := w042391 y R D hy (hR.trans (w857491 _ _ (by omega))) hD
  obtain ⟨w₂, r₂, d₂⟩ := neg I hH
  have w703761 : (θ : ℝ) * s.lam ^ C₂ ≤ 2 * s.lam ^ (C₂ + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < s.lam) C₂]
  obtain ⟨w, r, w080424, m⟩ := box w₁ (θ • w₂) _ _ _ _ r₁ (r₂.smul hA θ)
    (by rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left w632061 (by linarith : 0 ≤ s.lam ^ c)])
    (by rw [pow_add]; nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ s.lam ^ 4) lc])
    (by nlinarith [w857491 C₁ (C₁ + C₂ + 1) (by omega)])
    (by nlinarith [w857491 (C₂ + 1) (C₁ + C₂ + 1) (by omega)])
  have nn : w225675 (w457746 A.tow058570 I) = √(H (w886509 I)) := by
    rw [← (w222774 (W := A.tow058570) I).2, Real.sqrt_sq (w603083 _)]
  have nb := dist_triangle_left (w₁ ⊞₂ θ • w₂) 0 w₁
  have n₂ := dist_triangle w₂ (w457746 A.tow058570 I) 0
  have n₀ := dist_triangle w (w₁ ⊞₂ θ • w₂) 0
  rw [w809199] at nb
  change w225675 _ ≤ w225675 (θ • w₂) + w225675 _ at nb
  change w225675 w₂ ≤ _ + w225675 _ at n₂
  change w225675 w ≤ _ + w225675 _ at n₀
  rw [w889675] at nb
  have e2 := mul_le_mul_of_nonneg_right hθ (tpos (c + 2)).le
  have w748634 : s.w109547 (c + 4) ≤ s.w109547 (c + 1) := w983119 (by omega)
  refine ⟨w, r.mono (by linarith) ?_, ?_, (m₁.v873474 m).mono (by linarith) fun p ⟨h1, h2⟩ yb => ?_⟩
  · rw [show C₁ + C₂ + C₃ + 5 = C₁ + C₂ + C₃ + 1 + 4 by omega, pow_add]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ s.lam ^ 4)
      (by positivity : (0 : ℝ) ≤ s.lam ^ (C₁ + C₂ + C₃ + 1)),
      w857491 C₁ (C₁ + C₂ + C₃ + 1) (by omega), w857491 (C₂ + 1) (C₁ + C₂ + C₃ + 1) (by omega),
      w857491 C₃ (C₁ + C₂ + C₃ + 1) (by omega)]
  · have w517285 := mul_le_mul_of_nonneg_left (n₂.trans (add_le_add d₂ nn.le)) w010263
    rw [mul_add] at w517285
    linarith [mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg (H (w886509 I)))]
  · have e1 : dist (A.w420401 p.1 (θ • w₂)) (θ • w457746 (A.res p.1) I) ≤ θ * s.w109547 (c + 2) := by
      rw [v746865.w817772, w903466.v039638, ← w292716]
      exact mul_le_mul_of_nonneg_left ((w586893 _ _ _).trans d₂) w010263
    have k := add_le_add (h1 yb) e1
    refine (dist_triangle _ _ _).trans ((add_le_add h2 (w933315 _ _ _ _)).trans ?_)
    linarith only [k, w748634, ti1, ti2, e2, w389279]

end w357961.w534253.w357961.w080701.Lift
