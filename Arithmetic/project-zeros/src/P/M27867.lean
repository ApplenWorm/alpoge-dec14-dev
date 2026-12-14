module

public import P.M44821
public import P.M53282

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {p : v921748 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace v232698

private theorem w558634 (g : w354531 v642603) (x : h.W.M.F) : (g • x).v463997 = x.v463997 := by
  rw [w058570.v050755, w058570.w882102]

private theorem w294795 (g : w354531 v642603) : g • (0 : h.W.M.F) = 0 := by
  rw [w058570.v050755, w058570.w396783]

private theorem w036405 (g : w354531 v642603) (x : h.W.M.F) : w225675 (g • x) = w225675 x := by
  show dist (g • x) 0 = dist x 0
  conv_lhs => rw [← w294795 (h := h) g]
  exact _root_.dist_smul g x 0

private theorem w367471 (g : w354531 v642603) (x x' : h.W.M.F) : g • (x ⊞₂ x') = g • x ⊞₂ g • x' := by
  simp only [w058570.v050755, w058570.w648701]

private theorem w858155 (x : h.W.M.F) : (w590413 h.toExt).φ x =
    w322504.w842033 (v879687 (w203095 h.toExt)) (fun B => w971034 (w203095 h.toExt) Unit B) x := rfl

private theorem w911564 (x : h.W.M.F) : ((w590413 h.toExt).φ x).v463997 = x.v463997 := by
  rw [w858155]
  exact w080701.w028751 _ _ x

private theorem w110279 (x x' : h.W.M.F) :
    dist ((w590413 h.toExt).φ x) ((w590413 h.toExt).φ x') = dist x x' := by
  rw [w858155, w858155]
  exact (w322504.w483992 _ _).dist_eq x x'

private theorem w302094 (x : h.W.M.F) : w225675 ((w590413 h.toExt).φ x) = w225675 x := by
  rw [w858155]
  exact w080701.w438667 _ _ x

private theorem w048036 (x x' : h.W.M.F) :
    (w590413 h.toExt).φ (x ⊞₂ x') = (w590413 h.toExt).φ x ⊞₂ (w590413 h.toExt).φ x' := by
  rw [w858155, w858155, w858155]
  exact w322504.w127528 _ _ x x'

private theorem w900243 (g : w354531 v642603) (x : h.W.M.F) :
    (w590413 h.toExt).φ (g • x) = v602423 g • (w590413 h.toExt).φ x :=
  w592953 (w203095 h.toExt) g x

private theorem w737848 (g : w354531 v642603) {Λ : (h.w683382 p).T.tow738040.X} (hΛ : (h.w167406 p).w640331 g Λ = Λ)
    (x : h.W.M.F) (n : (h.w683382 p).T.tow738040.X) :
    (v640539.w435195 (h.w683382 p)).w464261 Λ (g • x) ((h.w167406 p).w640331 g n) =
      (v640539.w435195 (h.w683382 p)).w464261 Λ x n := by
  have e1 := w982185.w115964 h p g x n
  have e2 := w982185.w115964 h p g x Λ
  rw [hΛ] at e2
  show (h.v485645 p).b (g • x) ((h.w167406 p).w640331 g n) - (h.v485645 p).b (g • x) Λ =
    (h.v485645 p).b x n - (h.v485645 p).b x Λ
  rw [w058570.v050755, e1, e2]

private theorem w345030 (g : w354531 v642603) (n : (h.w683382 p).T.tow738040.X) :
    (h.w683382 p).v485645.w907786 ((h.w167406 p).w640331 g n) = (h.w683382 p).v485645.w907786 n :=
  (h.w167406 p).w907786 g n.pt.2

private theorem w811686 (s : v750023 h p) (g : w354531 v642603) : (h.w167406 p).w640331 (v602423 g) s.v749107 = s.v749107 :=
  v887503.ext (Subtype.ext (s.v062926 g))

private theorem w544300 (s : v750023 h p) : v159054 s.w296547.2 v887503.o = s.v749107 :=
  v887503.ext (Subtype.ext (w052752 s.w296547.2))

private theorem w842705 (s : v750023 h p) {m : s.v963957.X} (hm : s.v963957.w907786 m = 0) :
    (h.w683382 p).v485645.w907786 (v159054 s.w296547.2 m) = 0 := by
  have h0 : (h.w683382 p).T.tow738040.w907786 s.v749107.pt.1 = 0 := s.w296547.1
  have hm' : ((h.w683382 p).T.w340776 s.v749107.pt.1 s.w296547.2).tow738040.w907786 m.pt.1 = 0 := hm
  rw [w001135 s.w296547.2 m.pt.2, h0] at hm'
  have e : (h.w683382 p).T.tow738040.w907786 (v159054 s.w296547.2 m).pt.1 = (h.w683382 p).T.tow738040.w907786 m.pt.1 :=
    congrArg (h.w683382 p).T.tow738040.w907786 (w289516 s.w296547.2 m)
  exact e.trans (by simpa using hm')

private theorem w166576 {𝔏 X : Type*} [w694147 𝔏] [MetricSpace X] (S : w907395 𝔏 X) {Λ M : X}
    (hΛ : Λ ∈ S.Z) (hM : M ∈ S.Z) {a a' : w560912 𝔏} (ha : w106374 a) (ha' : w106374 a') :
    |S.w464261 Λ a M - S.w464261 Λ a' M| ≤ dist a a' * dist M Λ := by
  have e := S.w200129 M hM Λ hΛ a a' ha ha'
  unfold w907395.w464261
  convert e using 2
  ring

private theorem w512998 (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset v642603, w964890 I x) :
    ∃ J₀ : Finset v642603, ∀ x ∈ l, w964890 J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, w513829⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (w513829 x hx).mono Finset.subset_union_right

theorem v479243 (U : v232698 h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ w038703 h.toExt ℓ o → ∀ z : h.W.M.F, v721114 h.toExt ρ z →
      w355524 h.toExt {y} {z} → ∀ m : U.s.v963957.X, U.s.v963957.w907786 m = 0 → dist m v887503.o ≤ A * ρ →
        U.s.v963957.b y m + U.s.v963957.b z m - A * γ ≤ U.s.v963957.b (y ⊞₂ z) m := by
  intro y u w003997 z hz hyz m hm hmo
  obtain ⟨hy0, -, i, g, hyg, -⟩ := w003997
  set S := v640539.w435195 (h.w683382 p) with hS
  set φ := (w590413 h.toExt).φ with hφ
  obtain ⟨k, I, J, w113754, -, w976842, w892758⟩ := w945056 h.toExt hyz g⁻¹ U.I₀
  have w026327 : k • y = g⁻¹ • y := (w976842 y rfl).1
  have w881811 : w964890 J (k • z) := w892758 z rfl
  obtain ⟨J₀, hJ₀⟩ := w512998 U.s.w846178
    (fun x hx => let ⟨I', _, hI'⟩ := U.s.w278090 x hx; ⟨I', hI'⟩)
  obtain ⟨σ, w796220, w097013, w196975, w333975, -, w382417⟩ := w469682 U.s J₀ hJ₀ w113754.symm
  set Λ := U.s.v749107 with w629838
  set M := (h.w167406 p).w640331 σ ((h.w167406 p).w640331 (v602423 k) (v159054 U.s.w296547.2 m)) with hM
  have hb : ∀ x : h.W.M.F, U.s.v963957.b x m = S.w464261 Λ (σ • φ (k • x)) M := by
    intro x
    rw [U.s.w782472 x hm, hM, w737848 σ w796220, hφ, w900243, w737848 (v602423 k) (w811686 U.s k)]
  have w476979 : M ∈ S.Z := by
    show (h.w683382 p).v485645.w907786 M = 0
    rw [hM, w345030, w345030]
    exact w842705 U.s hm
  have w803279 : Λ ∈ S.w053045 := U.s.w296547
  have w866065 : Λ ∈ S.Z := S.w270493 w803279
  have hD : dist M Λ ≤ A * ρ := by
    have e1 : dist M Λ = dist (v159054 U.s.w296547.2 m) Λ := by
      calc dist M Λ = dist ((h.w167406 p).w640331 σ ((h.w167406 p).w640331 (v602423 k) (v159054 U.s.w296547.2 m)))
            ((h.w167406 p).w640331 σ ((h.w167406 p).w640331 (v602423 k) Λ)) := by rw [w811686 U.s k, w796220]
        _ = dist (v159054 U.s.w296547.2 m) Λ := by
          rw [((h.w167406 p).w733720 σ).dist_eq, ((h.w167406 p).w733720 (v602423 k)).dist_eq]
    have e2 : dist (v159054 U.s.w296547.2 m) Λ = dist m v887503.o := by
      calc dist (v159054 U.s.w296547.2 m) Λ = dist (v159054 U.s.w296547.2 m) (v159054 U.s.w296547.2 v887503.o) := by
            rw [w544300 U.s]
        _ = dist m v887503.o := (v159054 U.s.w296547.2).dist_eq m v887503.o
    rw [e1, e2]
    exact hmo
  have hD0 : 0 ≤ dist M Λ := dist_nonneg
  set y₁ := φ (U.w336998 i).1 with hy₁
  have w059728 : y₁ ∈ U.Y := (U.mem i).1
  have w877610 : w106374 y₁ := (U.w439389.1 y₁ w059728).1
  set w279962 := σ • φ (k • y) with w597482
  set w752523 := σ • φ (k • z) with w019127
  have w165387 : w106374 w279962 := by
    show w279962.v463997 = 0
    rw [w597482, w558634, w911564, w558634]
    exact hy0
  have w884137 : w752523.v463997 = 0 := by
    rw [w019127, w558634, w911564, w558634]
    exact hz.1
  have w510188 : w225675 w752523 ≤ ρ := by
    rw [w019127, w036405, w302094, w036405]
    exact hz.2
  have w476531 : w964890 w196975 w752523 := w382417 (k • z) w881811
  obtain ⟨w855427, w385432, w258709, w485027, w649341⟩ := w866923 h.toExt w884137 w476531 U.w890118
  have w880032 : w225675 w855427 ≤ ρ + U.θ := by
    have := dist_triangle w855427 w752523 0
    have e : w225675 w855427 = dist w855427 0 := rfl
    have e' : w225675 w752523 = dist w752523 0 := rfl
    rw [dist_comm] at w649341
    linarith
  have w285409 : U.t • w855427 ∈ w094200 h.toExt U.r' := by
    refine ⟨w907395.w721383 w385432 U.t, ?_, ?_, w196975, w333975, ?_⟩
    · obtain ⟨a, ha⟩ := w258709
      exact ⟨U.t * a, ha.smul U.t⟩
    · rw [w903466.w889675]
      calc (U.t : ℝ) * w225675 w855427 ≤ U.t * (ρ + U.θ) := mul_le_mul_of_nonneg_left w880032 U.t.2
        _ ≤ U.r' := U.w318159
    · intro g' I' hg' hd
      have e := w485027 g' I' hg' hd
      rw [w058570.v050755] at e ⊢
      rw [w058570.w527087, e]
  have hsup := w907395.v240138.v479243 S w803279 U.w050415 U.w439389 U.adm w059728 w385432 w258709 U.w162176 w285409 w476979
  have hdy : dist w279962 y₁ ≤ U.θ := by
    have hfix : σ • y₁ = y₁ := w097013 (U.w336998 i).1 (U.w119464 i).1
    rw [w597482, ← hfix, _root_.dist_smul, hy₁, w110279, w026327]
    have e1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have e2 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.w336998 i).1
    have w694113 := (U.w305471 i).1
    rw [dist_comm (U.w336998 i).1] at w694113
    linarith
  have w441784 : dist w752523 w855427 ≤ U.θ := w649341
  have hdb : dist (w279962 ⊞₂ w752523) (y₁ ⊞₂ w855427) ≤ 2 * U.θ := by
    have := w933315 w279962 w752523 y₁ w855427
    linarith
  have w046396 : σ • φ (k • (y ⊞₂ z)) = w279962 ⊞₂ w752523 := by
    rw [w367471, hφ, w048036, w367471]
  have w114640 : w106374 (w279962 ⊞₂ w752523) := by
    show (w279962 ⊞₂ w752523).v463997 = 0
    rw [w560912.w115079, w165387, w884137, add_zero]
  have w504999 : w106374 (y₁ ⊞₂ w855427) := by
    show (y₁ ⊞₂ w855427).v463997 = 0
    rw [w560912.w115079, w877610, w385432, add_zero]
  have l1 := w166576 S w866065 w476979 w165387 w877610
  have w079641 := w166576 S w866065 w476979 w884137 w385432
  have w166225 := w166576 S w866065 w476979 w504999 w114640
  rw [dist_comm] at w166225
  rw [hb y, hb z, hb (y ⊞₂ z), w046396]
  have hθ := U.w890118
  have w583792 : 0 ≤ (A : ℝ) * ρ := hD0.trans hD
  have m1 : dist w279962 y₁ * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul hdy hD hD0 hθ.le
  have w066881 : dist w752523 w855427 * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul w441784 hD hD0 hθ.le
  have w894543 : dist (w279962 ⊞₂ w752523) (y₁ ⊞₂ w855427) * dist M Λ ≤ 2 * U.θ * (A * ρ) :=
    mul_le_mul hdb hD hD0 (by linarith)
  have hq : dist Λ M ^ 2 / (2 * U.t) ≤ (A * ρ) ^ 2 / (2 * U.t) := by
    have ht : (0 : ℝ) < 2 * U.t := by have := U.w162176; positivity
    apply div_le_div_of_nonneg_right _ ht.le
    rw [dist_comm]
    exact pow_le_pow_left₀ hD0 hD 2
  have a1 := (abs_le.1 l1).2
  have a2 := (abs_le.1 w079641).2
  have a3 := (abs_le.1 w166225).2
  nlinarith [mul_nonneg hθ.le w583792]

end v232698

end w920300.w196431
