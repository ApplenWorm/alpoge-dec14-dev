import P.M00784
import P.M60705

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w357961.w560388.w846893 w439130.w906888
open w357961.w080701 (w702044 w630197)

def w801965 : Prop := w847755 → w680903 E.w497490.w780137

def w322961 : Prop := w232123 → w854441 → w847755

def w034543 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ) (l : ℝ≥0) (E : G.w536022 dep → w131897 → ZMod (p ^ n)),
  w565755 ζ ξ κ l → w369767 (fun ω α => E α ω) → ∀ (σ : ℝ) (s : w816080),
    (G.w816080.M dep s (V := ι → v608917 p)).eval (w130487 ξ E (w740474 dep p) σ) =
      (G.w816080.M dep s (V := ι → ZMod (p ^ n))).eval (G.w616971 ζ E σ) ∧
    (G.w816080.v129527 dep s (V := ι → v608917 p)).eval (w130487 ξ E (w740474 dep p) σ) =
      (G.w816080.v129527 dep s (V := ι → ZMod (p ^ n))).eval (G.w616971 ζ E σ) ∧
    w640548 ξ E (w740474 dep p) σ s = G.w845683 s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.w816080.S dep s (V := ι → v608917 p) (.c ω γ)).eval (w130487 ξ E (w740474 dep p) σ) =
      (G.w816080.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.w616971 ζ E σ)

def w223874 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ) (l : ℝ≥0) (E : G.w536022 dep → w131897 → ZMod (p ^ n))
  (d : w704127 ζ κ (w957165 dep) E) (P : w478944) (s : w816080) (σ : ℝ), w565755 ζ ξ κ l → Nonempty (G.w036615 dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → v608917 p) (T : Finset ι) (θ : ℝ),
    (G.w816080.S dep s (.t z T θ)).eval (w130487 ξ E (w740474 dep p) σ) =
      d.w281695.M P ⊓ w825501 ξ E z T ((v834982 dep T).card * P.A - θ * P.N) ⊔ d.w281695.v129527 P

def w843491 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w207321 p Ω (w957165 dep) κ) (P : w478944) (D : ℕ) (m : v974137 X P D), w214751 →
  P.v364617 (w957165 dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : v352836 p (dep := dep) m.a.T D P.N) (χ : (ι → v608917 p) → v129527 (w702044 p) dep),
    (∀ y, w785776 h.π (χ y) y) ∧ ∀ x y, v367619 D x y → w666214 D m.a.T h.ϱ (χ y) x

def w411783 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ) (l : ℝ≥0) (E : G.w536022 dep → w131897 → ZMod (p ^ n))
  (P : w478944) (s : Finset (ι → v608917 p)), w421389 → w950152 → p ≠ 2 → (∀ i, dep i ≤ n) →
  w565755 ζ ξ κ l → w369767 (fun ω α => E α ω) → P.v364617 (w957165 dep) κ →
  ∃ (d : w704127 ζ κ (w957165 dep) E) (D : ℕ) (m : v974137 d.w281695 P D), ∀ y ∈ s, ∀ x, v367619 D x y → ∀ T : Finset ι,
    (v834982 dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ v834982 dep T, (P.A + P.Δ - 3 - w779380.w726233 p (w957165 dep) D d' β) →
      (m.a.G.v121055 {d'}).v945542 (w165243 m.a.T x) ≤
        m.lift (w825501 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)

def w199267 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ) (l : ℝ≥0) (E : G.w536022 dep → w131897 → ZMod (p ^ n))
  (d : w704127 ζ κ (w957165 dep) E) (P : w478944), w232123 → w565755 ζ ξ κ l → P.v364617 (w957165 dep) κ →
  ∀ (z : ι → v608917 p) (T : Finset ι) (a : ℝ), (v834982 dep T).Nonempty →
    w322504.w553964 (d.w281695.M P ⊓ w825501 ξ E z T a ⊔ d.w281695.v129527 P) =
      w322504.w553964 (d.w281695.M P ⊓ d.w281695.Y 0 (w344779 (v834982 dep T)) 0 a ⊔ d.w281695.v129527 P)

def w670465 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → v608917 p), ∃ x : v973332 dep → v608917 p, v367619 D x y

def w885116 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ) (l : ℝ≥0) (E : G.w536022 dep → w131897 → ZMod (p ^ n))
  (P : w478944) (ok : P.v364617 (w957165 dep) κ) (w469651 : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → v608917 p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → w565755 ζ ξ κ l → w369767 (fun ω α => E α ω) →
  ∃ (d : w704127 ζ κ (w957165 dep) E) (D : ℕ) (m : v974137 d.w281695 P D) (h : v352836 p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (v834982 dep T).Nonempty →
      w837462 (G.w502557 d ok w469651 h) y T (w825501 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)

def w304214 : Prop := w214751 → w421389 → w232123 → w950152 → w843491 →
  w411783 → w199267 → w670465 → w885116

def w652127 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n) (κ : ℝ) (l : ℝ≥0) (E : G.w536022 dep → w131897 → ZMod (p ^ n))
  (d : w704127 ζ κ (w957165 dep) E) (P : w478944) (ok : P.v364617 (w957165 dep) κ) (w469651 : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : v974137 d.w281695 P D)
  (h : v352836 p (dep := dep) m.a.T D P.N) (s : w816080) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → v608917 p) (a : w667447 ι V),
  w034543 → w223874 → w565755 ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.v364617 k →
  (∀ v T θ, a = .t v T θ → (v834982 dep T).Nonempty → w837462 (G.w502557 d ok w469651 h) (y v) T
      (w825501 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  w496447 (G.w502557 d ok w469651 h)
    ((G.w816080.S dep s (G.w984794 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (w130487 ξ E (w740474 dep p) σ)) (v753862 p dep P.N y a)

def w213254 : Prop := w885116 → w034543 → w223874 → w652127 → w095010 → w854441

end w439130.w906888.w731238.w893160
