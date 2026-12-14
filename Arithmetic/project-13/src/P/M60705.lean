import P.M38138
import P.M46456
import P.M21260

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803
open w357961.w560388 (w689164 w213904 w816080 w850890)
open w357961.w560388.w779380 (w704127 w342987 w478944 v974137 v352836 w957165 v834982 w344779 w527905 w940095 w363813 w922516 w756867 w935253
  w548518)

structure w018541 : Prop where
  w224430 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ} {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)}
    (d : w704127 ζ κ (w957165 dep) E) {σ : ℝ} {s : w816080} {P : w478944}, Nonempty (w036615 dep) → P.A = s.A * σ →
      (w816080.M dep s (V := ι → ZMod (p ^ n))).eval (w616971 ζ E σ) = d.w281695.M P
  w156008 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ} {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)}
    (d : w704127 ζ κ (w957165 dep) E) {σ : ℝ} {s : w816080} {P : w478944}, Nonempty (w036615 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (w816080.v129527 dep s (V := ι → ZMod (p ^ n))).eval (w616971 ζ E σ) = d.w281695.v129527 P
  w707343 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ} {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)}
    (d : w704127 ζ κ (w957165 dep) E) {σ : ℝ} {s : w816080} {P : w478944}, Nonempty (w036615 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (w816080.S dep s (.t z T θ)).eval (w616971 ζ E σ) =
        d.w281695.M P ⊓ d.w281695.Y (fun β => ((z β.1.1).val : ℤ)) (w344779 (v834982 dep T)) 0
          ((v834982 dep T).card * P.A - θ * P.N) ⊔ d.w281695.v129527 P
  w229157 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ} {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)}
    (d : w704127 ζ κ (w957165 dep) E) {σ : ℝ} {s : w816080} {P : w478944}, Nonempty (w036615 dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (w816080.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (w616971 ζ E σ) =
        d.w281695.M P ⊓ d.w281695.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.w281695.v129527 P
  w053617 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      w560388.w846893.w084218 dep (w080701.w702044 p) (w560388.w846893.w664217 p (w080701.w702044 p) y) w θ =
        w560388.w846893.w084218 dep (w080701.w702044 p)
          (w560388.w846893.w664217 p (w080701.w702044 p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {E : w536022 dep → w080701.w131897 → ZMod (p ^ n)} (d : w704127 ζ κ (w957165 dep) E) {P : w478944}

variable (ok : P.v364617 (w957165 dep) κ) (w469651 : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : v974137 d.w281695 P D}
  (h : v352836 p (dep := dep) m.a.T D P.N)
abbrev w502557 : w342987 dep := ⟨p, W.M, κ, d.w281695, P, ok, D, m, w469651, h⟩

end Prime

end w439130.G
