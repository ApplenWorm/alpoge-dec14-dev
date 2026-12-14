import P.M24403
import P.M21260

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w497490
open w357961 w357961.w560388 w357961.w560388.w779380
open w322504 v747052

abbrev o097893 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (w846893.v973332 dep)

def w681707 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : w342987 dep → ℝ → Prop) : Prop :=
  ∀ S : w342987 dep, S.P.ε ≤ ε₀ → Q S C

def w154752 : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (w790592 B (N + s)) ≤ (1 + w246706 (Fintype.card B) * (s / N)) * volume.real (w790592 B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (w799124 τ (c + s) (N + s)) ≤ volume.real (w799124 τ c N) + w246706 (Fintype.card B) * (s / N) * volume.real (w790592 B N)

def w327390 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  w681707 dep (v130047 (o097893 dep)) 1 fun S C => ∃ t, S.v893965 t C

def w420884 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : w342987 dep),
  S.w818240 * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤
    (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.w818240 * ((1 + w929975 (o097893 dep) * S.P.ε) * volume.real (w790592 (w846893.v973332 dep) S.P.N))

def w258627 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : w342987 dep), ∃ V' : ℝ,
  S.w818240 * V' ≤ (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (w790592 (w846893.v973332 dep) S.P.N) ∧
  (1 - w602260 (o097893 dep) * S.P.ε) * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤ V'

def w805905 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : w342987 dep)
  (τ : w846893.v973332 dep → ℝ) (c : ℝ), w602720.w654877 τ →
  w602720.w830936 S τ (c + 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ) ≤
    w602720.w830936 S τ c S.P.N + w022712 (o097893 dep) * S.P.ε * S.X.w702372 S.P

def w069973 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : w342987 dep) t,
  S.v893965 t C₀ → ∀ (τ : w846893.v973332 dep → ℝ) (c c' : ℝ), w602720.w654877 τ →
  c + Fintype.card (w846893.v973332 dep) ≤ c' + 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ →
  w602720.w361913 S τ c * w553964 (S.v382616 t) ≤ w602720.w830936 S τ c' S.P.N + w752234 (o097893 dep) C₀ * S.P.ε * S.X.w702372 S.P

def w821714 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  w681707 dep (w491053 (o097893 dep) C₀) 1 fun S C => ∀ t, S.v893965 t C₀ →
    |Fintype.card (w529675 S.p dep S.P.N) * w553964 (S.v382616 t) - S.X.w702372 S.P| ≤ C * S.P.ε * S.X.w702372 S.P

def w427501 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  w681707 dep (w587588 (o097893 dep) C₀) 1 fun S C => ∀ t, S.v893965 t C₀ →
    w553964 (⊤ : S.m.N.Sub Unit) - w553964 (((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift (S.X.v129527 S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.w702372 S.P

def w685408 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  w681707 dep C ε₀ fun S C => ∀ t, S.v893965 t C₀ → ∀ Z, S.X.v129527 S.P ≤ Z → Z ≤ S.X.M S.P →
    |w553964 (S.w626286 t Z) - (w553964 Z - w553964 (S.X.v129527 S.P))| ≤ C * S.P.ε * S.X.w702372 S.P

def w978796 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  w685408 dep C₀ (w353513 (o097893 dep) C₀) 1

def w300378 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  w681707 dep (w002476 (o097893 dep) C₀) 1 fun S C => ∀ t, S.v893965 t C₀ → ∀ z T θ, (v834982 dep T).Nonempty →
    w919496.v560712 (S.w626286 t (S.w824822 z T θ)) (S.v804134 t (S.w421557 z T θ)) ≤ C * S.P.ε * S.X.w702372 S.P

def w649467 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  w681707 dep (w155441 (o097893 dep) C₀) 1 fun S C => ∀ t, S.v893965 t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : w846893.v973332 dep, 1 / 2 ≤ ω β.1.1) →
    w919496.v560712 (S.w626286 t (S.w257974 ω γ)) (S.v804134 t (S.w694382 ω γ)) ≤ C * S.P.ε * S.X.w702372 S.P

def w285061 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  w681707 dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : w689164 α),
    (x.v783589 fun a => S.Pair (Z a) (b a)) → (y.v783589 fun a => S.Pair (Z a) (b a)) →
    |w919496.rel (x.eval Z) (y.eval Z) - S.X.w702372 S.P * (w850890 (x.eval b) (y.eval b) /
      Module.finrank (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N))| ≤ C * (w756867 x + w756867 y) * S.P.ε * S.X.w702372 S.P

def w881342 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), w285061 dep (w981723 (o097893 dep)) 1

def w511789 : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < w378876 (Fintype.card B) n ε ∧ 0 < w224414 (Fintype.card B) n ε ∧
  ∀ σ, w784673 (Fintype.card B) n ε ≤ σ → ∃ P : w478944, P.A = w378876 (Fintype.card B) n ε * σ ∧
    P.N = ε / w378876 (Fintype.card B) n ε * σ ∧ P.R = w700949 (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.v364617 j (σ ^ 2) ∧ w224414 (Fintype.card B) n ε ≤ P.r * volume.real (w790592 B P.N)

def w367117 : Prop := w154752
def w672865 : Prop := w327390
def w350152 : Prop := w154752 → w420884
def w434206 : Prop := w154752 → w258627
def w438967 : Prop := w154752 → w805905
def w386237 : Prop := w805905 → w069973
def w938352 : Prop := w420884 → w821714
def w415613 : Prop := w258627 → w427501
def w015075 : Prop := w821714 → w427501 → w978796
def w030406 : Prop := w978796 → w805905 → w069973 → w300378
def w123480 : Prop := w978796 → w821714 → w069973 → w649467
def w405530 : Prop := w327390 → w300378 → w649467 → w978796 → w821714 → w881342

end w439130.E.w497490
