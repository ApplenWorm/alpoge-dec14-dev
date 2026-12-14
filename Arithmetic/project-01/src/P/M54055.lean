import P.M57542

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def v532899 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L),
  ∃ τ A, S.w106374 τ A

def w649985 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L) (τ : w370243 K L)
  (A : Finset K), S.w106374 τ A → ∃ w385834, S.w138053 w385834

def w831177 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L) (τ : w370243 K L)
  (A : Finset K), S.w106374 τ A → S.w558534 τ

def w005260 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L) (τ : w370243 K L)
  (w131897 : L[X][X]), w030724 S.P.m w131897 → 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 < (S.on w131897).card →
  ∃ w213904 : Finset (L × L), w213904.card ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ∧ ∀ z, ev w131897 z = 0 → z ∉ w213904 →
    S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U → S.P.T * S.v641011 τ z ≤ S.Λ.wt

def w709225 : Prop := ∀ (r : ℕ) (T : Finset ℂ), 2 ≤ r → 65 * r ≤ T.card → ∃ a ∈ T, ∃ a' ∈ T, a ≠ a' ∧
  r ≤ (T.filter fun x => ‖x - a‖ ≤ ‖a' - a‖).card ∧ r ≤ (T.filter fun x => 2 * ‖a' - a‖ ≤ ‖x - a‖).card

def w672972 : Prop := ∀ (K : Type) [Field K] [NumberField K] (U : ℝ) (n : ℕ) (T : Finset K), (finrank ℚ K : ℝ) ≤ U →
  120 * U ≤ n → w775258 U n (T : Set K) → T.card < 65 * n ^ 2

def w926895 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L)
  (w385834 w131897 : L[X][X]), S.w138053 w385834 → S.w322395 w385834 w131897 → ∃ ρ, S.w346737 w131897 ρ

def v297605 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L)
  (w385834 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : w370243 K L), S.w227749 w385834 O₁ O₂ ρ₁ ρ₂ →
  ∃ w839332 : Finset L, w839332.card ≤ 3 * S.P.m * S.P.w370372 ∧ ∀ x, x ∉ w839332 → ∀ n, w262278 w385834 (n + 2) x →
    v359527 O₁ O₂ x ∧ (∃ x', v155653 O₁ O₂ x x' ∧ x' ≠ x) ∧ ∀ y ∈ w715738 O₁ x, S.w580189 τ₁ τ₂ ρ₁ (x, y) ∧
      ∀ x' ∈ w715738 (swap O₂) y, S.w580189 τ₁ τ₂ ρ₂ (x', y) ∧ w262278 w385834 n x'

def w209888 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L)
  (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : w370243 K L) (x y x' : L) (i : ℕ), 1 ≤ S.P.m * ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ ≤ S.P.m → i ≤ S.P.m →
  S.w580189 τ₁ τ₂ ρ₁ (x, y) → S.w580189 τ₁ τ₂ ρ₂ (x', y) →
  S.P.E * S.A.hh x ≤ (i + 1) * (12 * S.P.m * S.P.w950745) * S.U →
    S.P.E * S.A.hh x' ≤ (i + 2) * (12 * S.P.m * S.P.w950745) * S.U ∧ S.P.s₀ * S.A.hh x' ≤ S.U ∧
      S.P.T * S.w283051 τ₁ x x' ≤ 2 * S.Λ.wt ∧ S.P.T * S.w283051 τ₂ x x' ≤ 2 * S.Λ.wt

def w608183 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L)
  (w385834 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : w370243 K L), S.w227749 w385834 O₁ O₂ ρ₁ ρ₂ → S.w558534 τ₁ →
  ∃ F : Finset K, F.card ≤ S.P.fail ∧ ∀ x ∈ S.X, x ∉ F → ∃ w056596, S.v232321 O₁ O₂ τ₂ (S.s x) w056596

def w248003 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]) (w056596 : Finset L), w030724 m O₁ → w030724 m O₂ →
  w166291 O₁ * w901615 O₂ ≤ w901615 O₁ * w166291 O₂ → (∀ v ∈ w056596, v359527 O₁ O₂ v ∧ ∀ v', v155653 O₁ O₂ v v' → v' ∈ w056596) →
    ∑ v ∈ w056596, w353116 O₁ O₂ v = 0

def v683949 : Prop := ∀ (L : Type) [Field L] [NumberField L] (O₁ O₂ : L[X][X]) (w056596 : Finset L), w056596.Nonempty →
  (∀ v ∈ w056596, v359527 O₁ O₂ v ∧ (∃ v', v155653 O₁ O₂ v v' ∧ v' ≠ v) ∧ ∀ v', v155653 O₁ O₂ v v' → v' ∈ w056596) →
    ∃ v ∈ w056596, w353116 O₁ O₂ v ≠ 0

def w949068 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (G : L[X]) (T : Finset L) (f : L → L),
  G.natDegree < T.card → (∀ x ∈ T, G.eval x ≠ 0) → (∀ x ∈ T, ∀ a ∈ T, x ≠ a → w (f x - x) < w (x - a)) →
    ∃ x ∈ T, w (G.eval (f x) - G.eval x) < w (G.eval x)

def w727407 : Prop := ∀ (α : Type) (Y : Finset α) (rel : α → α → Prop) (n c : ℕ), 1 ≤ c → 8 * c ≤ n → n ≤ 2 * Y.card →
  (∀ T ⊆ Y, T.card = c + 1 → ∃ x ∈ T, ∃ a ∈ T, x ≠ a ∧ rel x a) →
    n ^ 2 ≤ 64 * c * ((Y ×ˢ Y).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2).card

def w878839 : Prop := ∀ (L ι : Type) [Field L] [NumberField L] (w : FinitePlace L) (p D M ν : ℕ) (I : Finset ι) (t : ι → L),
  p.Prime → w (p : L) < 1 → 1 ≤ M → (∀ i ∈ I, t i ≠ 0) → (∀ i ∈ I, ∀ j ∈ I, (minpoly ℚ (t i / t j)).natDegree ≤ D) →
  (∀ i ∈ I, (I.filter fun j => w (t j) = w (t i)).card ≤ ν) →
    I.card * -Real.log (w (p : L)) ≤ (2 * M + 1) * ν * -Real.log (w (p : L)) + D / M * ∑ i ∈ I, |Real.log (w (t i))|

def w308220 : Prop := ∀ (L : Type) [Field L] [NumberField L] (S : Finset (FinitePlace L)) (t : L),
  ∑ w ∈ S, |Real.log (w t)| ≤ 2 * logHeight₁ t

def w156350 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (w : FinitePlace L)
  (p D M c : ℕ) (Y : Finset K) (P Q : L[X]) (f : K → L), p.Prime → w (p : L) < 1 → 1 ≤ M → finrank ℚ K ≤ D → 1 ≤ c →
  8 * c ≤ Y.card → P.natDegree ≤ c → Q.natDegree ≤ c →
  (∀ x ∈ Y, P.eval (s x) ≠ 0 ∧ Q.eval (s x) ≠ 0 ∧
    w (P.eval (s x) / Q.eval (s x)) ≤ w (P.eval (f x) / Q.eval (f x) - P.eval (s x) / Q.eval (s x))) →
  ∃ a e : K, e ≠ 0 ∧ (Y.card : ℝ) ^ 2 * -Real.log (w (p : L)) ≤ 64 * c * (Y.card * (2 * M + 1) *
    (Y.filter fun x => ¬ v157470 w ![(s x - s a) / s e, 1] ![(f x - s a) / s e, 1] < 1).card * -Real.log (w (p : L)) +
      D / M * ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (s x - s x'))|)

def v014580 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L)
  (w385834 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ), ¬ S.w227749 w385834 O₁ O₂ ρ₁ ρ₂

def v288449 {K L : Type} [Field K] [Field L] (s s' : K →+* L) (X : Finset K) (B : ℕ) : Prop :=
  ∃ a b c e : L, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∧ ∃ X' ⊆ X, X.card ≤ X'.card + B ∧
    ∀ x ∈ X', a * s x * s' x + b * s x + c * s' x + e = 0

def w670005 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : v232698 K L) (w385834 : L[X][X]),
  S.v818032 w385834 → v288449 S.s S.s' S.X (2 * S.P.m * S.P.N)

def w662372 : Prop := ∀ (G : w340002[X][X]) (V : Finset w340002) (n : ℕ), ∃ Y : Finset w340002,
  ∀ (L : Type) [Field L] (j : L →+* w340002), (∀ y ∈ Y, y ∈ j.range) →
    ∃ H : L[X][X], H.map (mapRingHom j) = G ∧ ∀ v, j v ∈ V → w262278 H n v

def v870906 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* w340002) (P : w478944) (U : ℝ) (X : Finset K) (t : K → K),
  finrank ℚ K ^ 2 ≤ P.D → 1 ≤ U → w739545 σ σ' P.p₀ (U / P.Q) →
  (∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : v886155 L P (U * finrank ℚ L), A.w077896 s X t) →
    v288449 σ σ' X (2 * P.m * P.N)

structure w955829 : Prop where
  p1 : w047994
  p2 : w047994 → w260135
  w042049 : w645496
  w523972 : w645496 → w844380
  w405799 : w420963
  w688486 : w047994 → w645496 → w625609
  w682313 : w210908
  w868376 : w047994 → w413376
  w849435 : w210908 → w413376 → w921354
  x1 : w778853
  w838305 : w778853 → w468464
  w862646 : w441309
  w023185 : w468464 → w803503
  w330657 : w260135 → w645496 → w441309 → w803503 → w050044 → w090717 → w544509
  w605979 : w050044
  w552165 : w050044 → w684856
  w400607 : w050044 → w389766
  w439113 : w050044 → w090717
  c1 : w050044 → v739701
  c2 : w050044 → w684856 → v739701 → w171972
  w915672 : w050044 → w171972 → w534748
  w905775 : w790561
  w383179 : w050044 → v739701 → w171972 → w790561 → w998768
  w550517 : w050044 → w930921
  w548892 : w050044 → w570065
  w421463 : w050044 → w684856 → w171972 → w182288
  w564439 : w050044 → w684856 → w978397
  s1 : w645496 → v532899
  s2 : w645496 → w844380 → w625609 → w544509 → w050044 → w389766 → w649985
  w624511 : w645496 → w844380 → w544509 → w050044 → w389766 → w831177
  w886459 : w844380 → w625609 → w544509 → w050044 → w171972 → w534748 → w005260
  w374786 : w709225
  w407511 : w441309 → w803503 → w709225 → w672972
  e1 : w050044 → w684856 → w171972 → w998768 → w930921 → w570065 → w926895
  e2 : w050044 → w684856 → w171972 → w570065 → w182288 → w005260 → v297605
  w694113 : w844380 → w209888
  w033666 : w844380 → v297605 → w209888 → w608183
  w574061 : w050044 → w684856 → w248003
  w727708 : v683949
  w547661 : w949068
  w539007 : w727407
  w566511 : w047994 → w878839
  w924752 : w308220
  w618897 : w645496 → w949068 → w727407 → w878839 → w156350
  w734877 : w047994 → w844380 → w978397 → v532899 → w831177 → w608183 → w248003 → v683949 → w308220 → w156350 → v014580
  w089285 : w420963 → w050044 → w570065 → w926895 → v014580 → w670005
  w995643 : w662372
  key : w050044 → v532899 → w649985 → w670005 → w662372 → v870906

theorem w955829.w421671 (h : w955829) : w921354 ∧ w672972 ∧ v870906 := by
  have p2 := h.p2 h.p1
  have w523972 := h.w523972 h.w042049
  have w688486 := h.w688486 h.p1 h.w042049
  have w023185 := h.w023185 (h.w838305 h.x1)
  have b := h.w552165 h.w605979
  have c := h.w400607 h.w605979
  have w330657 := h.w330657 p2 h.w042049 h.w862646 w023185 h.w605979 (h.w439113 h.w605979)
  have c1 := h.c1 h.w605979
  have c2 := h.c2 h.w605979 b c1
  have w548892 := h.w548892 h.w605979
  have s1 := h.s1 h.w042049
  have w886459 := h.w886459 w523972 w688486 w330657 h.w605979 c2 (h.w915672 h.w605979 c2)
  have w033666 := h.w033666 w523972 (h.e2 h.w605979 b c2 w548892 (h.w421463 h.w605979 b c2) w886459) (h.w694113 w523972)
  have w734877 := h.w734877 h.p1 w523972 (h.w564439 h.w605979 b) s1 (h.w624511 h.w042049 w523972 w330657 h.w605979 c) w033666 (h.w574061 h.w605979 b) h.w727708 h.w924752
    (h.w618897 h.w042049 h.w547661 h.w539007 (h.w566511 h.p1))
  have e1 := h.e1 h.w605979 b c2 (h.w383179 h.w605979 c1 c2 h.w905775) (h.w550517 h.w605979) w548892
  exact ⟨h.w849435 h.w682313 (h.w868376 h.p1), h.w407511 h.w862646 w023185 h.w374786,
    h.key h.w605979 s1 (h.s2 h.w042049 w523972 w688486 w330657 h.w605979 c) (h.w089285 h.w405799 h.w605979 w548892 e1 w734877) h.w995643⟩

end w018216.v568754
