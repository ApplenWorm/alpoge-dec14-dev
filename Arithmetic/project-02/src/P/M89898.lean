import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704
open scoped Classical

section

variable {F E K : Type} [Field F] [Algebra F w687479] [Field E] [NumberField E] [Algebra E w687479] [Field K]
  [Algebra w687479 K] {n N : ℕ} (C : w209440 F K n) (X : Frame w687479 K) (m : ℕ) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E)

structure v468383 : Prop where
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : w687479 →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    w837924 C X σ m (∑ j, up (γ v i j) • f j)
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue w687479 ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    w070328 V v' → w483372 X V m (∑ j, up (γ' v i j) • f j)
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

def w907786 : ℝ :=
  ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det)

variable (g n₀ n₁ N₀ : ℕ) {s r : ℕ} (b : Fin s → w687479) (u : Fin r → Fin s → w687479) (e : ∀ w, Fin (dim g w) → K)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F)

def w839363 (v : AbsoluteValue w687479 ℝ) (y : ℝ) : Prop := (2 * g - 2) * v798554 v b u r ≤ y ∨
  v (N₀.factorial : w687479) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ), 0 ≤ θ ∧ v692232 v X b n₀ n₁ (v481252 e (c ν)) (up q) ν u 0 θ ∧
    (2 * g - 2) * (θ + v798554 v b u r - v798554 v b u 1) + 3 * ν * v918804 v (up q) ≤ y

def w199237 (h : ℝ) : Prop := q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ h ∧
  ∀ k, ∀ w ∈ v673867 n₀ n₁, (c k w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c k w i j)) ≤ h

end

def w295025 : Prop := w147547 fun F K _ _ _ _ _ _ C => ∀ (g n₀ n₁ N₀ s : ℕ) (X : Frame w687479 K) (b : Fin s → w687479)
  (e : ∀ w, Fin (dim g w) → K) (A₀ : ℝ), v721114 C g n₀ n₁ N₀ X b e A₀ → w566199 C X b N₀ ∧
    v970510 F X b (v673867 n₀ n₁) e N₀ (finrank ℚ F * (finrank ℚ F * (A₀ * (C.H + 1))))
def w191198 : Prop := w110534 → w295025

def w894451 : Prop := w350983 fun K _ _ X _ b => ∀ (v : AbsoluteValue w687479 ℝ) (m r : ℕ) (f : Fin r → K)
  (γ : Matrix (Fin r) (Fin r) w687479) (A : ℝ), 0 < m → 0 ≤ A → (∀ j, f j ∈ X.R m 0) →
  (∀ i (Q : w877358 w687479 K), Q.v494659 0 X.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ v (Q.val X.x - b j)) →
    v (Q.val (∑ j, γ i j • f j)) * ρ ^ m ≤ A) → ∀ Q : Fin r → w877358 w687479 K, (∀ j, (Q j).v494659 0 X.x) →
    v γ.det * w881399 v X b m f Q ≤ r.factorial * A ^ r ∧ (IsNonarchimedean v → v γ.det * w881399 v X b m f Q ≤ A ^ r)
def w733053 : Prop := w325526 → w440041 → w894451

def v141759 : Prop := ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, w147547 fun _ K _ _ _ _ _ _ C => w066914 fun E _ _ _ =>
  w066914 fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  w231743 E ≤ w231743 E' → w566199 C Y b N₀ → (∀ j, f j ∈ X.R m 0) → v468383 C X m f γ γ' → ∃ l : AbsoluteValue w687479 ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → w877358 w687479 K, (∀ j, (Q j).v494659 0 Y.x) →
      Real.exp (l v) * w881399 v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (w907786 γ γ' / finrank ℚ E - A) ≤ T.v333875 l
def w620573 : Prop := w110534 → w727153 → w894451 → v141759

def w232621 : Prop := ∀ d N₀ : ℕ, ∃ A : ℝ, 0 ≤ A ∧ w147547 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : v185051 F)
  (X : Frame w687479 K) (s r g n₀ n₁ : ℕ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℕ), w566199 C X b N₀ → w878740 F b u η → w236986 w687479 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (e w j)) →
  v970510 F X b (v673867 n₀ n₁) e N₀ B → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, w163250 C X g l ν ∧ 3 * ν ≤ R l) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    w199237 g n₀ n₁ c q (A * (B + ht b + v341924 F + 1)) ∧ ∀ (v : AbsoluteValue w687479 ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) → w839363 X g n₀ n₁ N₀ b u e c q v
        (t * (R l * v558972 l + (2 * g - 2) * (P.w444202 l - Real.log (l N₀.factorial))))
def w587577 : Prop := w110534 → w922262 → w216880 → w232621

def w461053 : Prop := w066914 fun F _ _ _ => w066914 fun E _ _ _ => ∀ (P : v185051 F) (T : Ext E) (D : w098372 F T)
  (R : FinitePlace F →₀ ℕ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue w687479 ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * v558972 (D.fin v) + χ * (P.w444202 (D.fin v) - Real.log (D.fin v n)))) ∧
    T.v333875 y ≤ finrank ℚ E * ((R.sum (fun l k => k * v558972 l) + χ * v341924 F) / finrank ℚ F + χ * Real.log n + a)
def w724601 : Prop := w110534 → w461053

def Core : Prop := ∀ g d N₀ : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, w147547 fun F K _ _ _ _ _ _ C =>
  w066914 fun E _ _ _ => ∀ (X Y : Frame w687479 K) (n₀ n₁ s r : ℕ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℕ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), w231743 F ≤ w231743 E → finrank ℚ F ≤ d →
  w236986 w687479 K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → C.v542217 F X.x → v721114 C g n₀ n₁ N₀ Y b e A₀ →
  w878740 F b u η → w076759 g n₀ n₁ N₀ m Y b e u ε B →
  (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, w163250 C X g l ν ∧ 3 * ν ≤ R l) → Submodule.span w687479 (.range f) = X.R m 0 →
  v468383 C X m f γ γ' → w907786 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * v558972 l) + (2 * g - 2) * v341924 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + v341924 F + 1))
def w228006 : Prop := w110534 → w922262 → w727153 → w295025 → v141759 → w232621 → w461053 → Core

end w439130.w893729.v010040
