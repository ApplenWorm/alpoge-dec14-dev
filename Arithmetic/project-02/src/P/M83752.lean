import P.M35317

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)
open w439130.E.w816080 (w544844 w660530)
open w439130.G (w036615 w536022)

section
variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure w240415 : Prop where
  w825512 : ∀ l, 1 ≤ v153280 K τ l ∧ v153280 K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ v153280 K τ l ∧ v153280 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  top_mem : ∀ l, v153280 K τ l ≤ top K τ l ∧ K.r₀ ≤ top K τ l ∧ top K τ l ≤ K.Q ^ 13 + 1 ∧
    (3 * K.x ≤ v153280 K τ l * K.L → top K τ l = v153280 K τ l)
  w917227 : ∀ β β' i i', i ≤ top K τ (G.w036615.v153197 β) → i' ≤ top K τ (G.w036615.v153197 β') → w473205 K dep τ β i = w473205 K dep τ β' i' →
    β = β' ∧ i = i'
  w799081 : ∀ β β' i, w473205 K dep τ β i ≠ .inr (β', true)
  w077677 : ∀ x : w001217 K dep, (x.2 : ℕ) < top K τ (G.w036615.v153197 x.1) → w473205 K dep τ x.1 (top K τ (G.w036615.v153197 x.1) - x.2) = .inl x
  w146306 : ∀ β i (x : w001217 K dep), i ≤ top K τ (G.w036615.v153197 β) → w473205 K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.w036615.v153197 β)
  w839370 : ∀ β i, i ≤ top K τ (G.w036615.v153197 β) → v115716 K dep τ (w473205 K dep τ β i) = K.w085161 + i * K.L
  w711915 : ∀ β i j, i ≤ top K τ (G.w036615.v153197 β) → w656684 K dep τ (w473205 K dep τ β i, j) = w544844 (G.w036615.v879376 β) i j
  w005769 : ∀ β j, v604374 K dep τ (v929462 K dep τ (β, false), j) = w544844 (G.w036615.v879376 β) (top K τ (G.w036615.v153197 β)) j
  w903596 : ∀ (β : w036615 dep) i, w004246 (w544844 (n := n) (G.w036615.v879376 β) (i + 1)) (w544844 (G.w036615.v879376 β) i)
  kind : (∀ β i, i < top K τ (G.w036615.v153197 β) → v190655.int (w473205 K dep τ β i) = true) ∧
    ∀ α, v190655.int (v929462 K dep τ α) = v190655.int α
  w999859 : Function.Injective (v929462 K dep τ)
  w806920 : ∀ ω, (∀ α j, w767357 K dep τ ω (v929462 K dep τ α, j) = w456816 K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (v929462 K dep τ) → w767357 K dep τ ω x = 0
  card : Fintype.card (w529675 K dep) ≤ K.Q ^ 15 ∧ Fintype.card (w001217 K dep) ≤ K.Q ^ 15 ∧ Fintype.card (w536022 dep) ≤ K.Q ^ 15
  size : ∀ x, K.v074912 (v190655.int x) (v115716 K dep τ x) ∧ K.w922789 ≤ v115716 K dep τ x
  sum : ∑ x, (w959806 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (w656684 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (w456816 K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure w390995 : Prop where
  w727057 : ∀ z v, w642389 K dep τ z v ∘ Prod.map (v929462 K dep τ) id = w093002 K dep z (v ∘ Prod.map (v929462 K dep τ) id)
  w813223 : ∀ y v x c, w950052 K dep y v (.inl x, c) = v (.inl x, c)
  w598444 : ∀ u y v, (∀ l I, I ≠ ∅ → y l I = 0) → w812860 (w318681 K dep τ u) (w950052 K dep y v) ∘ Prod.map (v929462 K dep τ) id =
    w093002 K dep (fun l I => y l I * u ^ top K τ l) (w812860 (w318681 K dep τ u) v ∘ Prod.map (v929462 K dep τ) id)
  w502971 : ∀ u β, ∃ f : (w001217 K dep → ℤ) → ℤ, ∀ v, w318681 K dep τ u v (v929462 K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ top K τ (G.w036615.v153197 β) * v (.inr (β, false))
structure w915377 : Prop where
  w076362 : w113447 K.S (v604374 K dep τ) (w656684 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * w113447 K.S (v604374 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  w063727 : ∀ ω, w113447 K.S (w456816 K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  w325709 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    w113447 K.S (w456816 K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.w036615.v153197 β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  w443029 : ∀ (N : ℕ) (s t : w036615 dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    w113447 K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def w920055 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → w240415 K dep τ
def w094936 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → w390995 K dep τ
def w976163 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → w915377 K dep τ
def w170012 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (N : ℕ) (s t : w036615 dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : w529675 K dep × Fin n → ℝ≥0,
    (∀ α j, a (v929462 K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (v929462 K dep τ) → a x = 0) ∧
    w113447 K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.v818239 (v115716 K dep τ ∘ v929462 K dep τ) (G.wt dep s t) - 2 * K.w485201 10 * K.lam * K.J) ≤
      ℓ * w915440 K.S (fun x => (a x : ℝ)) fun x => (v604374 K dep τ x : ℝ)
def w826191 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → v088177 K dep τ → Nonempty (v162585 K dep τ)
def w808259 {A : v166225} {n : ℕ} (K : v479324 A n) (q : Nat.Primes) (M : A.v129527) : Prop :=
  ∀ (u : A.v129527) (G : ℕ), u ∣ M → w370835 (u ^ G) = G * w370835 u ∧ G * (w370835 u - K.S.w794754) ≤ w691912 q (u ^ G)
def w097616 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (w867326 : List (ι → ℝ≥0)) (M : A.v129527), w867326.length ≤ K.Q → M ≠ 0 →
  w370835 M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), w767388 R q m ∧ w808259 K q M ∧ ∀ ω ∈ w867326, R.v599355 q ω
def w033646 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (q : Nat.Primes) (Z : w529675 K dep × K.C → v936915) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ top K τ (G.w036615.v153197 β) →
    w737117 Z pt (w812860 (w137006 (w473205 K dep τ β (i + 1)) (w473205 K dep τ β i) u)) p δ) →
  w737117 Z pt (w812860 (w318681 K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def w969002 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ), w767388 R q m → R.w348885 q m ∧
  (∀ g : w354531, w932892 (w060389 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.v749107 q m) (R.v749107 q m) ≤ m * (3 * K.w485201 60)) ∧
  w108645 K q (R.v749107 q m)
def w608936 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ) (g : w354531),
  w932892 (w060389 g R.Z) (v987712 (w812860 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) →
  K.S.w888583 R.I₀ R.I R.F g (10 * K.π) 1
def w653397 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ), w767388 R q m → ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.v132842 q).b T (R.v749107 q m) ≤ K.w485201 11 * K.J * w225675 T.w219048 + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
def w983002 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ), w767388 R q m →
  K.S.v494048 R.I (fun y => -A.w781854 q (R.v749107 q m) y) (fun l : Fin K.j₀ => R.h l) (K.w485201 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.w485201 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def w666924 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ), w767388 R q m → w761396 K q (R.v749107 q m) R.F
def w518398 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ), w767388 R q m → w224007 K q (R.v749107 q m) R.F (v115716 K dep τ ∘ v929462 K dep τ)
def w817415 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ), w767388 R q m → w503892 K q (fun l => m * v153280 K τ l) (R.v749107 q m) R.F
def w310860 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ), w767388 R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.v599355 q ω →
  w257245 K q (R.v749107 q m) R.F ω (R.w752587 q m ω)
def w752900 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ), w767388 R q m → ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : w354531),
  (∀ l, ω l ≠ τ l ∨ top K τ l ≠ v153280 K τ l → z l = 0) →
  w932892 (w060389 g R.Z) (v987712 (w642389 K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.w752587 q m ω) (R.w752587 q m ω) ≤ K.w485201 10 * K.J
def w986850 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.w306008 → v088177 K dep τ → ∀ (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ), w767388 R q m → (∀ l, τ l * K.J ≤ (m * v153280 K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * v153280 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → w354531, mv 0 = 1 ∧
  ∀ z, w878527 K q (fun l => m * v153280 K τ l) 2 z → (∀ l, top K τ l ≠ v153280 K τ l → z l = 0) ∧
    w932892 (w060389 (mv z) R.Z) (v987712 (w642389 K dep τ z) R.Z) K.π ∧ w932892 (w060389 (mv z) R.F) (v987712 (w093002 K dep z) R.F) K.π
def w734734 : Prop := ∀ {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → v088177 K dep τ → ∀ (w867326 : List (ι → ℝ≥0)) (M : A.v129527), w867326.length ≤ K.Q → M ≠ 0 →
  w370835 M ≤ K.Q * K.J →
  ∃ a : v235887 K dep τ, w808259 K a.q M ∧ ∀ ω ∈ w867326, (∀ l, ω l = τ l ∨ ω l = 0) → a.w769482 ω

end w439130.w906888.w682013.v992012
