module

public import P.M41727

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803

abbrev w453802 := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  w689164 (w667447 (w300491 (ZMod (p ^ n)))) → w689164 (w667447 (w300491 (ZMod (p ^ n)))) → ℝ
abbrev w213904 := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ), w745122 W n → ℝ → Prop

def v122109 : Finset (Fin 7) := {0, 1, 4, 5, 6}
def sig {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : w300491 A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]
def w660062 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : w300491 A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
def w623496 (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
def up (A : Type) [IntCast A] (x : w689164 (w667447 (w300491 ℤ))) : w689164 (w667447 (w300491 A)) :=
  x.map (w667447.map fun z l => (z l : A))

structure w016332 where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  w230125 : ℝ≥0
  w683657 : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  w353116 : ℝ

namespace w016332
variable (c : w016332)
def w649723 : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def w₁ : Fin 7 → ℝ≥0 := ![c.w230125, c.w683657, 0, 0, 0, 0, 0]
def w₂ : Fin 7 → ℝ≥0 := ![c.w230125, c.w683657, c.w230125, c.w683657, 0, 0, 0]
def h {V : Type} : w689164 (w667447 V) := .atom (.c w649723 c.θ)
def o (γ : ℝ) : w689164 (w667447 (w300491 ℤ)) := .atom (.t 0 {6} γ)
def a (v : Fin 3) (e : ℕ) : w689164 (w667447 (w300491 ℤ)) :=
  .v350108 (.atom (.t (sig v e 0) v122109 (5 * c.θ))) ((w623496 3 c.B).map fun z => .atom (.t (sig v e z) v122109 (5 * c.θ)))
def d (v : Fin 3) : w689164 (w667447 (w300491 ℤ)) :=
  .v350108 (.atom (.t (w660062 v 0) Finset.univ (3 * c.θ)))
    ((w623496 2 c.B).map fun z => .atom (.t (w660062 v z) Finset.univ (3 * c.θ)))
open Classical in
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
def k₁ : w689164 (w667447 (w300491 ℤ)) :=
  .v350108 (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
def k₂ : w689164 (w667447 (w300491 ℤ)) :=
  .v350108 (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))

structure w872074 (D : w453802) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : w300491 (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  w778808 : ∀ (z z' : w300491 (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  w295892 : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) v122109 (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  w319780 : ∀ v z, D p c.n N (.atom (.t (w660062 v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  w962678 : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.w353116 ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end w016332

def w090859 (D : w453802) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (w230125 w683657 : ℝ≥0), 1 ≤ r₀ → w230125 ≤ 3 / 5 → 1 / 2 ≤ w683657 → w683657 ≤ 3 / 5 →
    ∃ (c : w016332) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.w230125 = w230125 ∧ c.w683657 = w683657 ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.w353116 ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((w230125 + w683657) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.w872074 D p N

def w664789 (X : w213904) (D : w453802) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (w689164 (w667447 V) × w689164 (w667447 V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.v783589 w667447.v364617 ∧ q.2.v783589 w667447.v364617) → 0 < η →
    ∃ (s : w816080) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w745122 W n) (σ : ℝ)
      (E : w536022 n → w131897 → ZMod (p ^ n)) (y : V → w300491 (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → w369767 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : w689164 (v995607 (w300491 (ZMod (p ^ n))) n) => x.eval (w616971 ζ E σ)
      let w046085 := w919496.rel (val (s.M n)) (val (s.v129527 n))
      v₀ ≤ w046085 ∧ ∀ q ∈ 𝒲,
        |w919496.rel (val ((q.1.map (w667447.map y)).v011456 (s.S n))) (val ((q.2.map (w667447.map y)).v011456 (s.S n))) -
          w046085 * D p n (s.N * σ) (q.1.map (w667447.map y)) (q.2.map (w667447.map y))| ≤ η * w046085

def w668408 (R : w913560) (τ : Fin 7 → ℝ≥0) (x : w300491 v998482) : Prop :=
  ∀ l, R.v860484 (x l) ∧ R.v115716 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l

def v163401 (i m : ℕ) (x : w300491 v998482) : w300491 (ZMod m) := fun l => (x l i : ZMod m)

structure w380013 (X : w213904) (R : w913560) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : w694147 𝔏]
  val : v995607 (w300491 v998482) R.n → 𝔏
  Tight : w300491 v998482 → Set 𝔏
  w899098 : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, w668408 R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : w036615 R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  w071996 : ∀ x : v995607 (w300491 v998482) R.n, w668408 R τ x.y → x.v010796 → val x ∈ Tight x.y
  w698216 : ∀ z, w668408 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  w372948 : ∀ z, w668408 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  w968830 : ∀ y : w300491 ℤ, Tight (fun l => (y l : v998482)) = Tight 0
  w101339 : ∀ u g S S', (v921748.fin u).v364617 R → 0 ≤ g → w899098 u g S S' ≤ (v921748.fin u).depth R * g * w919496.rel S S'
  w699220 : ∀ u g S S' S'', (v921748.fin u).v364617 R → 0 ≤ g → w899098 u g S S'' ≤ w899098 u g S S' + w899098 u g S' S''
  w315026 : ∀ u g z S', (v921748.fin u).v364617 R → 0 ≤ g → w668408 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    w899098 u g (S₁ ⊔ S₂) S' ≤ w899098 u g S₁ S' + w899098 u g S₂ S'
  w144267 : ∀ u g z S, (v921748.fin u).v364617 R → 0 ≤ g → w668408 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    w899098 u g S (S₁ ⊓ S₂) ≤ w899098 u g S S₁ + w899098 u g S S₂
  con : ∀ u g z s β, (v921748.fin u).v364617 R → 0 < (v921748.fin u).depth R → 2 * (v921748.fin u).depth R < τ 6 → 0 ≤ g → w668408 R τ z →
    z 6 = w220534 u → (∀ b, s b = if w036615.v153197 b = 6 then 1 else 0) → w899098 u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  w764300 : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (v921748.fin (u f)).v364617 R ∧ 0 ≤ g f) → Pairwise (fun f f' => (v921748.fin (u f)).w712102 R (.fin (u f'))) →
    w668408 R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.v153197, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.v153197, γ⟩ ≤ K →
    (∑ f, (v921748.fin (u f)).depth R * g f - γ) * w919496.rel S K ≤ ∑ f, w899098 (u f) (g f) S K
  W : ∀ P : Nat.Primes, w080701.w630197 P
  ζ : ∀ p : ℕ × Nat.Primes, w745122 (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, w536022 R.n → w131897 → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.w113581, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ w369767 fun ω α => E p α ω
  w641148 : Tendsto σ R.w113581 atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.w113581, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : w689164 (v995607 (w300491 v998482) R.n), x.v783589 (fun a => w668408 R τ a.y ∧ a.v010796) →
    x'.v783589 (fun a => w668408 R τ a.y ∧ a.v010796) →
    Tendsto (fun p : ℕ × Nat.Primes => w919496.rel ((x.map (v995607.map (v163401 p.1 _))).eval (w616971 (ζ p) (E p) (σ p)))
      ((x'.map (v995607.map (v163401 p.1 _))).eval (w616971 (ζ p) (E p) (σ p)))) R.w113581 (𝓝 (w919496.rel (x.eval val) (x'.eval val)))

attribute [instance] w380013.rk

def w291391 (X : w213904) : Prop :=
  ∀ (R : w913560) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (w380013 X R τ)

end w357961.w560388
