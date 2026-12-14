import P.M56484
import P.M57832
import P.M61107

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803
open w357961.w560388 (w689164 w213904 w816080)

section w257812
variable {ι : Type} (dep : ι → ℕ)

abbrev w036615 : Type := w560388.w846893.v973332 dep
def w036615.v153197 {dep : ι → ℕ} (β : w036615 dep) : ι := β.1.1
def w036615.v879376 {dep : ι → ℕ} (β : w036615 dep) : ℕ := β.1.2
abbrev w536022 : Type := w036615 dep × Bool

def v099498 {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : w536022 dep → M) : w536022 dep → M
  | (β, false) => E (β, false) + y (w036615.v153197 β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : w036615 dep → ℝ≥0) : w536022 dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = w036615.v879376 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def o097893 [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : w036615 dep => w036615.v153197 β ∈ T).card

structure v995607 (V : Type) where
  y : V
  s : w036615 dep → ℝ≥0
  t : w036615 dep → ℝ≥0
  β : ℝ

variable {dep}
def v995607.map {V V' : Type} (f : V → V') (x : v995607 dep V) : v995607 dep V' := ⟨f x.y, x.s, x.t, x.β⟩
def v995607.v010796 {V : Type} (x : v995607 dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def w616971 [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : w080701.w630197 p} {n : ℕ}
    (ζ : w075803.w745122 W n) (E : w536022 dep → w080701.w131897 → ZMod (p ^ n)) (σ : ℝ)
    (x : v995607 dep (ι → ZMod (p ^ n))) :
    W.M.Sub Unit :=
  (ζ (v099498 dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def w984794 {V V' : Type} (f : V → V') : w667447 ι V → w667447 ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace w816080
variable (dep) (s : w816080) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
def w907786 (β : w036615 dep) (α : ℝ) : v995607 dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def v036057 (ω : ι → ℝ≥0) (γ : ℝ) : v995607 dep V := ⟨0, 0, fun β => ω (w036615.v153197 β), γ * s.N⟩
def w305471 (z : V) (T : Finset ι) (θ : ℝ) : v995607 dep V :=
  ⟨z, fun β => if w036615.v153197 β ∈ T then 1 else 0, 0, o097893 dep T * s.A - θ * s.N⟩
def w142726 (β : w036615 dep) : w689164 (v995607 dep V) := .atom (w907786 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩
def M : w689164 (v995607 dep V) :=
  match (Finset.univ : Finset (w036615 dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .v978533 (w142726 dep s β) (l.map (w142726 dep s))
def v129527 : w689164 (v995607 dep V) :=
  M dep s ⊓ .v350108 (.atom (v036057 dep s 1 1)) ((Finset.univ : Finset (w036615 dep)).toList.map fun β =>
    .atom (w907786 dep β (s.A + s.ε * s.N)))
def S : w667447 ι V → w689164 (v995607 dep V)
  | .t z T θ => (M dep s ⊓ .atom (w305471 dep s z T θ)) ⊔ v129527 dep s
  | .c ω γ => (M dep s ⊓ .atom (v036057 dep s ω γ)) ⊔ v129527 dep s
end w816080
end w257812

section w178017
variable {ι : Type}

def v732368 (R : w913560) (τ : ι → ℝ≥0) (x : ι → v998482) : Prop :=
  ∀ l, R.v860484 (x l) ∧ R.v115716 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def w428059 (R : w913560) (x : ι → v998482) : Prop :=
  ∀ l, R.v860484 (x l) ∧ R.v115716 (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
def w783352 (i m : ℕ) (x : ι → v998482) : ι → ZMod m := fun l => (x l i : ZMod m)

variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
structure w671627 (X : w213904) (R : w913560) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : w694147 𝔏]
  val : v995607 dep (ι → v998482) → 𝔏
  Tight : (ι → v998482) → Set 𝔏
  w899098 : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, v732368 R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : w036615 dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  w071996 : ∀ x : v995607 dep (ι → v998482), v732368 R τ x.y → x.v010796 → val x ∈ Tight x.y
  w997409 : ∀ x : v995607 dep (ι → v998482), w428059 R x.y → x.v010796 → val x ∈ Tight 0
  w698216 : ∀ z, v732368 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  w372948 : ∀ z, v732368 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  w101339 : ∀ u g S S', (v921748.fin u).v364617 R → 0 ≤ g → w899098 u g S S' ≤
      (v921748.fin u).depth R * g * w919496.rel S S'
  w699220 : ∀ u g S S' S'', (v921748.fin u).v364617 R → 0 ≤ g → w899098 u g S S'' ≤ w899098 u g S S' + w899098 u g S' S''
  w315026 : ∀ u g z S', (v921748.fin u).v364617 R → 0 ≤ g → v732368 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    w899098 u g (S₁ ⊔ S₂) S' ≤ w899098 u g S₁ S' + w899098 u g S₂ S'
  w144267 : ∀ u g z S, (v921748.fin u).v364617 R → 0 ≤ g → v732368 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    w899098 u g S (S₁ ⊓ S₂) ≤ w899098 u g S S₁ + w899098 u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (v921748.fin u).v364617 R → 0 < (v921748.fin u).depth R →
      2 * (v921748.fin u).depth R < τ l →
    0 ≤ g → v732368 R τ z → z l = w220534 u → (∀ b, s b = if w036615.v153197 b = l then 1 else 0) →
    w899098 u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  w764300 : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0)
      (γ : ℝ) S K,
    (∀ f, (v921748.fin (u f)).v364617 R ∧ 0 ≤ g f) →
        Pairwise (fun f f' => (v921748.fin (u f)).w712102 R (.fin (u f'))) →
    v732368 R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z →
        K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (w036615.v153197 β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (w036615.v153197 β), γ⟩ ≤ K →
    (∑ f, (v921748.fin (u f)).depth R * g f - γ) * w919496.rel S K ≤ ∑ f, w899098 (u f) (g f) S K
  W : ∀ P : Nat.Primes, w080701.w630197 P
  ζ : ∀ p : ℕ × Nat.Primes, w745122 (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, w536022 dep → w080701.w131897 → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.w113581, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ w080701.w369767 fun ω α => E p α ω
  w641148 : Tendsto σ R.w113581 atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.w113581, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : w689164 (v995607 dep (ι → v998482)), x.v783589 (fun a => v732368 R τ a.y ∧ a.v010796) →
    x'.v783589 (fun a => v732368 R τ a.y ∧ a.v010796) →
    Tendsto (fun p : ℕ × Nat.Primes => w919496.rel
        ((x.map (v995607.map (w783352 p.1 _))).eval (w616971 (ζ p) (E p) (σ p)))
      ((x'.map (v995607.map (w783352 p.1 _))).eval (w616971 (ζ p) (E p) (σ p)))) R.w113581
      (𝓝 (w919496.rel (x.eval val) (x'.eval val)))

attribute [instance] w671627.rk

variable {dep}
def w671627.eval {X : w213904} {R : w913560} {τ : ι → ℝ≥0} (W : w671627 dep X R τ) (s : w816080)
    {V : Type} (Y : V → ι → v998482)
    (x : w689164 (w667447 ι V)) : W.𝔏 :=
  (x.v011456 fun a => w816080.S dep s (w984794 Y a)).eval W.val
end w178017

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : w080701.w630197 p} {n : ℕ}
def w634623 (s : w816080) (ζ : w075803.w745122 W n) (E : w536022 dep → w080701.w131897 → ZMod (p ^ n)) (σ : ℝ)
    {V : Type}
    (y : V → ι → ℤ) (x : w689164 (w667447 ι V)) : W.M.Sub Unit :=
  (x.v011456 fun a => w816080.S dep s (w984794 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
      (w616971 ζ E σ)
def w845683 (s : w816080) (ζ : w075803.w745122 W n) (E : w536022 dep → w080701.w131897 → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  w919496.rel ((w816080.M dep s (V := ι → ZMod (p ^ n))).eval (w616971 ζ E σ))
      ((w816080.v129527 dep s (V := ι → ZMod (p ^ n))).eval (w616971 ζ E σ))
end Mod

end w439130.G
