module
public import P.M59972
public import P.M84161

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

structure w865716 (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) where
  q₀ : Nat.Primes
  e : ℕ
  n : ℕ
  N : ℕ
  B₀ : ℕ
  R' : ℕ
  [w130094 : NeZero B₀]
  [w902297 : NeZero R']
  π : ℕ → 𝓞 L
  w212115 : ℝ
  law : w358406 b c
  w473216 : 1 ≤ e
  w992280 : 1 ≤ w212115
  w671160 : ∀ k, NumberField.house (π k : L) ≤ w212115
  le_u : c ^ 4 * w212115 ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ)
  w761746 : c ^ 4 * w212115 * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)
  w680596 : (q₀ : ℕ) ^ e ∣ B₀
  X : (k : ℕ) → w131897 → w778835 D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)
  Z : w131897 → w778835 D B₀
  R : w131897 → w778835 D ((q₀ : ℕ) ^ (2 * e * n) * R')
  w007812 : ℕ → w131897 → w778835 D ((q₀ : ℕ) ^ (2 * e * n) * R')
  w065886 : ℕ → w131897 → w778835 D B₀
  w405995 : w369767 fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (w007812 j ω, w065886 j ω))

namespace w865716
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

attribute [instance] w865716.w130094 w865716.w902297

abbrev u : ℕ := (G.q₀ : ℕ) ^ G.e
abbrev s : ℕ := (G.q₀ : ℕ) ^ (2 * G.e)
abbrev S : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n)
abbrev M (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * (G.n - k)) * G.B₀
abbrev w990750 (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
abbrev w005243 : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'

instance w978705 (k : ℕ) : NeZero (G.M k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance w463032 (k : ℕ) : NeZero (G.w990750 k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance w792689 : NeZero G.w005243 := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩

theorem w892916 : 0 < G.B₀ := Nat.pos_of_ne_zero (NeZero.ne _)

def v911147 (k : ℕ) : 𝓞 L := ∏ j ∈ Finset.Ico k G.n, G.π j

def v641011 : 𝓞 L := ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * G.v911147 k

def w705506 : ℕ → w131897 → 𝓞 L
  | 0 => fun ω => w136914 b (G.Z ω)
  | j + 1 => fun ω => w136914 b (w909024 b (G.M (G.n - (j + 1)))
      (w136914 b (G.X (G.n - (j + 1)) ω) + (G.s : 𝓞 L) * w705506 j ω))

def w641148 (k : ℕ) : w131897 → 𝓞 L := G.w705506 (G.n - k)

def w698976 (top : w131897 → 𝓞 L) : ℕ → w131897 → 𝓞 L
  | 0 => top
  | j + 1 => fun ω => w136914 b (w909024 b (G.w990750 (G.n - (j + 1)))
      (w136914 b (G.X (G.n - (j + 1)) ω) + G.π (G.n - (j + 1)) * w698976 top j ω))

def small (top : w131897 → 𝓞 L) (k : ℕ) : w131897 → 𝓞 L := G.w698976 top (G.n - k)

def w299127 (k j : ℕ) : w131897 → 𝓞 L := if j < k then fun ω => w136914 b (G.X j ω) else G.w641148 j

def w603930 (c₀ : ℤ) : w131897 → 𝓞 L := fun ω => (c₀ : 𝓞 L) * w136914 b (G.R ω)

def w143513 (c₀ : ℤ) (k j : ℕ) : w131897 → 𝓞 L :=
  if j < k then fun ω => w136914 b (G.X j ω) else if j = G.n then fun ω => w136914 b (G.R ω) else G.small (G.w603930 c₀) j

end w865716
end w883580.Field
