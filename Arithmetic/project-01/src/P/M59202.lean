import P.M98206
import P.M95339

namespace w217432

open Height Polynomial

inductive v425721
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : v425721)
  | mul (a b : v425721)
  | neg (a : v425721)
  | inv (a : v425721)

inductive w651995
  | eq (a b : v425721)
  | base (a : v425721)
  | int (a : v425721)
  | not (φ : w651995)
  | and (φ ψ : w651995)
  | ex (φ : w651995)
  | w876644 (l : List ℕ) (φ : w651995)

def v425721.v775217 : v425721 → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.v775217 b.v775217)
  | mul a b => Nat.pair 3 (Nat.pair a.v775217 b.v775217)
  | neg a => Nat.pair 4 a.v775217
  | inv a => Nat.pair 5 a.v775217

def w651995.v775217 : w651995 → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.v775217 b.v775217)
  | base a => Nat.pair 1 a.v775217
  | int a => Nat.pair 2 a.v775217
  | not φ => Nat.pair 3 φ.v775217
  | and φ ψ => Nat.pair 4 (Nat.pair φ.v775217 ψ.v775217)
  | ex φ => Nat.pair 5 φ.v775217
  | w876644 l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.v775217)

def v425721.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : v425721 → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def w651995.v795985 (p : ℕ) [Fact p.Prime] : w651995 → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.v795985 p v
  | and φ ψ, v => φ.v795985 p v ∧ ψ.v795985 p v
  | ex φ, v => ∃ x, φ.v795985 p fun i => Nat.casesOn i x v
  | w876644 l φ, v => φ.v795985 p fun i => v (l.getD i 0)

abbrev w262670 := ∀ (p : ℕ) [Fact p.Prime], w340002 →+* PadicAlgCl p

structure w618655 [Primcodable w340002] (e : w262670) : Prop where
  add : Computable₂ fun a b : w340002 => a + b
  mul : Computable₂ fun a b : w340002 => a * b
  conj : ComputablePred fun x : List w340002 × List w340002 => ∃ g : RingAut w340002, x.1.map g = x.2
  frob : ComputablePred fun x : (ℕ × ℕ) × List w340002 × List w340002 => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut w340002), w963085 (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List w340002 => ∃ (_ : Fact x.1.1.Prime) (φ : w651995),
    φ.v775217 = x.1.2 ∧ φ.v795985 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def w199237 (b : ℕ) : Set w340002 :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

def v750849 {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → w651995, Computable (fun a => (φ a).v775217) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).v795985 p v

end w217432
