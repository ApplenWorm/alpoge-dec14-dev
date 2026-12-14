import P.M73817
import P.M92074

namespace w823596

open w823596.K MvPolynomial

abbrev w048350 : Type := integralClosure ℤ w340002

def w429736 {α β : Type} [Primcodable α] (d : α → β) (P : β → Prop) : Prop :=
  ∃ T : α → Prop, REPred T ∧ (∃ a, T a) ∧ ∀ a, T a → P (d a)

section
variable {α β : Type} [Primcodable α] {d : α → β} {P Q : β → Prop}

theorem w429736.v651521 (h : w429736 d P) : ∃ b, P b :=
  let ⟨_, _, ⟨a, h₁⟩, h₂⟩ := h
  ⟨d a, h₂ a h₁⟩

theorem w429736.mono (h : w429736 d P) (k : ∀ b, P b → Q b) : w429736 d Q :=
  let ⟨T, h₁, h₂, h₃⟩ := h
  ⟨T, h₁, h₂, fun a t => k _ (h₃ a t)⟩

theorem w429736.v382633 (h : REPred fun a => P (d a)) (k : ∃ a, P (d a)) : w429736 d P :=
  ⟨_, h, k, fun _ => id⟩

theorem w429736.val (a : α) (h : P (d a)) : w429736 d P :=
  ⟨(· = a), (w686899.w432057 Computable.id (Computable.const a)).to_re, ⟨a, rfl⟩, fun _ e => e ▸ h⟩

end

variable [Primcodable w340002]

class w717198 (R : Type) [CommRing R] [Algebra R w340002] where
  w685942 : ℕ → R
  surj : Function.Surjective w685942
  comp : Computable fun n => algebraMap R w340002 (w685942 n)
  inj : Function.Injective (algebraMap R w340002)

export w717198 (w685942)

noncomputable instance : w717198 w340002 where
  w685942 n := (Encodable.decode n).getD 0
  surj x := ⟨Encodable.encode x, by simp⟩
  comp := Computable.option_getD Computable.decode (Computable.const 0)
  inj := fun _ _ h => h

variable {R : Type} [CommRing R] [Algebra R w340002] [w717198 R]

def v888235 {Ω : Type} [Field Ω] (e : R →+* Ω) (v : ℕ → Ω) (i : ℕ) : Ω :=
  if i % 2 = 0 then v (i / 2) else e (w685942 (i / 2))

section
variable {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] (e : ∀ i, R →+* Ω i) {A ι : Type}
  [Primcodable A]

def w062698 (F : A → ∀ i, (ℕ → Ω i) → Ω i) : Prop :=
  ∃ t : A → v425721, Computable (fun a => (t a).v775217) ∧ ∀ a i v, F a i v = (t a).eval (v888235 (e i) v)

def w196953 (P : A → ∀ i, (ℕ → Ω i) → Prop) : Prop :=
  ∃ φ : A → w651995, Computable (fun a => (φ a).v775217) ∧
    ∀ a i v, P a i v ↔ (φ a).w165908 ∅ ∅ (v888235 (e i) v)

def w193074 (F : A → ∀ i, (ι → Ω i) → Ω i) : Prop :=
  ∀ n : ι → ℕ, w062698 e fun a i v => F a i fun k => v (n k)

def w895075 (P : A → ∀ i, (ι → Ω i) → Prop) : Prop :=
  ∀ n : ι → ℕ, w196953 e fun a i v => P a i fun k => v (n k)

end

abbrev w588642 {Ω : Type} [Field Ω] (e : R →+* Ω) : ∀ _ : PUnit.{2}, R →+* Ω := fun _ => e

abbrev v821721 {Ω ι : Type} [Field Ω] (e : R →+* Ω) (Z : (ι → Ω) → Prop) : Prop :=
  w895075 (Ω := fun _ => Ω) (w588642 e) fun (_ : Unit) _ x => Z x

variable (R) in
structure w201609 : Type 1 where
  Ω : Type
  [w397363 : Field Ω]
  [cl : IsAlgClosed Ω]
  e : R →+* Ω

attribute [instance] w201609.w397363 w201609.cl

abbrev w719490 : Type := List (List ℕ × ℕ)

variable (R) (σ : Type) [Fintype σ]

noncomputable def v958399 (k : ℕ) : MvPolynomial σ R :=
  if h : k < Fintype.card σ then X ((Fintype.equivFin σ).symm ⟨k, h⟩) else 1

noncomputable def w455305 (m : w719490) : MvPolynomial σ R :=
  (m.map fun t => C (w685942 t.2) * (t.1.map (v958399 R σ)).prod).sum

open Classical in
noncomputable def w020016 (L : List w719490) : Finset (MvPolynomial σ R) := (L.map (w455305 R σ)).toFinset

variable {R σ}

def w988864 {A : Type} [Primcodable A] (S : A → Finset (MvPolynomial σ R)) : Prop :=
  ∃ L : A → List w719490, Computable L ∧ ∀ a, S a = w020016 R σ (L a)

end w823596
