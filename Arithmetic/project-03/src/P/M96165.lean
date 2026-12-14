module
public import P.M04309

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

def w982302 (R : ℕ) (i : Fin 3) : w502142 R := Sum.inl (Fin.castSucc (Fin.castSucc i))

def w498093 (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    v129527 (w080701.w702044 p) (fun _ : Option (Fin 3) => n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p) (fun _ : w502142 R => n) :=
  aeval fun v => Option.elim v.1.1 ((w881762 p n R F (Sum.inl 0)).coeff v.1.2)
    fun i => X (⟨(w982302 R i, v.1.2), v.2⟩ : v973332 (fun _ : w502142 R => n))

def w501474 (d : ℕ) : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then (d : ℝ) else 1

def w763860 : Option (Fin 3) → ℝ := fun l => if l = none then 1 else 0

def w202801 : Option (Fin 3) → ℝ := fun l => if l = some 2 ∨ l = none then 1 else 0

def w797411 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : v129527 (w080701.w702044 p) (w635352 n)) (E : ℝ),
    F.IsHomogeneous d → A ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 E →
    A ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w419294 p n F) t →
    ∃ Q ∈ w548977 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) (w501474 d) E ⊓ w360719 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w202801 t,
      w498093 p n R F Q = w859392 p n R A

def w319296 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : v129527 (w080701.w702044 p) (fun _ : Option (Fin 3) => n)) (E : ℝ),
    1 ≤ d → F.IsHomogeneous d → E ≤ k →
    Q ∈ w548977 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) (w501474 d) E ⊓ w360719 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w763860 1 →
    w498093 p n R F Q ∈ w783971 p (w080701.w702044 p) n k (w881762 p n R F) * w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k

def w811716 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (Q : v129527 (w080701.w702044 p) (fun _ : Option (Fin 3) => n))
    (E lam s M : ℝ) (τ : w502142 R → ℝ), 1 ≤ d → F.IsHomogeneous d → 0 ≤ lam → M ≤ d * (1 + s) →
    τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    Q ∈ w548977 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) (w501474 d) E ⊓ w360719 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w202801 t ⊓ w240864 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w763860 1 →
    w498093 p n R F Q ∈ w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 E ⊓
        w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) τ (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        w360719 p (fun _ : w502142 R => n) (w080701.w702044 p) (w369643 R) ((t : ℝ) - 1)

end w439130.v447140
