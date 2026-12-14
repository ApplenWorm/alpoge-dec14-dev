import P.M73946
import P.M34713

set_option autoImplicit false
noncomputable section
namespace w837530.R
open w581521 w581521.H w399838 w399838.w693945
open w399838.H (w094225 w290879 w789735)
variable (S : w911996) (D : w063846)
def w680971 := w236842 fun h : w175273.w958191 => h D
def w853479 (c₀ : ℕ) (d : Type) [Fintype d] := w236842 fun h : w175273.R.w797647 => h D c₀ d
def w962156 := w236842 fun h : w175273.w360744 S => h D
variable {D} (C : D.v410370) (ζ : ℂ)
def w228223 (m n : ℕ) := w236842 fun h : w175273.R.w249175 ∧ w182391 C ζ ∧ H.w988602 C => h.1 D C ζ h.2.1 m n h.2.2
def w475240 (m₀ m c₁ : ℕ) := w236842 fun h : w175273.R.w447711 ∧ w182391 C ζ ∧ H.w988602 C ∧ H.w790695 C ζ m₀ ∧ w170503 C =>
  h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2.1 h.2.2.2.2
def w387914 (t : Bool) (m₀ : ℕ) := w265926 fun h : w175273.R.w236753 t ∧ w182391 C ζ => h.1 D C ζ h.2 m₀
def w296383 : Prop := ∀ D R c₀ (d : Type) [Fintype d], w094225 D R → c₀ ≤ R → ∃ c ≤ A 200 R, w853479 D c₀ d c
def w788443 : Prop := ∀ (D : w063846) (C : D.v410370) ζ R m n, w290879 R C ζ → m ≤ R → n ≤ R → ∃ c ≤ A 260 R, w228223 C ζ m n c
def w891636 : Prop := ∀ (D : w063846) (C : D.v410370) ζ R m₀ m c₁, w290879 R C ζ → w170503 C → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, w789735 C ζ m₀ c) →
  ∃ c ≤ A 320 R, w475240 C ζ m₀ m c₁ c
def w422527 (t : Bool) : Prop := w608355 fun _ C ζ => ∀ m₀ R, w293061.w290879 C ζ R → m₀ ≤ R → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ w387914 C ζ t m₀ m c
def w289185 : Prop := ∀ (S : w911996) D ζ R m₀, w290879 R (S.C D) ζ → w170503 (S.C D) → m₀ ≤ R → (∃ c ≤ R, w789735 (S.C D) ζ m₀ c) →
  ∃ c ≤ A 360 R, w962156 S D c
end w837530.R
