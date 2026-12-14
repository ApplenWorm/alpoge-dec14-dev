import P.M26497
import P.M24435
import P.M64508
import P.M22481
import P.M34855
import P.M68205
import P.M63826
import P.M89277
import P.M53675
import P.M34976

set_option autoImplicit false
noncomputable section
namespace w399838.H
open w581521 w581521.H w581521.w399875 w693945
variable (S : w911996) (D : w063846) (R : ℕ)
def Le (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A j R, P c

def w139887 := w236842 fun h : w607295 => h D
structure w094225 : Prop where
  w641148 : w524132 R
  sz : w693945.w117227 D R
  w253539 : ‖D.y₀‖ ≤ R
  co : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ R
  us : ∃ c ≤ R, w139887 D c
def w195308 := w236842 fun h : w231960 => h D
def w676155 := w236842 fun h : w864606 => h D
def w681210 (n : ℕ) := w236842 fun h : v508713 => h n
def w143082 := w236842 fun h : w276189 => h D
def w514165 := w236842 fun h : w793860 => h D
def w047042 := w236842 fun h : w399875.w722121 => h D
def w806851 (c₀ : ℕ) := w236842 fun h : w641763 => h D c₀
def w853479 (c₀ : ℕ) (d : Type) [Fintype d] := w236842 fun h : w797647 => h D c₀ d
def w979360 : Prop := ∀ D R c₀, w094225 D R → c₀ ≤ R → Le R 120 (w195308 D) ∧ Le R 120 (w676155 D) ∧ Le R 120 (w681210 D.n) ∧ Le R 120 (w143082 D) ∧
  Le R 120 (w514165 D) ∧ Le R 120 (w047042 D) ∧ Le R 120 (w806851 D c₀)
def w320188 : Prop := N.w722121 → N.w781405 → F.w249175 → F.w311857 → F.w973823 → F.w814132 → w810138.w527224.w753229 → w810138.w527224.w032418 → w979360
def w296383 : Prop := ∀ D R c₀ (d : Type) [Fintype d], w094225 D R → c₀ ≤ R → Le R 200 (w853479 D c₀ d)
def w807955 : Prop := v783488.w106873 → w810138.w527224.w667563 → w810138.w527224.w300439 → w810138.w527224.w226838 → w328428 → w979360 → w296383

section
variable {D} (C : D.v410370) (ζ : ℂ)
def w469619 := w236842 fun h : w878357 => h D C
def w789735 (m : ℕ) := w236842 fun h : w790695 C ζ m => h
def w044496 : Prop := ∀ c₀, ∃ 𝓔, (∀ f ∈ 𝓔, w810138.w250134.w418758 f R (2 ^ R)) ∧ w236842 (fun h : w666396 ∧ w182391 C ζ => h.1 D C ζ h.2 c₀) 𝓔
structure w290879 : Prop where
  w833574 : w094225 D R
  w882505 : w182391 C ζ
  w684624 : w293061.w290879 C ζ R
  w222759 : ∃ b ≤ R, w469619 C (b : ℕ)
  w596958 : ∃ c ≤ R, w399838.w988602 C c
  eqn : w044496 R C ζ
def w228223 (m n : ℕ) := w236842 fun h : w249175 ∧ w182391 C ζ ∧ H.w988602 C => h.1 D C ζ h.2.1 m n h.2.2
def w475240 (m₀ m c₁ : ℕ) := w236842 fun h : w447711 ∧ w182391 C ζ ∧ H.w988602 C ∧ w790695 C ζ m₀ => h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2
def w790695 : Prop := ∃ ζ, w123946 R ζ ∧ w182391 C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, w789735 C ζ m c
end
def w489943 := w236842 fun h : w621237 S => h D
def w962156 := w236842 fun h : w460792 S => h D
def w788443 : Prop := ∀ (D : w063846) (C : D.v410370) ζ R m n, w290879 R C ζ → m ≤ R → n ≤ R → Le R 260 (w228223 C ζ m n)
def w805224 : Prop := v783488.w832119 → v783488.w803620 → w810138.w468798.v458626 → v783488.w950737 → v783488.w817818 → v783488.w106873 → w810138.w250134.w047994 → w810138.w250134.w478572 → w810138.w250134.w745613 → w230523.w367924 → w810138.w527224.w731722 →
  w810138.w527224.w682842 → w810138.w527224.w971083 → w844289 → w865545 → w120049 → w719631 → w505611 → w810138.w527224.w964849 → w810138.w527224.w840114 → w810138.w527224.w547983 → w810138.w527224.w947552 → w810138.w527224.w837773 → w296383 → w788443
def w891636 : Prop := ∀ (D : w063846) (C : D.v410370) ζ R m₀ m c₁, w290879 R C ζ → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, w789735 C ζ m₀ c) →
  Le R 320 (w475240 C ζ m₀ m c₁)
def w875239 : Prop := w810138.w250134.w770768 → w810138.w250134.w383571 → w810138.w250134.w907405 → w810138.w527224.w731722 → w810138.w527224.w642110 → w810138.w527224.w026662 → w810138.w527224.w895880 → w160960 → w334258 → w810138.F.w781405 →
  w788443 → w891636
def w269973 : Prop := ∀ (S : w911996) D ζ R m₀, w290879 R (S.C D) ζ → w170503 (S.C D) → m₀ ≤ R → (∃ c ≤ R, w789735 (S.C D) ζ m₀ c) → Le R 360 (w962156 S D)
def w807701 : Prop := F.w311857 → w810138.w527224.w248785 → w891636 → w293061.w236753 true → w293061.w236753 false → w269973
def w365185 : Prop := ∀ (S : w911996) D R, w524132 R → (∃ c ≤ R, w489943 S D c) → (∃ c ≤ R, w962156 S D c) → w587303 (S.C D) (A 9 R)
def w444038 : Prop := ∀ (D : w063846) (C : D.v410370) R, w524132 R → C.r 3 + 2 ≤ R → w293061.w784813 C R → w790695 R C →
  ∃ ζ, w123946 (A 20 R) ζ ∧ w182391 C ζ ∧ w044496 (A 20 R) C ζ ∧ ∃ m ≤ R, ∃ c ≤ R, w789735 C ζ m c

structure w231743 : Prop where
  w833574 : w094225 D R
  r : (S.C D).r 3 + 2 ≤ R
  cl : w293061.w784813 (S.C D) R
  w222759 : ∃ b ≤ R, w469619 (S.C D) (b : ℕ)
  w596958 : ∃ c ≤ R, w399838.w988602 (S.C D) c
  sz : ∃ c ≤ R, w489943 S D c
  w942729 : w790695 R (S.C D)
def w636366 : Prop := ∀ S D R, w231743 S D R → w587303 (S.C D) (A 400 R)
def w196864 : Prop := (∀ (S : w911996) D, w170503 (S.C D)) → w444038 → w269973 → w365185 → w636366
end w399838.H
