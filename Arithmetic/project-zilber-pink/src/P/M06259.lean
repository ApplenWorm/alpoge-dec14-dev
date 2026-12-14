import P.M42255
import P.M24435

set_option autoImplicit false
noncomputable section
namespace w837530
open w581521 w175273 MvPolynomial
open w399838 (w524132 A w265480 w886645 w733626 v023688 w123946)
open w056784 (w574571)
open w810138 (w478944)

def w682678 {S S' : w014075} (R : S.v667774 S') (ρ : ℂ) (b : ℕ) : Prop := ∀ p p' u u' x x', R.R p p' → w478944 (S.θ p) u → w478944 (S'.θ p') u' →
  (∀ f : MvPolynomial (Unit ⊕ S.κ ⊕ S'.κ) ℤ, w810138.w250134.w418758 f b (2 ^ b) → aeval (Sum.elim (fun _ => ρ) (Sum.elim u u')) f = 0 →
    aeval (Sum.elim (fun _ => ρ) (Sum.elim x x')) f = 0) → (∀ i, u i ≠ 0 → x i ≠ 0) → (∀ i, u' i ≠ 0 → x' i ≠ 0) →
    ∃ T T', R.R T T' ∧ w478944 (S.θ T) x ∧ w478944 (S'.θ T') x'
def w132427 : Prop := ∀ b, w524132 b → ∃ ρ : ℂ, w574571 (fun _ : Unit => ρ) (A 20 b) (A 20 b) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ x, w123946 b x → σ x = x) ∧
  ∀ (S S' : w014075) (R : S.v667774 S'), Fintype.card S.κ ≤ b → Fintype.card S'.κ ≤ b → w283858 R b → w682678 R ρ (A 20 b)
def w531121 : Prop := w399838.K.w660895 → w399838.K.w663842 → w132427
structure w028937 (F : ℕ → ℕ) (S : w911996) : Prop where
  w779923 : w886645 F
  w597550 : ∀ D, w399838.w102596 (S.C D)
  nm : w399838.w451509 F S
  red : w399838.w883958 F
  w040329 : w399838.w894720 F
  w596958 : w581521.v116446 S
  w678970 : w665131 F
def w948981 (X Y : (ℕ → ℕ) → w911996 → Prop) : Prop := ∀ F S, w028937 F S → X F S → Y (w733626 F) S
def w608910 : Prop := w948981 w928044 w033789
def w544347 : Prop := w948981 w928044 w455825
def w754127 : Prop := w948981 (fun F S => w928044 F S ∧ w455825 F S) w943260
def w105489 : Prop := w948981 w943260 fun F S => w510712 F S ∧ w999565 F S
def w954703 : Prop := ∀ F S, w028937 F S → w269973 F S → w493620 F S → w882008 (v023688 (w733626 F)) S
def w271486 : Prop := w948981 (fun F S => w510712 F S ∧ w033789 F S ∧ w269973 F S ∧ w493620 F S ∧ w882008 F S) fun F S => w721227 F S ∧ w052837 F S
def w923982 : Prop := w948981 (fun F S => w943260 F S ∧ w510712 F S ∧ w999565 F S ∧ w721227 F S) w651851
def w639115 : Prop := v441779 → w848255 → w056784.w866334 → ∀ F S, w028937 F S → w999565 F S → w033789 F S → w455825 F S → w052837 F S → w651851 F S → w133879 (v023688 (v023688 (w733626 F))) S
end w837530
