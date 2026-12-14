import P.M94111
import P.M15488
import P.M61245

set_option autoImplicit false
noncomputable section
namespace w957154.P
open MvPolynomial w955610 w848704 w957154.W
def w535948 (P : ∀ {N d : ℕ}, w201436 ℂ N d → Set (Fin (N + 1) → ℂ) → ∀ W : w689164, W.V → Prop) : Prop := ∀ N d (f : w201436 ℂ N d) Y W O a b x, 2 ≤ d → w667230 Y → dim Y ≤ N →
  A.w082515 f Y W O a b x → (∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0) → P f Y W O
def w467925 : Prop := ∀ N d (f : w201436 ℂ N d) Y W O a b x, 2 ≤ d → w667230 Y → A.w082515 f Y W O a b x →
  (∃ (e : ℕ) (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e ∧ aeval x Q = 0 ∧ Q ≠ 0) → f.w567051 Y
def w810284 : Prop := w535948 fun f _ W _ => f.v661921 → v192946 (⊥ : W.F) ⊤
def w851533 : Prop := w535948 fun f _ W _ => f.w256913 → w069822 (⊥ : W.F) ⊤
def w661308 : Prop := w535948 fun _ _ W O => ¬ v795985 O (⊥ : W.F) ⊤
def w658972 : Prop := ∀ (A : w957154.A.w574571) N d (f : w201436 ℂ N d) Y, 2 ≤ d → w667230 Y → w486858 f.w946676 Y → w957154.A.w581559 A f Y

theorem v418731 (m : w860337) (ex : A.w140175) (wl : A.w498812) (wo : A.w993493) (tr : w467925) (w382937 : w810284) (w517237 : w851533) (st : w661308) (w942729 : w658972) : w385674 := by
  intro N d f hd p u Y y n D
  obtain ⟨A, -⟩ := ex
  obtain ⟨W, O, a, b, x, w⟩ := wl N d f Y hd y
  by_contra t
  have g : ∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0 := fun e Q h z =>
    by_contra fun q => t (tr N d f Y W O a b x hd y w ⟨e, Q, h, z, q⟩)
  exact st N d f Y W O a b x hd y n w g (m A W O (wo A N d f Y W O a b x hd y (w942729 A N d f Y hd y D) w)
    (w382937 N d f Y W O a b x hd y n w g p) (w517237 N d f Y W O a b x hd y n w g u))

end w957154.P
