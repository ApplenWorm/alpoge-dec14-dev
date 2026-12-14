import P.M06824
set_option autoImplicit false
noncomputable section
namespace w419881
open MvPolynomial
def w281353 {α : Type} (e e' : ℕ → α) (n : ℕ) : α := if n % 2 = 0 then e (n / 2) else e' (n / 2)
inductive w387038 : Type
  | add | mul | one
  | not (φ : w387038) | and (φ ψ : w387038) | ex (φ : w387038) | all (φ : w387038)
  | w876644 (f : ℕ → ℕ) (r : ℕ → ℕ → ℕ) (hf : Primrec f) (hr : Primrec₂ r) (φ : w387038)
def w387038.v795985 (K : Type) [Field K] : w387038 → ℕ → (ℕ → K) → Prop
  | .add, _, e => e 0 + e 1 = e 2
  | .mul, _, e => e 0 * e 1 = e 2
  | .one, _, e => e 0 = 1
  | .not φ, n, e => ¬ φ.v795985 K n e
  | .and φ ψ, n, e => φ.v795985 K n e ∧ ψ.v795985 K n e
  | .ex φ, n, e => ∃ e', φ.v795985 K n (w281353 e e')
  | .all φ, n, e => ∀ i < n.unpair.2, φ.v795985 K (Nat.pair n.unpair.1 i) e
  | .w876644 f r _ _ φ, n, e => φ.v795985 K (f n) fun i => e (r n i)
abbrev E := ℕ → ℂ
def w767388 {α : Type} (enc : α → ℕ) (P : α → E → Prop) : Prop := ∃ φ : w387038, ∀ a e, P a e ↔ φ.v795985 ℂ (enc a) e
def w753096 : Prop := ∀ (φ : w387038) (n : ℕ), ∃ T : Finset (Finset (MvPolynomial ℕ ℤ) × MvPolynomial ℕ ℤ), ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K),
  φ.v795985 K n e ↔ ∃ t ∈ T, (∀ p ∈ t.1, aeval e p = 0) ∧ aeval e t.2 ≠ 0
def w162231 : Prop := ∀ (φ : w387038) (n : ℕ → ℕ) (c : E), (∀ e, ∃ w, φ.v795985 ℂ (n w) (w281353 c e)) → ∃ W, ∀ e, ∃ w ≤ W, φ.v795985 ℂ (n w) (w281353 c e)
def w960448 : Prop := ∀ P : ℕ × ℕ → E → Prop, w767388 (fun a => Nat.pair a.1 a.2) P → (∀ k e, ∃ w, P (k, w) e) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k e, ∃ w ≤ G k, P (k, w) e
inductive w758987 | n | k | e
abbrev w901829 : w758987 → Type
  | .n => ℕ
  | .k => ℂ
  | .e => E
abbrev w558391 := w208684.w386868 w901829
def v558972 (M : w558391) (a : ℕ) : M.T .n := M.v952775 (n := .n) (0 : ℕ) (fun a _ : ℕ => a + 1) a
def w161593 (M : w558391) (e : M.T .e) (i : ℕ) : M.T .k := M.ap (a := .e) (b := .n) (c := .k) (fun e i => e i) e (v558972 M i)
def w077896 (M : w558391) (F : Field (M.T .k)) : Prop := (∀ x y, F.add x y = M.ap (a := .k) (b := .k) (c := .k) (· + ·) x y) ∧
  (∀ x y, F.mul x y = M.ap (a := .k) (b := .k) (c := .k) (· * ·) x y) ∧ F.one = M.w130284 (a := .k) (1 : ℂ)
def w007165 : Prop := (∀ f : ℕ → ℕ → ℕ, Primrec₂ f → w208684.w820043 fun M : w558391 => ∀ a b, M.ap (a := .n) (b := .n) (c := .n) f (v558972 M a) (v558972 M b) = v558972 M (f a b)) ∧
  w208684.w820043 fun M : w558391 => ∀ x a, M.w072722 (a := .n) (b := .n) (· < ·) x (v558972 M a) ↔ ∃ i < a, x = v558972 M i
def w663842 : Prop := w208684.w820043 fun M : w558391 => (∃ F : Field (M.T .k), w077896 M F ∧ @IsAlgClosed _ F ∧ @CharZero _ F.toDivisionRing.toRing.toAddGroupWithOne.toAddMonoidWithOne) ∧
  ∀ (v : ℕ → M.T .k) (m : ℕ), ∃ e, ∀ i < m, w161593 M e i = v i
def w064892 : Prop := ∀ φ : w387038, w208684.w820043 fun M : w558391 => ∀ F : Field (M.T .k), w077896 M F → ∀ a e,
  M.w072722 (a := .n) (b := .e) (φ.v795985 ℂ) (v558972 M a) e ↔ @w387038.v795985 _ F φ a (w161593 M e)
def w488234 : Prop := w007165 → w663842 → w064892
def w656784 : Prop := w208684.w968754 → w753096 → w162231 → w007165 → w663842 → w064892 → w960448
end w419881
