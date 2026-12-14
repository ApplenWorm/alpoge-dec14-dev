module
public import P.M96245

public section

noncomputable section

namespace w439130.w611278.w451509

open MvPolynomial Matrix w439130.w611278.v100749

private structure w632065 (c B : Type) [CommRing B] where
  w581994 : ℕ
  w270753 : ℕ
  w565712 : Fin w581994 → ℤ
  w696090 : Fin w270753 → ℤ
  mat : Matrix (Fin w581994) (Fin w270753) (MvPolynomial c B)
  isHomogeneous : w750473 w565712 w696090 mat

namespace w632065

variable {c B : Type} [CommRing B] {r : ℕ}
  {P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) → Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop}
  (hP : ∀ j a b ta tb D, P j a b ta tb D → w750473 ta tb D)
  (w424931 : ∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n w525304 D', P (j + 1) b n tb w525304 D' ∧
    ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v)

include hP w424931 in
private theorem w056366 (j : ℕ) (M : w632065 c B) :
    ∃ (n : ℕ) (w525304 : Fin n → ℤ) (D' : Matrix (Fin M.w270753) (Fin n) (MvPolynomial c B)),
      w750473 M.w696090 w525304 D' ∧ M.mat * D' = 0 ∧
        (j < r → P j M.w581994 M.w270753 M.w565712 M.w696090 M.mat →
          P (j + 1) M.w270753 n M.w696090 w525304 D' ∧ ∀ v, M.mat *ᵥ v = 0 → ∃ z, D' *ᵥ z = v) := by
  by_cases h : j < r ∧ P j M.w581994 M.w270753 M.w565712 M.w696090 M.mat
  · obtain ⟨n, w525304, D', hD', w441061⟩ := w424931 j h.1 _ _ _ _ _ h.2
    refine ⟨n, w525304, D', hP _ _ _ _ _ _ hD', ext_of_mulVec_single fun l => ?_,
      fun _ _ => ⟨hD', fun v => (w441061 v).1⟩⟩
    rw [← mulVec_mulVec, (w441061 _).2 ⟨_, rfl⟩, zero_mulVec]
  · exact ⟨0, Fin.elim0, 0, fun _ l => l.elim0, Matrix.ext fun _ l => l.elim0,
      fun hj w855329 => (h ⟨hj, w855329⟩).elim⟩

private def next (j : ℕ) (M : w632065 c B) : w632065 c B where
  w581994 := M.w270753
  w270753 := (w056366 hP w424931 j M).choose
  w565712 := M.w696090
  w696090 := (w056366 hP w424931 j M).choose_spec.choose
  mat := (w056366 hP w424931 j M).choose_spec.choose_spec.choose
  isHomogeneous := (w056366 hP w424931 j M).choose_spec.choose_spec.choose_spec.1

private theorem w910068 (j : ℕ) (M : w632065 c B) :
    M.mat * (show Matrix (Fin M.w270753) (Fin (next hP w424931 j M).w270753) (MvPolynomial c B) from
      (next hP w424931 j M).mat) = 0 ∧
      (j < r → P j M.w581994 M.w270753 M.w565712 M.w696090 M.mat →
        P (j + 1) M.w270753 (next hP w424931 j M).w270753 M.w696090 (next hP w424931 j M).w696090
          (next hP w424931 j M).mat ∧
        ∀ v, M.mat *ᵥ v = 0 → ∃ z, (next hP w424931 j M).mat *ᵥ z = v) :=
  (w056366 hP w424931 j M).choose_spec.choose_spec.choose_spec.2

private def v809561 (M : w632065 c B) : ℕ → w632065 c B
  | 0 => M
  | j + 1 => next hP w424931 j (v809561 M j)

private theorem w191258 (M : w632065 c B)
    (hM : P 0 M.w581994 M.w270753 M.w565712 M.w696090 M.mat) :
    ∀ j ≤ r, P j (v809561 hP w424931 M j).w581994 (v809561 hP w424931 M j).w270753
      (v809561 hP w424931 M j).w565712 (v809561 hP w424931 M j).w696090
      (v809561 hP w424931 M j).mat
  | 0, _ => hM
  | j + 1, hj => ((w910068 hP w424931 j _).2 hj (w191258 M hM j (by omega))).1

private def v315995 (M : w632065 c B) : w768258 c B where
  rank j := (v809561 hP w424931 M j).w581994
  twist j := (v809561 hP w424931 M j).w565712
  diff j := (v809561 hP w424931 M j).mat
  homogeneous j := (v809561 hP w424931 M j).isHomogeneous
  diff_mul_diff j := (w910068 hP w424931 j _).1

end w632065

open w632065 in
theorem w247831 : w289644 := by
  intro c B _ r P hP w424931 a b ta tb D hD
  let M : w632065 c B := ⟨a, b, ta, tb, D, hP 0 a b ta tb D hD⟩
  refine ⟨v315995 hP w424931 M, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun j hj v w573381 => ?_,
    w191258 hP w424931 M hD⟩
  exact ((w910068 hP w424931 j _).2 hj (w191258 hP w424931 M hD j hj.le)).2 v w573381

end w439130.w611278.w451509
