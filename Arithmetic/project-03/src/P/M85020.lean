module
public import P.M15964

public section

noncomputable section

universe u

namespace w439130.w611278.v100749

open MvPolynomial

private structure w632065 (ι B : Type u) [CommRing B] where
  w581994 : ℕ
  w270753 : ℕ
  w565712 : Fin w581994 → ℤ
  w696090 : Fin w270753 → ℤ
  mat : Matrix (Fin w581994) (Fin w270753) (MvPolynomial ι B)
  isHomogeneous : ∀ k l, mat k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = w696090 l - w565712 k ∧ (mat k l).IsHomogeneous n

namespace w632065

variable {ι B : Type u} [Fintype ι] [CommRing B] [IsNoetherianRing B]

private def w641711 (hS : w647892.{u}) (M : w632065 ι B) : ℕ :=
  (hS ι B M.w581994 M.w270753 M.mat M.w565712 M.w696090 M.isHomogeneous).choose

private theorem w160778 (hS : w647892.{u}) (M : w632065 ι B) :
    ∃ (w525304 : Fin (M.w641711 hS) → ℤ) (D' : Matrix (Fin M.w270753) (Fin (M.w641711 hS)) _),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = w525304 l - M.w696090 k ∧ (D' k l).IsHomogeneous n) ∧
      M.mat * D' = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, D'.mulVec u = v :=
  (hS ι B M.w581994 M.w270753 M.mat M.w565712 M.w696090 M.isHomogeneous).choose_spec

private def w133214 (hS : w647892.{u}) (M : w632065 ι B) :
    Fin (M.w641711 hS) → ℤ :=
  (M.w160778 hS).choose

private def w883333 (hS : w647892.{u}) (M : w632065 ι B) :
    Matrix (Fin M.w270753) (Fin (M.w641711 hS)) (MvPolynomial ι B) :=
  (M.w160778 hS).choose_spec.choose

private theorem w716571 (hS : w647892.{u}) (M : w632065 ι B) :
    (∀ k l, M.w883333 hS k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = M.w133214 hS l - M.w696090 k ∧
      (M.w883333 hS k l).IsHomogeneous n) ∧
    M.mat * M.w883333 hS = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, (M.w883333 hS).mulVec u = v :=
  (M.w160778 hS).choose_spec.choose_spec

private def w597897 (hS : w647892.{u}) (M : w632065 ι B) :
    w632065 ι B where
  w581994 := M.w270753
  w270753 := M.w641711 hS
  w565712 := M.w696090
  w696090 := M.w133214 hS
  mat := M.w883333 hS
  isHomogeneous := (M.w716571 hS).1

private def v809561 (hS : w647892.{u}) (M : w632065 ι B) :
    ℕ → w632065 ι B
  | 0 => M
  | j + 1 => (M.v809561 hS j).w597897 hS

private def v315995 (hS : w647892.{u}) (M : w632065 ι B) :
    w768258 ι B where
  rank j := (M.v809561 hS j).w581994
  twist j := (M.v809561 hS j).w565712
  diff j := (M.v809561 hS j).mat
  homogeneous j := (M.v809561 hS j).isHomogeneous
  diff_mul_diff j := ((M.v809561 hS j).w716571 hS).2.1

end w632065

theorem w724085 : w668255.{u} := by
  intro hS ι B _ _ _ a b D ta tb hD
  let M : w632065 ι B := ⟨a, b, ta, tb, D, hD⟩
  refine ⟨M.v315995 hS, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro j _ _ _ v _ w573381
  exact ((M.v809561 hS j).w716571 hS).2.2 v w573381

end w439130.w611278.v100749
