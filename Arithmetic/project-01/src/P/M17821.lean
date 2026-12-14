import P.M05691
import P.M44587

namespace w595962.w325710

open Finset Matrix w242173.K w277889

variable {R : Type} [CommRing R] [DecidableEq R] {g : ℕ}

def w345566 {α β : Type} [Fintype α] [Fintype β] (A : α → β → R) : ℕ := (range (Fintype.card β + 1)).sup fun r =>
  if ∃ (i : Fin r → α) (j : Fin r → β), (of fun a b => A (i a) (j b)).det ≠ 0 then r else 0

def v341837 (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Prop := ∀ i, (q : ℤ) ∣ x.1 i - y.1 i ∧ (q : ℤ) ∣ x.2 i - y.2 i

instance (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Decidable (v341837 q x y) := by
  unfold v341837
  infer_instance

variable {M : ℕ} (ζ : R) (y : w529675 (Fin g) M → R)

def v493246 (l u : (Fin g → ℤ) × (Fin g → ℤ)) : R := ∑ r with v341837 M (l + u) (w561525.up r),
  let q := fun i => (l + u).1 i / M
  let q' := fun i => (l + u).2 i / M
  ζ ^ ((u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q ⬝ᵥ q') + M * ((w561525.up r).1 ⬝ᵥ q' - (w561525.up r).2 ⬝ᵥ q)) % (2 * M ^ 2)).toNat * y r

def w098999 {D t : ℕ} (d : Fin g → Fin g → Fin (t + 1)) (μ : Fin D → w529675 (Fin g) M) : R :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t with
    (∀ j i, (M : ℤ) ∣ v j i - (w561525.up (μ j)).1 i) ∧ ∀ i i', ∑ j, (v j i + v j i').natAbs ^ 2 = (d i i').1,
      ζ ^ (2 * ((∑ j, v j ⬝ᵥ (w561525.up (μ j)).2) % M ^ 2).toNat)

def w313030 : Prop :=
  let D := w742928 (w090824 g M)
  let w581994 := w098999 (g := g) (M := M) (D := D) (t := w090824 g M ^ 3 * D) ζ
  (ζ ^ (2 * M ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * M ^ 2), ζ ^ j ≠ 1) ∧
    (∀ a : w529675 (Fin g) 4, ∃ b, v341837 (M / 2) (w561525.up b) ((M / 4) • w561525.up a) ∧ y b ≠ 0) ∧
      w345566 (fun o : Option _ => o.elim (fun μ => ∏ j, ζ ^ (∑ i, ((μ j).1 i : ℕ) * (μ j).2 i) * y (μ j)) w581994) =
        w345566 w581994

instance : Decidable (w313030 ζ y) := by
  unfold w313030
  infer_instance

end w595962.w325710
