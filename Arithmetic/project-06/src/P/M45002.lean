import P.M16624
import P.M90615

namespace w439130.w906888.w042895
open w439130.w000119 w439130.w000119.v692232

namespace w547524

theorem w677386 : Computable fun n : ℕ => n :=
  Computable.id

theorem w598181 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  (Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem w914910 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  (Primrec.nat_mul.to_comp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem w149688 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n - g n :=
  (Primrec.nat_sub.to_comp : Computable₂ ((· - ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem w937214 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n / g n :=
  (Primrec.nat_div.to_comp : Computable₂ ((· / ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem w889276 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  w043436.to_comp.comp hf hg

theorem w801120 : Primrec Nat.factorial := by
  have w424931 : Primrec₂ fun (k acc : ℕ) => (k + 1) * acc :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.left (Primrec₂.const 1)) Primrec₂.right
  refine (Primrec.nat_rec₁ 1 w424931).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem w661826 {f : ℕ → ℕ} (hf : Computable f) : Computable fun n => (f n).factorial :=
  w801120.to_comp.comp hf

end w547524

open w547524 in
theorem w874188 : w547524 := by
  intro B hB
  have hD := w431598 3
  have hK := w980990 3
  simp only [v071705, w694969, w242830, w131092, w160667, w336478, w246861, w265872, w701306, w182598,
    w798814, w839360, v258190, w318563, w649541, v896959.w355979, w157132, w096240, E.w295084, E.w305122, w949381.w468242]
  repeat' with_reducible first
    | exact Computable.const _
    | exact w677386
    | apply w661826
    | apply w598181
    | apply w914910
    | apply w149688
    | apply w937214
    | apply w889276
    | apply Computable.comp hB
    | apply Computable.comp hD
    | apply Computable.comp hK

end w439130.w906888.w042895
