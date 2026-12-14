module

public import P.M18188

@[expose] public section

namespace w387988

variable {α : Type} [Primcodable α]

private theorem w252459 : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w598181 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w889276 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  w252459.to_comp.comp hf hg

private theorem w101003 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem w778678 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  w598181 (w914910 (Computable.const a) Computable.id) (Computable.const b)

private theorem w739805 : Computable fun n : ℕ => n + 1 :=
  w598181 Computable.id (Computable.const 1)

private theorem w107519 {C : ℕ → ℕ} (hC : Computable C) (a b : ℕ) :
    Computable fun n : ℕ => C (a * n + b) :=
  hC.comp (w778678 a b)

private theorem w202821 : Computable w124985 :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    w889276 (w914910 (Computable.const 2) w739805)
      (w889276 (Computable.const 2) w739805)

private theorem w294903 {C : ℕ → ℕ} (hC : Computable C) :
    Computable (w584629 C) :=
  show Computable fun n : ℕ => C (2 * n + 1) ^ 2 from
    w889276 (w107519 hC 2 1) (Computable.const 2)

private theorem w377535 {S C : ℕ → ℕ} (hS : Computable S)
    (hC : Computable C) : Computable (w777882 S C) :=
  show Computable fun n : ℕ => 64 * S (4 * n + 3) * C (4 * n + 3) from
    w914910 (w914910 (Computable.const 64) (w107519 hS 4 3))
      (w107519 hC 4 3)

private theorem w323967 : Computable w796319 :=
  w377535 (w294903 w202821)
    w202821

private theorem w005618 (c : ℕ) {P : ℕ → ℕ} (hP : Computable P) :
    Computable (w858726 c P) :=
  show Computable fun n : ℕ => 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1) from
    w914910 (w914910 (Computable.const _)
      (w889276 w739805 (Computable.const 2)))
      (w107519 hP 2 1)

private theorem w119730 : Computable w361741 :=
  w005618 w667882 w323967

private theorem w376327 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (w746527 K) :=
  show Computable fun m : ℕ => 6 ^ 12 * 36 ^ 7 * max (K (36 * m + 40)) 1 ^ 7 from
    w914910 (Computable.const _)
      (w889276 (w101003 (w107519 hK 36 40) (Computable.const 1))
        (Computable.const 7))

private theorem w079237 (c : ℕ) {P S : ℕ → ℕ} (hP : Computable P)
    (hS : Computable S) : Computable (w383643 c P S) :=
  show Computable fun n : ℕ => 80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1) from
    w914910 (w914910 (w914910 (Computable.const _)
      (w914910 (Computable.const 72)
        (w889276 w739805 (Computable.const 2))))
      (w107519 hP 3 2)) (w598181 hS (Computable.const 1))

theorem w060737 : w520726 :=
  ⟨w202821, w323967, w119730,
    fun _ hK => w079237 w667882 w323967
      (w376327 hK)⟩

end w387988
