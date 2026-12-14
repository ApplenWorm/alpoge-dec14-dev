module
public import P.M21419

@[expose] public section

namespace w387988

private theorem w043436 : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w498274 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

private theorem w236351 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

private theorem w790316 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  w043436.comp hf hg

private theorem w524145 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => max (f a) (g a) :=
  Primrec.nat_max.comp hf hg

private theorem w783878 : Primrec w910806 := by
  show Primrec fun K => 7 * K + 160
  exact w498274 (w236351 (Primrec.const _) Primrec.id) (Primrec.const _)

private theorem w291023 : Primrec w891171 := by
  show Primrec fun K => 2 * w118900 * w910806 K
  exact w236351 (Primrec.const _) w783878

private theorem w327186 : Primrec w072140 := by
  show Primrec fun H => 7 * 9 ^ H
  exact w236351 (Primrec.const _) (w790316 (Primrec.const _) Primrec.id)

private theorem w188279 : Primrec w070932 := by
  show Primrec fun K => (w072140 (1 + w004530 * w891171 K) + 1) ^ 2 *
    (w891171 K + 1)
  exact w236351
    (w790316 (w498274 (w327186.comp (w498274 (Primrec.const _)
      (w236351 (Primrec.const _) w291023))) (Primrec.const _))
      (Primrec.const _))
    (w498274 w291023 (Primrec.const _))

private theorem w996049 : Primrec w531394 := by
  show Primrec fun K => max w735774 (w070932 K)
  exact w524145 (Primrec.const _) w188279

private theorem w125060 : Primrec w703920 := by
  show Primrec fun K => 20 * 4 ^ (w698008 - 1) * w910806 K
  exact w236351 (Primrec.const _) w783878

private theorem w952800 : Primrec w492698 := by
  unfold w492698
  exact w524145 (Primrec.const _)
    (w327186.comp (w236351 (Primrec.const _) w125060))

private theorem w534238 : Primrec w239225 := by
  show Primrec fun K => 2 * ((w492698 K + 1) * (w492698 K + 1) *
    (2 * 4 ^ w492698 K)) + 1
  have h₁ : Primrec fun K => w492698 K + 1 :=
    w498274 w952800 (Primrec.const _)
  exact w498274 (w236351 (Primrec.const _) (w236351 (w236351 h₁ h₁)
    (w236351 (Primrec.const _) (w790316 (Primrec.const _)
      w952800)))) (Primrec.const _)

private theorem w815098 : Primrec₂ w971499 := by
  show Primrec fun p : ℕ × ℕ => max (4 * (p.2 + w004530) * w531394 p.1 + 1)
    (w239225 p.1 ^ 2)
  exact w524145
    (w498274 (w236351 (w236351 (Primrec.const _)
      (w498274 Primrec.snd (Primrec.const _))) (w996049.comp Primrec.fst))
      (Primrec.const _))
    (w790316 (w534238.comp Primrec.fst) (Primrec.const _))

theorem w566726 : w864497 :=
  ⟨w996049.to_comp, w952800.to_comp,
    w534238.to_comp, w815098.to_comp⟩

end w387988
