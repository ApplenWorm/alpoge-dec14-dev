module
public import P.M22359


@[expose] public section

namespace w387988

private theorem w778678 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

private theorem w063409 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) {f g : ℕ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable₂ fun d m => f (A d (g m)) :=
  hf.comp (hA.comp Computable.fst (hg.comp Computable.snd))

theorem w384288 : w262980 := by
  intro A hA
  have hs : Computable w865801 := (w778678 36 40).of_eq fun _ => rfl
  have hf : Computable w108976 := (w778678 3 7).of_eq fun _ => rfl
  have h1 : Computable₂ (w923415 A) := by
    have := w063409 hA (w778678 7 84) hs
    refine this.of_eq ?_
    intro p
    simp only [w923415]
    ring
  have h2 : Computable₂ (w155440 A) :=
    w063409 hA (w778678 7 72) hs
  have h3 : Computable₂ (w400058 A) := by
    have := w063409 hA (w778678 2 24) hf
    refine this.of_eq ?_
    intro p
    simp only [w400058]
    ring
  have h4 : Computable₂ (w816832 A) :=
    w063409 hA (w778678 2 15) hf
  refine ⟨h1, h2, h3, h4, ?_⟩
  exact ((w778678 7 84).comp (hA.comp Computable.id (Computable.const 40))).of_eq
    fun d => by simp only [id_eq, w570875, w923415, w865801]; ring

end w387988
