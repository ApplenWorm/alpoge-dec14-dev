module

public import P.M60054

@[expose] public section

namespace w387988.w593100

private theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem w684723 : Primrec₂ w999382 :=
  w043436.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (w043436.comp (Primrec.const 27) (Primrec.nat_mul.comp Primrec.fst Primrec.snd)))
    Primrec.fst

private theorem w862154 : Primrec₂ w576438 :=
  Primrec.nat_mul.comp Primrec.fst
    (w043436.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))

private theorem w178975 : Primrec w813073 :=
  Primrec.nat_mul.comp (Primrec.const _) (w043436.comp Primrec.id (Primrec.const 13))

theorem w736539 : w913134 := by
  refine ⟨w178975.to_comp, fun A hA => ?_⟩
  have hI : Computable (w809979 A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 43)
        (hA.comp Computable.id (Computable.const 3599)))
      (Computable.const 3800)
  have hH : Computable₂ (w092971 A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 85) Computable.snd)
      (Primrec.nat_mul.to_comp.comp (hI.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
  have hC : Computable₂ (w779712 A) :=
    w684723.to_comp.comp Computable.fst hH
  exact ⟨hI, hH, hC, w862154.to_comp.comp Computable.fst hC⟩

end w387988.w593100
