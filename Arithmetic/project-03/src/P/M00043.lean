module
public import P.M07693
public import P.M32452

@[expose] public section

namespace w439130.w611278

theorem w719801 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem w374259 : Primrec w708422 :=
  w719801.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 2)

theorem w771666 : Primrec w047453 :=
  Primrec.nat_mul.comp (Primrec.const 8)
    (w719801.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 3))

theorem w996965 : Primrec w948098 :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (w719801.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 4))

theorem w439788 : Primrec₂ w345505 :=
  Primrec.nat_mul.comp Primrec.snd
    (Primrec.nat_add.comp (Primrec.nat_add.comp (w996965.comp Primrec.fst)
      Primrec.fst) (Primrec.const 1))

theorem w431654 : Primrec₂ w012433 :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (w996965.comp Primrec.fst) Primrec.fst)
              (Primrec.const 1))
            w439788)
          Primrec.snd)
        Primrec.snd))
    (Primrec.nat_mul.comp Primrec.snd Primrec.fst)

theorem w023954 {T : ℕ → ℕ} (hT : Computable T) :
    Computable₂ (w549131 T) :=
  Primrec.nat_add.to_comp.comp Computable.snd
    (Primrec.nat_mul.to_comp.comp (hT.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp w439788.to_comp (Computable.const 1)))

theorem w275096 {T C : ℕ → ℕ} (hT : Computable T)
    (hC : Computable C) : Computable₂ (w360374 T C) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd w431654.to_comp)
      Computable.fst)
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp w439788.to_comp (Computable.const 1))
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.fst (hT.comp Computable.fst))
        (hC.comp Computable.fst)))

theorem w054131 (h₁ : w962916)
    (h₂ : w488151) (h₃ : w111533) (h₄ : w569825) :
    w412995 w708422 w047453 :=
  h₄ h₁ h₂ h₃

theorem w889111 (h₁ : w962916)
    (h₂ : w488151) (h₃ : w111533) (h₄ : w569825) :
    w984731 :=
  ⟨w708422, w047453, w374259.to_comp,
    w771666.to_comp, w054131 h₁ h₂ h₃ h₄⟩

theorem w110808 (h₁ : w962916)
    (h₂ : w488151) (h₃ : w111533) (h₄ : w569825)
    (h₅ : w744492) :
    w421118 (w549131 w708422)
      (w360374 w708422 w047453) (fun _ _ => 0) :=
  h₅ _ _ (w054131 h₁ h₂ h₃ h₄)

theorem w167756 (h₁ : w962916)
    (h₂ : w488151) (h₃ : w111533) (h₄ : w569825)
    (h₅ : w744492) : w698843 :=
  ⟨_, _, _, w023954 w374259.to_comp,
    w275096 w374259.to_comp
      w771666.to_comp,
    (Primrec₂.const 0).to_comp,
    w110808 h₁ h₂ h₃ h₄ h₅⟩

end w439130.w611278
