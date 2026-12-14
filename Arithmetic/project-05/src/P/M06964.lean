module
public import P.M01553

@[expose] public section

namespace w439130.w859866.w451509

namespace w849099

theorem w383533 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun p : ℕ × ℕ => T (p.1 + 1) p.2 :=
  hT.comp (Primrec.succ.to_comp.comp Computable.fst) Computable.snd

theorem w983917 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (w430385 T) := by
  have hq : Computable fun p : ℕ × ℕ => 3 * p.1 :=
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst).to_comp
  exact Primrec.nat_mul.to_comp.comp hq (w383533 hT)

theorem w556587 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (w313165 T) :=
  hT.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)).to_comp
    (Computable.const 3)

end w849099

open w849099 in
theorem w849946 : w849099 := fun _ hT =>
  ⟨w983917 hT, w556587 hT⟩

end w439130.w859866.w451509
