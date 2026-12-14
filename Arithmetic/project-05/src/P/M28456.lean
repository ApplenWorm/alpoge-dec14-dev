module
public import P.M01553

@[expose] public section

namespace w439130.w859866.w451509

namespace w592498

theorem w008491 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => w313165 T x.1 :=
  hT.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
    (Primrec.const 1)).to_comp (Computable.const 3)

theorem w901014 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => 8 * x.1 * (w313165 T x.1 + 1) :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.fst).to_comp
    (Computable.succ.comp (w008491 hT))

theorem w660165 (hB : w513201) {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => w812922 x.1 x.2.1 (w313165 T x.1) := by
  have hg : Computable fun x : ℕ × ℕ × ℕ => (x.1, x.2.1, w313165 T x.1) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair (w008491 hT))
  exact Computable.of_eq (hB.comp hg) fun _ => rfl

end w592498

open w592498 in
theorem w176439 :
    ∀ (_ : w092470) (_ : w513201), w592498 := by
  intro hS hB T hT
  exact (hS.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    ((Computable.snd.comp Computable.snd).pair ((w901014 hT).pair (w660165 hB hT)))))).of_eq
    fun _ => rfl

end w439130.w859866.w451509
