module
public import P.M51105

@[expose] public section

namespace w439130.V.w618655

private theorem w726273 {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b => G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem w109543 : w011933 := fun _ hG =>
  w726273 hG (w726273 hG (Computable.const 99) Computable.id) Computable.id

end w439130.V.w618655
