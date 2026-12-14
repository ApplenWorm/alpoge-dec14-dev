module

public import P.M34854
public import P.M74183

@[expose] public section

noncomputable section
open scoped BigOperators

namespace w920300.v349236.w785909.v949032

open w357961 w357961.w080701 w883580.Field w920300.v349236.w785909

variable {S : w923560} {D : Type} [Fintype D] [DecidableEq D] (L : w673210 S D)

theorem w541602 : w369767 fun ω => (L.v163401 S.r ω, L.V ω, L.A ω) := by
  have hdvd : S.P ^ S.r ∣ S.Ω := ⟨S.w, rfl⟩
  let g : ZMod S.Ω →+* ZMod (S.P ^ S.r) := ZMod.castHom hdvd (ZMod (S.P ^ S.r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let w988487 : w778835 D S.Ω →+ w778835 D (S.P ^ S.r) := AddMonoidHom.compLeft g.toAddMonoidHom D
  have w003901 : Function.Surjective w988487 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : w778835 D S.Ω × w778835 D S.w211167 × ((j : Fin S.r) → w778835 D (S.N (j + 1))) × (Fin S.r → w778835 D S.w245590) →+
      w778835 D (S.P ^ S.r) × w778835 D S.w211167 × ((j : Fin S.r) → w778835 D (S.N (j + 1))) :=
    w988487.prodMap ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _))
  have hf : Function.Surjective f := by
    rintro ⟨y, v, a⟩
    obtain ⟨x, hx⟩ := w003901 y
    exact ⟨(x, v, a, 0), by simp [f, hx]⟩
  have h := w369767.comp L.w405995 (w904530 f hf)
  convert h using 1
  funext ω
  simp [f, w988487, g, w673210.v163401]
  funext c
  show ((L.w110366 ω c).val : ZMod (S.P ^ S.r)) = ZMod.cast (L.w110366 ω c)
  rw [ZMod.cast_eq_val]

end w920300.v349236.w785909.v949032
