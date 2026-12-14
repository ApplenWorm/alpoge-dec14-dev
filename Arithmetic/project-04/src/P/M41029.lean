import P.M16746
import P.M19827
import P.M63374
import P.M66159
import P.M69354
set_option autoImplicit false

noncomputable section
namespace w258468.w515011.Y
open MvPolynomial IntermediateField Set
open w848704 (w687479)

theorem w058720 (w352420 : w258468.Y.w639525) (w033404 : w258468.Y.w564082) (pow : w803620.w896348) (sub : w803620.w456900) (down : w803620.w825979) (w455305 : w756626.w316072) (w296653 : w756626.w126738)
    (w712678 : w756626.w314714) (ids : w756626.w511577) : w258468.Y.w348284 := by
  intro w269440 wp
  obtain ⟨C₁, w747348, w352420⟩ := w352420 w269440
  obtain ⟨C₂, w583709, w033404⟩ := w033404
  refine ⟨_, fun _ => le_rfl, fun s => ?_⟩
  intro K ι _ _ _ _ _ N T η n hT w942729 hd
  obtain ⟨_, L, _, _, ξ, a', b', W, hξ, -, -, hW, nb, gt⟩ := hd
  have le : W ≤ adjoin K (range ξ) := hW.trans_le (w972899 ξ a' b')
  clear hW
  obtain ⟨a, ha, a0, rfl⟩ := w352420 s K ι N T η n hT L ξ hξ W le gt
  obtain ⟨B, g, G, hB, hg, hG, hC⟩ := w375114 w838288.W.w847157 (w747348 s)
  obtain ⟨Ω, F, _, _, _, _, _, _, _, _, cl, al, _, e, w654577, rfl⟩ := v929462 η
  obtain ⟨R, M, _, _, _, _, _, _, _, _, _, _, ρ, j, q, d, t, y, z, θ, ω, w, e', rfl, top, hX, w281695, fr, tt, w297476, c1, c2, tb, w331580, w245187,
    ⟨P, P0, w237790, w188036⟩, hw, eq, gt', w011662⟩ := pre w455305 w296653 w712678 ids down F w654577 w942729 n hT hξ ha a0 gt nb hB hg hG
  obtain ⟨r, w575353, h1, h2, -⟩ := w402967.V.lead tb.1 P0 w237790 w188036
  obtain ⟨D, d', u, θ', P', d0, w988487, w753228, hx, p0, f670928, l⟩ := w033404 (w756626.U 3 G + 2) w687479 Ω R F M (Fin d) (Fin (N + 1) ⊕ ι) j q t y ω w e' cl al w281695 fr
    tt w297476 ⟨c1, tb, w331580, θ, w245187, r.1, fun z => w575353 (Subtype.ext z), w402967.V.w204939.2 ⟨h1, Fin.forall_fin_one.2 h2⟩⟩ c2 hw eq gt' w011662
  obtain ⟨ζ, h3, h4, h5⟩ := fin pow sub (fun E _ _ _ => w069090.Y.v602423 Ω K E) w654577 top w281695 D d0 w753228 (ack_pos 8 _)
    fun L _ _ _ _ => w042140 wp w281695 tt w988487 w753228 hx p0 f670928 l L
  exact ⟨_, hC _ (w583709 _), ζ, fun i => (hX _).1 (h3 i), fun x h => h4 x fun i => (hX _).2 (h i), h5⟩
end w258468.w515011.Y
