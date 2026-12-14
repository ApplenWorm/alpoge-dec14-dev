import P.M16746
import P.M87057
import P.M69354

set_option autoImplicit false
namespace w258468.w967378.Y
open MvPolynomial Set IntermediateField
open w848704 (w687479)
open w756626 (U)
open w258468.W (w199358 w488775)

theorem w352420 (w471864 : w258468.S.w803537) (w613083 : w258468.S.w665212) (w764216 : w258468.Y.w056011) (w454723 : w258468.Y.w681509) (w455305 : w756626.w316072) (w296653 : w756626.w126738) (sub : w803620.w456900) : w258468.Y.w639525 := by
  intro va
  obtain ⟨C, c1, c2⟩ := w454723
  refine ⟨w199358 7 (100 ^ 4), fun _ => le_rfl, fun s K ι _ _ _ _ _ N T κ c hT L _ _ ξ w902116 W le gt => ?_⟩
  have := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  refine v040221 sub (fun L _ _ ξ w902116 top W gt => ?_) ξ w902116 W le gt
  let _ : Algebra w687479 L := ((algebraMap K L).comp (algebraMap w687479 K)).toAlgebra
  have : IsScalarTower w687479 K L := .of_algebraMap_eq' rfl
  obtain ⟨d, w225860, V, τ, p₀, k, hV, hτ, rfl, H⟩ := v537254 (κ := κ) w455305 w296653 hT w902116 w613083 w471864 va c top gt
  have b : w488775 7 12 s (w199358 7 12 s) := le_rfl
  have w277002 : w488775 7 (100 ^ 4) s (w199358 7 12 s) := b.mono
  have w747348 : w488775 7 (100 ^ 4) s (C (U 27 (w199358 7 12 s))) := (w488775.v987712 (c1 _) (w488775.v987712 (w258468.w838288.W.w847157 27 _) b)).mono
  have w583709 : w488775 7 (100 ^ 4) s 2 := w488775.mono (j := 1) .v952775
  obtain ⟨q, m, z, ir⟩ := w847820 (S := {p | Sum.elim κ p ∈ {z | w756626.w943200 (U 27 (w199358 7 12 s)) (Sum.elim κ p₀) z}}) (p := p₀) fun _ _ => Iff.rfl
  obtain ⟨p, s1, s2, w624511⟩ := c2 (U 27 (w199358 7 12 s)) K ι _ {z | w756626.w943200 (U 27 (w199358 7 12 s)) (Sum.elim κ p₀) z} κ (k.trans (w756626.w187501 _ _)) (fun _ _ a b => w756626.w943200.trans b a) q m
  obtain ⟨T', -, t⟩ := w258468.w758792.S.v477196 (k := K) τ (w320200 V ξ) hτ
  have e := w764216 K L _ V (Fin d) (w320200 V ξ) (fun o l => .inl (o, l)) (w258468.w758792.S.gen K _ τ) _ (top ▸ fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField K L).FG) ir
    (fun p' a b => (t p' b).1 fun A r => a A (m.1.2 fun x y => (t x (H x y).1.1).2 (H x y).2 A r)) p₀ ⟨z, (H p₀ fun _ _ => Iff.rfl).1⟩ p ⟨fun A r => s2 r, (H p s1).1⟩ gt
  obtain ⟨a, a1, a2, a3⟩ := fin V w225860 (fun l r => (hV l r).trans w277002) ξ (fun o l => p (.inl (o, l))) (H p s1).1.1 (Φ := w258468.Y.w751243 (w199358 7 (100 ^ 4) s) κ)
    ⟨X none, w756626.w913296 w583709 _, aeval_X _ _, 1, (aeval_X _ _).trans_ne one_ne_zero⟩ fun o l => (w624511 _).imp fun P r => ⟨r.1.mono w747348, r.2⟩
  exact ⟨a, a1, a2, e.trans a3⟩
end w258468.w967378.Y
