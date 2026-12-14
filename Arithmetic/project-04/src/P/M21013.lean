import P.M33989
import P.M28892

set_option autoImplicit false
noncomputable section
namespace w258468.w440191.W
open MvPolynomial IntermediateField Set Module w803620
open w848704 (w687479)
theorem w244963 (w676138 : w803620.w846000) (w401430 : w803620.w357598) (w790521 : w803620.w992987) (w761743 : w803620.w942037) (w511860 : w258468.w190694) (w493969 : w258468.W.w038654) : w258468.W.w543337 := by
  obtain ⟨c, cc, h⟩ := w493969
  refine ⟨c, fun s => w258468.W.w488775.mono (cc s), fun s k _ _ w733864 K _ _ ge n hn z D l u n0 f top ⟨P, P0, w544874, w495851⟩ ⟨w702372, u0, w884060, w907786⟩ _ => ?_⟩
  have := w684624 w687479 k
  have : Countable w687479 := w743976.w804376 ℚ w687479
  have : Countable k := by
    obtain ⟨T, hT⟩ := id w733864
    have := w743976.w455873 (F := w687479) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := w687479) (E := k)).surjective.countable
  obtain ⟨e⟩ := w743976.v602423 k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 k K f.fg ℂ
  have top' := w193338 j fr.1 top
  obtain ⟨D', f', -⟩ := (w676138 ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (w013702.v042171 fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => w661860 (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (w013702.v387518 j f.tb f.dual f'.dual) z a
  refine h s L (w401430.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans w544874, ?_⟩ ⟨w702372, (map_ne_zero j).2 u0, fun O d => ?_, fun b w277002 => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [w495851, map_zero])
  · exact (up (-1) l u (fun O d => (w884060 O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [w790521 k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (w000942 j _ (w761743 k K f.fg (Fin n) _ D f _).1).trans (w907786 b w277002)
  · obtain ⟨g, w586492, hg⟩ := w511860 k K f.fg (Fin n) _ D f w733864 l w702372 ((Submodule.ne_bot_iff _).2 ⟨u, w106561.2 fun O d => (w884060 O d).mono (inv_le_one_of_one_le₀ (w017923 _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 w586492, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (w942054 (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end w258468.w440191.W
