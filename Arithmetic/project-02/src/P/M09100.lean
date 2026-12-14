import P.M15291
noncomputable section
namespace w439130.w893729.w052580
open Module NumberField KaehlerDifferential w285463
open Scheme (w799124)
open scoped ENNReal NNReal
open w667383
theorem w667383 : w359306 := by
  intro hB hG hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' h hV n s γ γ' hs h1 h2 h3
  obtain ⟨⟨hK', ht'⟩, w463900, w974735⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  have w282388 : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨f, hf, hsum⟩ := v746011 hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ h3
  have key := hV n _ (fun w => (γ (w.comap (algebraMap E L))).map (algebraMap E L))
    (fun w => (γ' (f w)).map (algebraMap E L)) ((w974735 n s).1 hs)
    (fun w => ⟨by rw [w126723]; exact (_root_.map_ne_zero _).2 (h1 _).1, fun i τ hτ => by
      rw [← (hG L K' hK' d' _ m ht' w282388 hD' hm τ n _).1, (w974735 n s).2]
      refine ((hG E K hK d t m ht d1 hd hm (τ.comp (algebraMap E L)) n s).1 _).trans_le ((h1 _).2 i _ ?_)
      rw [← hτ, InfinitePlace.comap_mk]⟩)
    (fun w => ⟨by rw [w126723]; exact (_root_.map_ne_zero _).2 (h2 _).1, fun i => by
      simp only [Matrix.map_apply, w644737]
      exact w463900 _ _ (hf w ▸ (h2 _).2 i)⟩) (by simpa only [w126723] using hfin)
  simp only [w126723] at key
  have e := v010040.w170630 E L fun v => Real.log (v (γ v).det)
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite ℚ E L
  have hpos : (0 : ℝ) < finrank E L := by exact_mod_cast finrank_pos
  rw [hsum] at key
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_add, ← e]
  exact key
end w439130.w893729.w052580
