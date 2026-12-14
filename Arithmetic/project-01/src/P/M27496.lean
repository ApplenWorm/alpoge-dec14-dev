import P.M99403

set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain Module

namespace w341306.w618655

theorem w576600 : w087046 → w899759 → w711768 → w625984 → w144199 → w370456 → w441542 := by
  intro _ w283160 w582664 w281353 sh w845128
  obtain ⟨c, cc, hc⟩ := w845128
  refine ⟨fun σ => c σ + 1, Computable.succ.comp cc, fun n d d3 K _ _ S F hF w942729 => ?_⟩
  have n0 : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have w314287 := Finset.prod_pos fun v m => Nat.pos_of_ne_zero (n0 v m)
  obtain ⟨g, hg⟩ := hc (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) d3 K _ (map (algebraMap _ K) F) w314287
    (hF.map _) fun O o => by
    have m : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, algebraMap _ K x ∈ O := fun x => by
      rcases (w281353.2 K).1 O with rfl | ⟨v, rfl⟩
      · exact ValuationSubring.mem_top _
      · exact x.2 v fun h => (w281353.2 K).2 S v h o
    exact ⟨map ((algebraMap _ K).codRestrict O m) F, map_map _ _ F, ((w582664 n _ F).2.2.2.2.2.1 O _).2.2.2.2 w942729⟩
  have w966260 : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 w314287
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have w047994 := one_le_mul_of_one_le_of_one_le w966260 D1
  have b := w283160 (c (n + d)) 0 (finrank ℚ K) 0 0 _ 0 finrank_pos w047994
  refine ⟨g, fun α => ((sh K _).2.1 _ (w047994.trans b.1) (hg α)).trans (b.2.2.2.2.2.2.2.2.trans_eq ?_)⟩
  rw [Real.log_mul (one_pos.trans_le w966260).ne' (one_pos.trans_le D1).ne', Nat.cast_prod,
    Real.log_prod fun v m => Nat.cast_ne_zero.2 (n0 v m), w341306.w618655.v966035, add_assoc]

end w341306.w618655
