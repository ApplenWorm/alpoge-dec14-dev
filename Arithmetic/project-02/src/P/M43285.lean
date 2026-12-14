module
public import P.M69270
public import P.M57506
public import P.M90084
public import P.M63277
public import P.M62798

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

theorem w469155 : w091400 := by
  classical
  intro K _ _ n g D A hA hK w s f hw _ _ _ w557112 w257099
  refine w611755 A _ w557112 s fun I => ?_
  set y := (Matrix.of fun i => w (I i)).det / f
  by_cases hy0 : y = 0
  · exact ⟨1, one_pos, by rw [hy0, zero_pow one_ne_zero, zero_div]; exact isIntegral_zero⟩
  refine w895747 A (w557112 I) s (by_contra fun hs => ?_)
  have hAB : A ≤ Algebra.adjoin ℚ (insert y⁻¹ (A : Set K)) :=
    fun a ha => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha)
  have w237880 : (Algebra.adjoin ℚ (insert y⁻¹ (A : Set K))).FG := by
    obtain ⟨S, hS⟩ := hA
    refine ⟨insert y⁻¹ S, ?_⟩
    rw [Finset.coe_insert, ← Algebra.adjoin_insert_adjoin, hS]
  obtain ⟨O, δ, hO, hδ, w290170⟩ := w904178 _ w237880
    (fun x => by obtain ⟨p, hp, q, hq, rfl⟩ := hK x; exact ⟨p, hAB hp, q, hAB hq, rfl⟩) hs
  exact w290170 (w172386 D A w s f hw w257099 O (fun a ha => hO a (hAB ha)) δ
    (fun a ha => hδ a (hAB ha)) I hy0 (hO _ (Algebra.subset_adjoin (Set.mem_insert _ _))))

end w387988.w607049
