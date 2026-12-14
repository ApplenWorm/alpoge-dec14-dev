import P.M29179

noncomputable section

namespace w439130.w165290

open Classical w439130.w469703 w439130.w057554 w439130.w559789
open Equiv

namespace w685646
open Polynomial IntermediateField

theorem fin {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {α : K} {x y : F} (h : w624042 D α x y) : FiniteDimensional K⟮x⟯ F := by
  let L := K⟮x⟯
  have hx : x ∈ L := IntermediateField.mem_adjoin_simple_self K x
  let w229205 : L := ⟨x, hx⟩
  let P : L[X] := X ^ 2 + C (algebraMap K L α * w229205 + 1) * X - C (w229205 ^ 3)
  have hP : P.Monic := by
    simp only [P]
    monicity!
  have hy : IsIntegral L y := by
    refine ⟨P, hP, ?_⟩
    simp only [P, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
      eval₂_pow]
    have e1 : algebraMap L F w229205 = x := rfl
    have e2 : algebraMap L F (algebraMap K L α) = algebraMap K F α := rfl
    simp only [map_add, map_mul, map_pow, map_one, e1, e2]
    linear_combination h.eq
  have htop : L⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := K),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact h.gen
  have := IntermediateField.adjoin.finiteDimensional hy
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem w482450 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} {α : K} {x y : F} (h : w624042 D α x y) : w030724 K F := by
  refine ⟨⟨x, h.free, fin h⟩, fun z hz => ?_⟩
  have hi : IsIntegral K z := hz.isIntegral
  have h1 : (minpoly K z).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
    exact natDegree_eq_of_degree_eq_some this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩

end w685646

theorem w685646 : w222185 := by
  intro w610815 w849866 w035643 w864562 w976806 w915272 p _ k L _ _ _ _ e f t y hp3 hsq w795580 w065700
  obtain ⟨F, w768789, iA, D, j, κ, E, ⟨α, x, y', hT, hD⟩, hj, hκ, hDE, w618899⟩ :=
    w849866 p k L e f t y hp3 hsq w795580 w065700
  refine ⟨F, w768789, iA, D, j, κ, E, fun hp2 => ?_, hj, hκ, hDE, w618899⟩
  have w353514 : α ^ 3 ≠ 27 := by
    rcases hT with ⟨_, h2⟩ | h1
    · intro h0
      rw [h0, sub_self, norm_zero] at h2
      exact zero_ne_one h2
    · intro h0
      have hn : ‖α‖ ^ 3 ≤ 1 := by
        rw [← norm_pow, h0]
        exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ h1 (by norm_num)
      linarith
  have w948087 : v078632 D := w035643 p F D α x y' hD w353514
  have hC : w030724 (PadicAlgCl p) F := w685646.w482450 hD
  obtain ⟨l, hl⟩ := w610815 p
  obtain ⟨A, hA⟩ : ∃ A : v420879 l D, A.w514595 := by
    rcases hT with ⟨h1, h2⟩ | h1
    · exact w864562 p F D l α x y' hl hD h1 h2
    · exact w976806 p F D l α x y' hl hD h1
  exact ⟨w948087, hC, w915272 p F D hp2 l A hA w948087⟩

end w439130.w165290
