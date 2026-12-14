import P.M45366
import P.M16427
import P.M79693
import P.M10042
set_option autoImplicit false

open MvPolynomial w341306 w439130 w439130.w772194

namespace w675311.B

theorem w774216 : v795747.w941595 → w341306.w752521 → w668506 := by
  intro lm w015032 k E _ _ _ _ T t w504903
  have fg : (⊤ : IntermediateField k E).FG := w504903 ▸ IntermediateField.fg_adjoin_of_finite t
  obtain ⟨p, τ, tb⟩ := w675311.w840377.v469795 fg
  obtain ⟨M, x, x0, w106960, w008801, w124289, w138478⟩ := w658096.v317341 t w504903
  obtain ⟨δ, hδ⟩ := (w015032 k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, w106960, w008801⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (w106960 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.w667821 b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, (x 0 / x (b₀ b))⁻¹ = x (b₀ b) := fun b => by rw [x0, one_div, inv_inv]
  choose S s w321856 using fun b => w803503.w312980 (A := Y.w667821 b) (P := fun σ => w658096.w585939 δ (fun i => Y.x i / Y.x b) (Y.w667821 b) σ) fun q u => by
    obtain ⟨z, a, l, w617143, w020316, -⟩ := h b q u
    exact w658096.w305471 (γ := fun i => Y.x i / Y.x b) (A := Y.w667821 b) (fun l => Algebra.subset_adjoin (Set.mem_range_self l)) (w803503.v407508 Y.w501751 Y.x_zero (Y.x_ne b)) hδ q (fun i => (w617143 i).1) w020316
  choose z D d1 d2 d3 using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  obtain ⟨B, hB⟩ : ∃ B : (Σ b, S b) → Subalgebra k E, ∀ ν, B ν = Algebra.adjoin k (Set.range (fun i => Y.x i / Y.x ν.1) ∪ {((ν.2.1 : Y.w667821 ν.1) : E)⁻¹, (x 0 / x (b₀ ν.1))⁻¹}) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨q, p, fun ν => B (e.symm ν), fun ν => z (e.symm ν), fun ν => D (e.symm ν), fun ν => ?_, fun O o w874907 => ?_⟩
  · beta_reduce
    generalize e.symm ν = ν
    obtain ⟨r1, r2, w080042, w773159⟩ := w658096.ring (γ := fun i => Y.x i / Y.x ν.1) (A := Y.w667821 ν.1) rfl (s ν.1 ν.2.1 ν.2.2).1 ν.2.1.2 (m ν.1 0) (hB ν)
    refine ⟨Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.toFinite _), (hB ν).symm⟩, fun a u => ?_, ⟨fg, w618352.v469795 (w015032 k E).1 δ τ _ tb hδ (d1 ν), d2 ν⟩,
      fun i => ⟨w080042 _ (d3 ν i).1, w080042 _ (d3 ν i).2.1, w773159 _ (d3 ν i).2.2⟩⟩
    rcases eq_or_ne a 0 with rfl | n
    · exact zero_mem _
    · obtain ⟨i, rfl⟩ := w124289 a u n
      rw [w] at r2
      have := mul_mem (r1 (m ν.1 i)) r2
      rwa [div_mul_cancel₀ (x i) (w106960 (b₀ ν.1))] at this
  · obtain ⟨b, c⟩ := w803503.v642218 Y.x_ne O o
    obtain ⟨σ, u, v⟩ := w321856 b O c
    refine ⟨e ⟨b, σ, u⟩, ?_⟩
    beta_reduce
    rw [e.symm_apply_apply, hB]
    refine fun a => w658096.v121055 O o ?_ a
    rintro a (t | rfl | rfl)
    · exact c a (Algebra.subset_adjoin t)
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])
    · rw [w]
      exact (w138478 (b₀ b)).elim (fun g => g.symm ▸ O.one_mem) fun g => w874907 g

end w675311.B
