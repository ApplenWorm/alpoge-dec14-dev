import P.M69025

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w488083 : w258784 := by
  intro cl g P hP S G C hC hc
  obtain ⟨p₀⟩ := hP
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom
  have hmem : ∀ (j : ℕ) (n : ℤ), (fun p => ((C p).f j).coeff n) ∈ S := fun j n => by
    simpa [w569116.c] using hc j (n + j)
  have w937357 : ∀ p (j : ℕ), w523920 (j + 2 * g : ℕ) ((C p).f j) := fun p j n hn =>
    (cl g ℂ (C p) (hC p).1).2.2.1 j n (by omega) (by omega)
  let f₀ : ℕ → S⸨X⸩ := fun j => HahnSeries.ofSuppBddBelow (fun n => ⟨_, hmem j n⟩) ⟨-(j + 2 * g : ℕ), fun n hn =>
    not_lt.1 fun h => hn (Subtype.ext (funext fun p => w937357 p j n h))⟩
  have w428092 : ∀ p j, v878620 (ev p) (f₀ j) = (C p).f j := fun p j => HahnSeries.ext rfl
  have w855606 : ∀ y z : S⸨X⸩, (∀ p, v878620 (ev p) y = v878620 (ev p) z) → y = z := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (funext fun p => congrArg (·.coeff n) (h p)))
  refine ⟨⟨G, f₀⟩, ⟨(hC p₀).2 ▸ (hC p₀).1.card, (hC p₀).2 ▸ (hC p₀).1.range, w855606 _ _ fun p => ?_,
    fun j hj => w855606 _ _ fun p => ?_, fun j hj i hi => Subtype.ext (funext fun p => ?_), fun i j => ?_⟩, fun p => ?_⟩
  · rw [w428092, map_one, (hC p).1.one]
  · rw [w428092, map_zero, (hC p).1.zero j ((hC p).2 ▸ hj)]
  · refine ((hC p).1.w730648 j ((hC p).2 ▸ hj) i ((hC p).2 ▸ hi)).trans ?_
    split_ifs <;> rfl
  · have h : f₀ i * f₀ j = ∑ l ∈ Finset.range ((i + 2 * g) + (j + 2 * g) + 1),
        (f₀ i * f₀ j).coeff (-(l : ℤ)) • f₀ l := w855606 _ _ fun p => by
      have hy : v878620 (ev p) (f₀ i * f₀ j) = (C p).f i * (C p).f j := by rw [map_mul, w428092, w428092]
      rw [hy, (cl g ℂ (C p) (hC p).1).2.1 _
        (mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)) ((i + 2 * g) + (j + 2 * g))
        (by rw [Nat.cast_add]; exact (w937357 p i).mul (w937357 p j)), map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [w244130, w428092, ← hy]; rfl
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · exact congrArg₂ w569116.mk (hC p).2.symm (funext (w428092 p))

end w439130.w705092.w742786
