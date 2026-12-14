module
public import P.M72878

@[expose] public section

noncomputable section
namespace w439130.v875870.w110534
open NumberField Module w439130.v875870

variable {F : Type} [Field F] [NumberField F]
theorem w603624 {M : Type} [AddCommMonoid M] (f : w877358 F → M) (hf : (fun v : FinitePlace F => f (.inr v)).support.Finite) :
    ∑ᶠ w, f w = ∑ v : InfinitePlace F, f (.inl v) + ∑ᶠ v : FinitePlace F, f (.inr v) := by
  classical
  have hsub : Function.support f ⊆ ((Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset : Set (w877358 F)) := by
    rintro (v | v) w573381
    · simp
    · simpa using w573381
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_disjSum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset) (by simp)]

theorem w683560 {x : F} (hx : x ≠ 0) : {w : w877358 F | w.norm x ≠ 1}.Finite := by
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → w877358 F)).union
    ((FinitePlace.hasFiniteMulSupport hx).image Sum.inr)).subset ?_
  rintro (v | v) w573381
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, w573381, rfl⟩

theorem w075626 {x : F} (hx : x ≠ 0) : ∑ᶠ w : w877358 F, Real.log (w.norm x) = 0 := by
  have hpos : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have hfin : (fun v : FinitePlace F => Real.log (w877358.norm (Sum.inr v) x)).support.Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v w573381 => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at w573381 ⊢
    intro h
    exact w573381 (by simp [w877358.norm, h])
  rw [w603624 _ hfin]
  simp only [w877358.norm]
  rw [← Real.log_finprod hpos, ← Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.2 hx) _).ne',
    ← Real.log_mul (Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.2 hx) _).ne'
      (finprod_ne_zero fun v => (hpos v).ne'), prod_abs_eq_one hx, Real.log_one]
end w439130.v875870.w110534
