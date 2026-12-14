import P.M55354

set_option autoImplicit false
noncomputable section
namespace w258468.w440191
open IntermediateField Set
open w740347.w196953.J (w707046)
theorem w242246 {k K ι : Type} [Field k] [Field K] [Algebra k K] {x : ι → K} (h : adjoin k (range x) = ⊤) (o : 1 ∈ range x) {b : ι} (n : x b ≠ 0) :
    adjoin k (range fun l => x l / x b) = ⊤ := by
  obtain ⟨c, e⟩ := o
  refine top_unique (h.ge.trans (adjoin_le_iff.2 ?_))
  rintro _ ⟨l, rfl⟩
  have : x l / x b / (x c / x b) ∈ _ := (adjoin k (range fun l => x l / x b)).div_mem (subset_adjoin k _ ⟨l, rfl⟩) (subset_adjoin k _ ⟨c, rfl⟩)
  rwa [e, div_div_div_cancel_right₀ n, div_one] at this
theorem w400501 {K : Type} [Field K] (O : ValuationSubring K) (g : K) {c : K} (n : c ≠ 0) : g / c ∈ O ↔ O.valuation g ≤ O.valuation c := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 n)]
theorem w606828 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (jac : w258468.w412175) (w599338 : w258468.w211356) (w038255 : w258468.w365185) (w170514 : w258468.w786402) : w258468.w334258 := by
  intro k K _ _ _ _ fg σ _ _ z D w357546 ι _ x top ac o w942729
  have t := fun b => w242246 top o (w942729 b).1
  have j := fun b => jac k K fg σ z D w357546 ι _ (t b) ac (w942729 b).2
  refine ⟨fun O b ⟨_, h, u, i, w269440, hu⟩ => ?_, fun m g h => w803620.w106561.2 fun O w726233 => ?_⟩
  · obtain ⟨J, Δ, w036286, v, tb⟩ := j b O (w102785 k K fg σ O u i w269440).1.2 h
    exact ⟨J, w599338 k K fg σ z D w357546 ι _ (t b) J Δ O u i w036286 tb h v w269440 hu⟩
  haveI : Nonempty ι := ⟨o.choose⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => O.valuation (x l)
  have mem : ∀ l, x l / x b ∈ O := fun l => (w400501 O _ (w942729 b).1).2 (hb l)
  obtain ⟨J, Δ, w036286, v, tb⟩ := j b O w726233.2 mem
  have n := pow_ne_zero m ((w676138 k K fg σ _ tb).2 z D w357546).1
  refine ⟨_, fun a => mem (J a), ?_⟩
  rw [one_mul, ← map_pow]
  refine (w400501 O g n).1 (by_contra fun q => ?_)
  obtain ⟨O', u, i, w269440, hu, m', v', q'⟩ := w038255 k K fg σ z D w357546 ι _ (t b) Δ w036286.1 _ ⟨O, w726233.2, mem, v, q⟩
  have := ((w170514 k K fg σ z D w357546 O' _ (w102785 k K fg σ O' u i w269440).1.2 (w599338 k K fg σ z D w357546 ι _ (t b) J Δ O' u i w036286 tb m' v' w269440 hu)).2.1 m g 1).1
    (h O' b ⟨(w942729 b).1, m', u, i, w269440, hu⟩)
  rw [one_mul, ← map_pow] at this
  exact q' ((w400501 O' g n).2 this)
end w258468.w440191
