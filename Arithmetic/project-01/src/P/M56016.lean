import P.M17918
set_option autoImplicit false

namespace w675311.C
open Filter w341306 w341306.w618655 w675311.E

theorem w750104 : w725441 → w274386 → w871199 := by
  intro o ce ι K _ _ _ p m y τ π top w465623 w837908 h
  obtain ⟨q, c, z, Ξ, t, h1, h2, h3⟩ := ce ι K p m y τ π w465623 h
  obtain ⟨δ, e2⟩ := (o.w643805 ℚ K).2.1 p τ w465623
  have w136914 : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have w674330 : ∀ (O : ValuationSubring K), ∀ x ∈ O, 1 ≤ O.valuation (w439204 x) := fun O x a => by
    unfold w439204
    split_ifs with n
    · exact (map_one _).ge
    exact w136914 O _ (inv_ne_zero n) ((inv_inv x).symm ▸ a)
  have w482155 : ∀ (O : ValuationSubring K) h, (∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (t h ∘ I) ∈ O) → (∀ u, Ξ h u ∈ O) → ∀ u, 1 ≤ O.valuation (v382616 τ π (Ξ h) (t h) u) := by
    rintro O h a b (⟨_ | i, I⟩ | u)
    exacts [w674330 O _ (a 0 I), w674330 O _ (a i.succ I), w674330 O _ (b u)]
  have w321856 : ∀ᶠ k in atTop, v665085 k y τ π z Ξ t := (o.w586143 Unit _ K c _ _ _ fun O v _ => (h3 O v).imp fun h r k _ => w482155 O h r.1 (fun u => (r.2 u).1) k).and
    (o.w586143 ι _ K c y _ _ fun O v w => (h3 O v).imp fun h r k => by
      rcases k with k | u
      · exact fun _ => w482155 O h r.1 (fun u => (r.2 u).1) k
      intro a
      show 1 ≤ O.valuation (w407273 _ _)
      unfold w407273
      split_ifs with n
      · exact (map_one _).ge
      have e := ((r.2 _).2 w).resolve_right (w136914 O _ (fun e => n (by simp [e])) a).not_gt
      rcases u with u | u
      · exact e.ge
      · exact ((map_inv₀ _ _).trans ((congrArg _ e).trans inv_one)).ge)
  have w705934 := fun t => (o.sized ι K y t).1 (top.ge IntermediateField.mem_top)
  have w022064 := fun l => ((o.sized _ K τ (z l)).2 (isAlgebraic_algebraMap (⟨z l, (h1 l).2⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).2 δ e2
  filter_upwards [w321856, eventually_ge_atTop q, eventually_ge_atTop c, eventually_ge_atTop m, eventually_all.2 fun I => w705934 (π I), eventually_all.2 fun a => w705934 (τ a),
    eventually_all.2 fun l => (w705934 (z l)).and (w022064 l), eventually_all.2 fun h => (eventually_all.2 fun u => w705934 (Ξ h u)).and
      (eventually_all.2 fun a => eventually_all.2 fun b => w705934 (t h a b))] with b a1 a2 a3 w560602 w531508 w142267 a7 w955566 E
  exact ⟨q, a2, c, a3, m, w560602, z, fun l a => δ a (z l), Ξ, t, π, fun P _ w => (w465623.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P w,
    w837908, w531508, fun a => ⟨w465623.ne_zero a, w142267 a⟩, fun l => ⟨(h1 l).1, a7 l⟩, fun h => ⟨(w955566 h).1, fun a i => ⟨(w955566 h).2 a i, (h2 h (δ i) a).symm.trans (e2 i a)⟩⟩, a1⟩

end w675311.C
