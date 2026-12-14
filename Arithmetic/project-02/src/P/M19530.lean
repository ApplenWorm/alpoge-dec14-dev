import P.M09808
import P.M50120
import P.M72761
import P.M30377

noncomputable section

namespace w439130.w902588.Pair

open Module Polynomial

namespace w363944

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem w855064
    (hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F')
    {U : Submodule k (F × F')} (hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0)
    {s : F × F'} (hs : s ∈ U) (hs1 : s.1 ≠ 0) {x : F × F'} (hx : x ∈ w390170 U hs)
    (hx1 : Transcendental k x.1) {t : F × F'} (ht : t ∈ w390170 U hs) (h1 : t.1 = 0) :
    t.2 = 0 := by
  have w724196 : ∀ r : k[X], aeval x r ∈ w390170 U hs := fun r =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (aeval_mem_adjoin_singleton k x)
  have hfst : ∀ w : F × F', w.1 = AlgHom.fst k F F' w := fun _ => rfl
  have hsnd : ∀ w : F × F', w.2 = AlgHom.snd k F F' w := fun _ => rfl
  have hx2 : Transcendental k x.2 := by
    rintro ⟨r, hr0, hr⟩
    refine hx1 ⟨r, hr0, ?_⟩
    have h := w413619 hsep hs hs1 (w724196 r)
      (by rw [hsnd, ← aeval_algHom_apply]; exact hr)
    rwa [hfst, ← aeval_algHom_apply] at h
  by_contra w342257
  have hnc : ∀ c : k, x.2 ≠ algebraMap k F' c := fun c h => hx2 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨d, c, hd, hc0, hsum⟩ := w131308 (hfin x.2 hnc) w342257
  let z : F × F' := ∑ i ∈ Finset.range d, aeval x (c i) * t ^ i
  have hz : z ∈ w390170 U hs :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (w724196 _) (Subalgebra.pow_mem _ ht _)
  have hz2 : z.2 = 0 := by
    rw [← hsum, hsnd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← aeval_algHom_apply]
    rfl
  have w922698 : z.1 = aeval x.1 (c 0) := by
    rw [hfst, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
    · rw [map_mul, map_pow, pow_zero, mul_one, ← aeval_algHom_apply]
      rfl
    · intro i _ hi
      rw [map_mul, map_pow]
      change _ * t.1 ^ i = 0
      rw [h1, zero_pow hi, mul_zero]
  have h := w413619 hsep hs hs1 hz hz2
  rw [w922698] at h
  exact hx1 ⟨c 0, hc0, h⟩

end w363944

open w363944 in
theorem w714954 : w700125 := by
  intro hC hB k F F' _ _ _ _ _ _ _ X X' g U w513829 hdim
  by_contra w713276
  have hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0 := fun n p hp h2 =>
    by_contra fun h1 => w713276 ⟨n, p, hp, h1, h2⟩
  have : IsAlgClosed k := w030724.w026728 (k := k) (F := F)
  have hpos : 0 < finrank k U := by omega
  have w061053 : ∀ u ∈ U, u.1 = 0 → u = 0 := fun u hu h => w513829.inj u hu (Or.inl h)
  have w642015 : ∀ u ∈ U, u.2 = 0 → u = 0 := fun u hu h => w513829.inj u hu (Or.inr h)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by
    rintro rfl
    rw [finrank_bot] at hpos
    exact lt_irrefl 0 hpos)
  have hs1 : s.1 ≠ 0 := fun h => hs0 (w061053 s hs h)
  have w344415 : s.2 ≠ 0 := fun h => hs0 (w642015 s hs h)
  have hx : ∃ x ∈ U, Transcendental k (x * s⁻¹).1 := by
    by_contra w264725
    have hle : U ≤ Submodule.span k {s} := by
      intro u hu
      have halg : IsAlgebraic k (u * s⁻¹).1 := not_not.mp fun h => w264725 ⟨u, hu, h⟩
      obtain ⟨c, hc⟩ := w944406 halg
      have h0 : u - c • s = 0 := w061053 _ (U.sub_mem hu (U.smul_mem c hs)) (by
        rw [Prod.fst_sub, Prod.smul_fst, Algebra.smul_def, ← hc, Prod.fst_mul, Prod.fst_inv,
          inv_mul_cancel_right₀ hs1, sub_self])
      rw [sub_eq_zero.mp h0]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self s)
    have h := Submodule.finrank_mono hle
    rw [finrank_span_singleton hs0] at h
    omega
  obtain ⟨x, hxU, hxt⟩ := hx
  have hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F' := fun y hy =>
    (hC.w438562 k F' y hy).1
  have hiff : ∀ n : ℕ, ∀ a ∈ U ^ n, a.1 = 0 ↔ a.2 = 0 := by
    intro n a ha
    refine ⟨fun h1 => ?_, hsep n a ha⟩
    have hx' : x * s⁻¹ ^ 1 ∈ w390170 U hs :=
      w413665 hs hs1 w344415 (by rwa [pow_one])
    rw [pow_one] at hx'
    have h := w855064 hfin hsep hs hs1 hx' hxt
      (w413665 hs hs1 w344415 ha) (by rw [Prod.fst_mul, h1, zero_mul])
    rw [Prod.snd_mul, Prod.pow_snd, Prod.snd_inv] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero w344415))
  have w744595 : finrank k (U.map (LinearMap.fst k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.fst k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (w061053 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.fst_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have w590809 : finrank k (U.map (LinearMap.snd k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.snd k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (w642015 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.snd_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have w717103 : ((2 : ℤ) • X.K + 0).v957260 = 4 * (g : ℤ) - 4 := by
    rw [add_zero, v211053.w276862, hC.w350606 k F X, w513829.w236986.1]
    ring
  have w413458 : ((2 : ℤ) • X'.K + 0).v957260 = 4 * (g : ℤ) - 4 := by
    rw [add_zero, v211053.w276862, hC.w350606 k F' X', w513829.w236986.2]
    ring
  have w399561 : U.map (LinearMap.fst k F F') ≤ w169090 k ((2 : ℤ) • X.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (w513829.le hu)).1
  have w400025 : U.map (LinearMap.snd k F F') ≤ w169090 k ((2 : ℤ) • X'.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (w513829.le hu)).2
  have w093507 := hB k F _ _ w399561 (by rw [w717103, w744595]; omega) (by rw [w744595]; omega)
  have w258076 := hB k F' _ _ w400025 (by rw [w413458, w590809]; omega) (by rw [w590809]; omega)
  have hG : ∀ {p : F × F'}, p ∈ w847076 U → (p.1 = 0 ↔ p.2 = 0) := fun hp =>
    w937019 hiff hp
  have w227263 : Function.Surjective ((AlgHom.fst k F F').comp (w847076 U).val) := by
    refine w502322 _ _ ?_ w093507 ?_
    · intro p hp hp1
      have hp2 : p.2 ≠ 0 := fun h => hp1 ((hG hp).mpr h)
      exact ⟨p⁻¹, w087682 hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.1 = 0
      · exact ⟨0, (w847076 U).zero_mem, by simp [h]⟩
      · have h2 : u'.2 ≠ 0 := fun h2 => h (by rw [w642015 u' hu' h2]; rfl)
        exact ⟨_, w114675 hu hu' h h2, rfl⟩
  have w369986 : Function.Surjective ((AlgHom.snd k F F').comp (w847076 U).val) := by
    refine w502322 _ _ ?_ w258076 ?_
    · intro p hp hp2
      have hp1 : p.1 ≠ 0 := fun h => hp2 ((hG hp).mp h)
      exact ⟨p⁻¹, w087682 hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.2 = 0
      · exact ⟨0, (w847076 U).zero_mem, by simp [h]⟩
      · have h1 : u'.1 ≠ 0 := fun h1 => h (by rw [w061053 u' hu' h1]; rfl)
        exact ⟨_, w114675 hu hu' h1 h, rfl⟩
  have w109289 : Function.Injective ((AlgHom.fst k F F').comp (w847076 U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').1 = 0 at hp
    exact Subtype.ext (Prod.ext hp ((hG p.2).mp hp))
  have w614640 : Function.Injective ((AlgHom.snd k F F').comp (w847076 U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').2 = 0 at hp
    exact Subtype.ext (Prod.ext ((hG p.2).mpr hp) hp)
  exact w513829.w560302.false
    ((AlgEquiv.ofBijective _ ⟨w109289, w227263⟩).symm.trans (AlgEquiv.ofBijective _ ⟨w614640, w369986⟩))

end w439130.w902588.Pair
