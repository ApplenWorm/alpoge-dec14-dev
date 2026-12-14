import P.M06805

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208

theorem v049468 {R L : Type} [CommRing R] [IsNoetherianRing R] [Field L] (ρ : R →+* L)
    [IsDedekindDomain ρ.range] (q : Ideal R) [q.IsPrime] (π : R) (w441061 : RingHom.ker ρ = Ideal.span {π}) (hπ : π ∉ q)
    (hm : (q ⊔ Ideal.span {π}).IsPrime) (hq : ∃ f ∈ q, ρ f ≠ 0) :
    ∃ s ∈ q, ρ s ≠ 0 ∧ ∃ u, u - 1 ∈ q ⊔ Ideal.span {π} ∧ ∀ f ∈ q, s ∣ u * f := by
  set r := ρ.rangeRestrict
  have hr : Function.Surjective r := ρ.rangeRestrict_surjective
  have hk : RingHom.ker r = Ideal.span {π} := by rw [RingHom.ker_rangeRestrict, w441061]
  have hQ : (q.map r).IsPrime := by
    have := Ideal.map_isPrime_of_surjective hr (I := q ⊔ Ideal.span {π}) (hk.le.trans le_sup_right)
    rwa [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker r).2 hk.ge, sup_bot_eq] at this
  have h0 : q.map r ≠ ⊥ := fun h => hq.elim fun f hf =>
    hf.2 (congrArg Subtype.val ((Ideal.map_eq_bot_iff_le_ker r).1 h hf.1))
  obtain ⟨s', hs, w344415⟩ := Ideal.exists_mem_pow_notMem_pow_succ _ h0 hQ.ne_top 1
  obtain ⟨s, hsq, rfl⟩ := (Ideal.mem_map_iff_of_surjective r hr).1 (pow_one (q.map r) ▸ hs)
  have he := Ideal.eq_prime_pow_of_succ_lt_of_le h0 (i := 1) (I := Ideal.span {r s} ⊔ q.map r ^ (1 + 1))
    (lt_of_le_of_ne le_sup_right fun h => w344415 (h.ge (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))))
    (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hs) (Ideal.pow_le_pow_right (by omega)))
  have hle : q ≤ Ideal.span {s} ⊔ (q ⊔ Ideal.span {π}) • q := fun f hf => by
    have : r f ∈ (Ideal.span {s} ⊔ q * q).map r := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_mul, ← sq, he, pow_one]
      exact Ideal.mem_map_of_mem r hf
    obtain ⟨x, hx, e⟩ := (Ideal.mem_map_iff_of_surjective r hr).1 this
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hk.le ((RingHom.sub_mem_ker_iff r).2 e.symm))
    have hxq : x ∈ q := sup_le ((Ideal.span_singleton_le_iff_mem _).2 hsq) Ideal.mul_le_left hx
    have hbq := (Ideal.IsPrime.mem_or_mem ‹q.IsPrime› (hb ▸ q.sub_mem hf hxq)).resolve_right hπ
    rw [show f = x + π * b by linear_combination -hb]
    exact add_mem (SetLike.le_def.1 (sup_le_sup_left (Ideal.mul_mono_left le_sup_left) _) hx)
      (Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self π)) hbq))
  obtain ⟨u, hu, h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (IsNoetherian.noetherian q) le_rfl hle
  exact ⟨s, hsq, fun h => w344415 (by rw [show r s = 0 from Subtype.ext h]; exact zero_mem _), u, hu,
    fun f hf => Ideal.mem_span_singleton.1 (h (Submodule.smul_mem_pointwise_smul f u q hf))⟩

end w439130.w705092.Field
