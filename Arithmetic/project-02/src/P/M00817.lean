import P.M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Algebra ℂ A]

theorem w920811 (I : Ideal A) (hI : I ≠ ⊥) (x : A →ₐ[ℂ] ℂ) :
    Module.rank ℂ (A ⧸ I * RingHom.ker x) = Module.rank ℂ (A ⧸ I) + 1 := by
  have hmax : (RingHom.ker x).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective x fun c => ⟨algebraMap ℂ A c, by simp⟩
  have hlt : I * RingHom.ker x < I := lt_of_le_of_ne Ideal.mul_le_left fun h =>
    hmax.ne_top (mul_left_cancel₀ hI (h.trans (Ideal.mul_top I).symm))
  obtain ⟨a, haI, ha⟩ := SetLike.exists_of_lt hlt
  have hsup : I * RingHom.ker x ⊔ Ideal.span {a} = I := by
    obtain ⟨J, w513829⟩ : I ∣ I * RingHom.ker x ⊔ Ideal.span {a} :=
      Ideal.dvd_iff_le.2 (sup_le hlt.le ((Ideal.span_singleton_le_iff_mem _).2 haI))
    have hle : RingHom.ker x ≤ J :=
      Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_left hI).1 (Ideal.dvd_iff_le.2 (w513829 ▸ le_sup_left)))
    by_cases hJ' : J = ⊤
    · rw [w513829, hJ', Ideal.mul_top]
    · rw [← hmax.eq_of_le hJ' hle] at w513829
      exact absurd (w513829 ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)) ha
  let π := (Ideal.Quotient.factorₐ ℂ hlt.le).toLinearMap
  have w441061 : LinearMap.ker π = Submodule.span ℂ {Ideal.Quotient.mk (I * RingHom.ker x) a} := by
    refine le_antisymm (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
      (Ideal.Quotient.eq_zero_iff_mem.2 haI))
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hy' : y ∈ I * RingHom.ker x ⊔ Ideal.span {a} := hsup.symm ▸ Ideal.Quotient.eq_zero_iff_mem.1 hy
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.1 hy'
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hw
    refine Submodule.mem_span_singleton.2 ⟨x r, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    have e : x r • a - (z + r * a) = a * (algebraMap ℂ A (x r) - r) - z := by
      rw [Algebra.smul_def]; ring
    rw [e]
    exact sub_mem (Ideal.mul_mem_mul haI (by simp [RingHom.mem_ker])) hz
  rw [LinearMap.rank_eq_of_surjective (f := π) (Ideal.Quotient.factor_surjective hlt.le), w441061,
    rank_span_set, Cardinal.mk_singleton]
  exact LinearIndepOn.singleton fun h => ha (Ideal.Quotient.eq_zero_iff_mem.1 h)

theorem w892013 (s : Multiset (A →ₐ[ℂ] ℂ)) (hs : ∀ x ∈ s, RingHom.ker x ≠ ⊥) :
    Module.rank ℂ (A ⧸ (s.map fun x => RingHom.ker x).prod) = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty =>
    have : Subsingleton (A ⧸ ((0 : Multiset (A →ₐ[ℂ] ℂ)).map fun x => RingHom.ker x).prod) :=
      Ideal.Quotient.subsingleton_iff.2 (by simp)
    rw [rank_subsingleton', Multiset.card_zero, Nat.cast_zero]
  | cons x s ih =>
    have hs' : ∀ y ∈ s, RingHom.ker y ≠ ⊥ := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, w920811 _ _ x, ih hs',
      Multiset.card_cons, Nat.cast_succ]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 h
    exact hs' y hy e

end w439130.w705092.w742786
