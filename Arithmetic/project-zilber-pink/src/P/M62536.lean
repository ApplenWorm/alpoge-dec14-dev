module
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

namespace w439130.w056416



theorem w453489 {A : Type*} [CommRing A] [IsNoetherianRing A]
    (h : ∀ (q : Ideal A) [q.IsMaximal], IsDomain (Localization.AtPrime q)) (f : A) :
    ∃ e : A, IsIdempotentElem e ∧ ∀ a, a * f = 0 ↔ a * e = a := by
  classical
  let I : Ideal A := LinearMap.ker (LinearMap.mulRight A f)
  have w703215 : ∀ a, a ∈ I ↔ a * f = 0 := fun a => by simp [I]
  have hle : I ≤ I ^ 2 := by
    refine Ideal.le_of_localization_maximal fun P hP => ?_
    have := h P
    by_cases hIP : I ≤ P
    · have hbot : Ideal.map (algebraMap A (Localization.AtPrime P)) I = ⊥ := by
        rw [Ideal.map_eq_bot_iff_le_ker]
        intro a ha
        rw [RingHom.mem_ker]
        have hf : algebraMap A (Localization.AtPrime P) f ≠ 0 := by
          intro h0
          obtain ⟨⟨s, hs⟩, w827350⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ f).1 h0
          exact hs (hIP ((w703215 s).2 w827350))
        have hz : algebraMap A (Localization.AtPrime P) a *
            algebraMap A (Localization.AtPrime P) f = 0 := by
          rw [← map_mul, (w703215 a).1 ha, map_zero]
        exact (mul_eq_zero.1 hz).resolve_right hf
      rw [hbot]
      exact bot_le
    · have hsq : ¬ I ^ 2 ≤ P := fun hsq => hIP (Ideal.IsPrime.le_of_pow_le hsq)
      rw [IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime P) hsq]
      exact le_top
  have w094532 : IsIdempotentElem I := by
    show I * I = I
    rw [← sq]
    exact le_antisymm (Ideal.pow_le_self two_ne_zero) hle
  obtain ⟨e, he, hIe⟩ := (Ideal.isIdempotentElem_iff_of_fg I (IsNoetherian.noetherian I)).1 w094532
  refine ⟨e, he, fun a => ?_⟩
  rw [← w703215, hIe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [smul_eq_mul, mul_assoc, he.eq]
  · intro ha
    exact ⟨a, by rw [smul_eq_mul, ha]⟩

theorem w784027 {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    (S : Submonoid A) [IsLocalization S A'] {f e : A} (he : ∀ a, a * f = 0 ↔ a * e = a) {u : A'}
    (hu : IsUnit u) (a : A') : a * (u * algebraMap A A' f) = 0 ↔ a * algebraMap A A' e = a := by
  rw [← mul_assoc, mul_comm a u, mul_assoc, hu.mul_right_eq_zero]
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj S a
  have hs : IsUnit (algebraMap A A' s) := IsLocalization.map_units A' s
  simp only at hxs
  have h1 : a * algebraMap A A' f = 0 ↔ algebraMap A A' (x * f) = 0 := by
    rw [← hs.mul_left_eq_zero, map_mul, ← hxs, mul_right_comm]
  have h2 : a * algebraMap A A' e = a ↔ algebraMap A A' (x * e) = algebraMap A A' x := by
    rw [← hs.mul_left_inj, map_mul, ← hxs, mul_right_comm]
  rw [h1, h2, IsLocalization.map_eq_zero_iff S, IsLocalization.eq_iff_exists S]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← mul_assoc]
    exact (he (c * x)).1 (by rw [mul_assoc]; exact hc)
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← mul_assoc]
    exact (he (c * x)).2 (by rw [mul_assoc]; exact hc)

theorem w991046 {A : Type*} [CommRing A] [IsNoetherianRing A] (n : Ideal A) [n.IsPrime]
    {f e : A} (hi : IsIdempotentElem e) (he : ∀ a, a * f = 0 ↔ a * e = a) (hf : ∀ ν : ℕ, f ∈ n ^ ν) :
    1 - e ∈ n := by
  have hmem : f ∈ (⨅ i : ℕ, n ^ i • ⊤ : Submodule A A) := by
    rw [Submodule.mem_iInf]
    intro i
    simpa [Ideal.smul_eq_mul] using hf i
  obtain ⟨⟨r, hr⟩, hrf⟩ := (n.mem_iInf_smul_pow_eq_bot_iff f).1 hmem
  rw [smul_eq_mul] at hrf
  have h1 : (1 - r) * f = 0 := by rw [sub_mul, one_mul, hrf, sub_self]
  have h2 : (1 - r) * (1 - e) ∈ n := by
    rw [mul_sub, mul_one, (he (1 - r)).1 h1, sub_self]
    exact n.zero_mem
  rcases Ideal.IsPrime.mem_or_mem inferInstance h2 with h | h
  · have w709795 : (1 : A) ∈ n := by simpa using n.add_mem h hr
    exact absurd ((Ideal.eq_top_iff_one n).2 w709795) (Ideal.IsPrime.ne_top inferInstance)
  · exact h

end w439130.w056416
