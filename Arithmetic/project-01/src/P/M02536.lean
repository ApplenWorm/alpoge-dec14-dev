import Mathlib
import P.M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w868203

open w733392.w556726 w733392.w556726.Z Filter Topology

theorem w802126 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.toEquiv.symm
  exact Set.countable_coe_iff.mp this

theorem w584159 (L : PeriodPair) (c : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c := by
  have h1 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hc : ContinuousAt (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) 0 :=
    (((continuous_pow 2).continuousAt.mul h1).add continuousAt_const).sub
      ((continuous_pow 2).continuousAt.mul continuousAt_const)
  have ht : Tendsto (fun z : ℂ => z ^ 2 * L.weierstrassPExcept 0 z + 1 - z ^ 2 * c) (𝓝 0)
      (𝓝 1) := by
    have := hc.tendsto
    simpa using this
  have w000881 := (ht.eventually_ne one_ne_zero).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  filter_upwards [w000881, self_mem_nhdsWithin] with z hz w333658 heq
  apply hz
  have h := L.ite_eq_one_sub_sq_mul_weierstrassP 0 L.lattice.zero_mem z
  rw [if_neg (show z ≠ 0 from w333658)] at h
  have h2 : (z - 0) ^ 2 / (0 : ℂ) ^ 2 = 0 := by simp
  rw [h2] at h
  linear_combination -h + z ^ 2 * heq

theorem w580182 (L : PeriodPair) (c : ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z ≠ c ∧ L.weierstrassP (2 * z) ≠ c := by
  have w342257 : Tendsto (fun z : ℂ => 2 * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => 2 * z) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  exact (w584159 L c).and (w342257.eventually (w584159 L c))

end w733392.w556726.w868203

namespace w733392.w556726

open w733392.w556726.Z w733392.w556726.w868203

theorem w249491 : Z.w983124 := by
  intro l Λ p hp J Γ
  classical
  have key : ∀ i : Fin 4, ∃ t : ℂ, (∀ γ ∈ Γ, 2 * (t + γ i) ∉ (Λ.w683382 i).lattice) ∧
      ∀ c : ℂ, w139685 i - MvPolynomial.C c ∈ p →
        2 * t ∉ (Λ.w683382 i).lattice ∧ Λ.v617636 i t ≠ c ∧ Λ.v617636 i (2 * t) ≠ c := by
    intro i
    obtain ⟨c', hc'⟩ : ∃ c' : ℂ, ∀ c, w139685 i - MvPolynomial.C c ∈ p → c = c' := by
      by_cases hex : ∃ c0, w139685 i - MvPolynomial.C c0 ∈ p
      · obtain ⟨c0, hc0⟩ := hex
        refine ⟨c0, fun c hc => ?_⟩
        by_contra w713276
        have hd : MvPolynomial.C (c0 - c) ∈ p := by
          have := p.sub_mem hc hc0
          rwa [show (w139685 i - MvPolynomial.C c) - (w139685 i - MvPolynomial.C c0) =
            MvPolynomial.C (c0 - c) by rw [map_sub]; ring] at this
        have hu : IsUnit (MvPolynomial.C (c0 - c) : w704041) :=
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm w713276))).map MvPolynomial.C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hd hu)
      · exact ⟨0, fun c hc => absurd ⟨c, hc⟩ hex⟩
    have w000881 := w580182 (Λ.w683382 i) (c' + v150566 l / 3)
    obtain ⟨U, hUo, w362238, w455757⟩ := mem_nhdsWithin.mp w000881
    let w839332 : Set ℂ := ({0} ∪ {t | 2 * t ∈ (Λ.w683382 i).lattice}) ∪
      ⋃ γ ∈ Γ, {t | 2 * (t + γ i) ∈ (Λ.w683382 i).lattice}
    have w967068 : w839332.Countable := by
      have hL := w802126 (Λ.w683382 i)
      refine ((Set.countable_singleton 0).union ?_).union ?_
      · refine (hL.image fun s => s / 2).mono ?_
        intro t ht
        exact ⟨2 * t, ht, by ring⟩
      · refine Set.Countable.biUnion Γ.countable_toSet fun γ _ => ?_
        refine (hL.image fun s => s / 2 - γ i).mono ?_
        intro t ht
        exact ⟨2 * (t + γ i), ht, by ring⟩
    obtain ⟨t, w371273, htU⟩ := (w967068.dense_compl ℂ).exists_mem_open hUo ⟨0, w362238⟩
    have w846707 : t ≠ 0 := fun h => w371273 (Or.inl (Or.inl (Set.mem_singleton_iff.mpr h)))
    have hP := w455757 ⟨htU, w846707⟩
    refine ⟨t, fun γ hγ hmem => w371273 (Or.inr (Set.mem_iUnion₂.mpr ⟨γ, hγ, hmem⟩)),
      fun c hc => ⟨fun hm => w371273 (Or.inl (Or.inr hm)), ?_, ?_⟩⟩
    · rw [hc' c hc]
      intro h
      apply hP.1
      simp only [v885827.v617636] at h
      linear_combination h
    · rw [hc' c hc]
      intro h
      apply hP.2
      simp only [v885827.v617636] at h
      linear_combination h
  choose t ht using key
  refine ⟨fun i => if i ∈ J then t i else 0, ?_, fun i hi => ?_⟩
  · intro i hi
    simp [hi]
  · simp only [if_pos hi]
    exact ht i

end w733392.w556726
