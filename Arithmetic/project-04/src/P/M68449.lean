module

public import P.M78254

@[expose] public section

namespace w387988

open Filter Topology

private lemma w813016 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    0 ≤ meromorphicOrderAt L.derivWeierstrassP w :=
  (L.analyticOnNhd_derivWeierstrassP w hw).meromorphicOrderAt_nonneg

private lemma w796383 (L : PeriodPair) {u t : ℂ}
    (h : u + t ∉ L.lattice) : ContinuousAt (fun w ↦ L.derivWeierstrassP (w + t)) u :=
  ContinuousAt.comp (g := L.derivWeierstrassP) (f := fun w ↦ w + t)
    (L.analyticOnNhd_derivWeierstrassP _ h).continuousAt (by fun_prop)

theorem w691829 : w384314 := by
  intro w010401 w585495 w969528 w582620 L L' s hs hEven z hz
  obtain ⟨hle, hsL, w265636, w143152⟩ := hs
  have h0s : (0 : ℂ) ∉ s := fun h ↦ (hsL 0 h).2 (zero_mem _)
  set s' := insert (0 : ℂ) s with hs'
  have w135881 : ∀ t ∈ s', t ∈ L'.lattice := by
    simp only [hs', Finset.mem_insert, forall_eq_or_imp]
    exact ⟨zero_mem _, fun t ht ↦ (hsL t ht).1⟩
  have w365315 : ∀ t ∈ s', ∀ t' ∈ s', t - t' ∈ L.lattice → t = t' := by
    intro t ht t' ht' h
    rcases Finset.mem_insert.1 ht with rfl | ht <;> rcases Finset.mem_insert.1 ht' with rfl | ht'
    · rfl
    · exact ((hsL t' ht').2 (by simpa using neg_mem h)).elim
    · exact ((hsL t ht).2 (by simpa using h)).elim
    · exact w265636 t ht t' ht' h
  have w809895 : ∀ x ∈ L'.lattice, ∃ t ∈ s', x - t ∈ L.lattice := by
    intro x hx
    rcases w143152 x hx with h | ⟨t, ht, h⟩
    · exact ⟨0, Finset.mem_insert_self _ _, by simpa using h⟩
    · exact ⟨t, Finset.mem_insert_of_mem ht, h⟩
  set f : ℂ → ℂ := ∏ t ∈ s', fun u ↦ L.derivWeierstrassP (u + t) with hf
  have hfu : ∀ u, f u = L.derivWeierstrassP u * ∏ t ∈ s, L.derivWeierstrassP (u + t) := by
    intro u
    simp [hf, hs', Finset.prod_apply, Finset.prod_insert h0s]
  have w926604 : ∀ t : ℂ, Meromorphic fun u ↦ L.derivWeierstrassP (u + t) := fun t ↦
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.2 L.meromorphic_derivWeierstrassP
  have w472461 : ∀ u, meromorphicOrderAt f u =
      ∑ t ∈ s', meromorphicOrderAt L.derivWeierstrassP (u + t) := by
    intro u
    rw [hf, meromorphicOrderAt_prod fun t _ ↦ w926604 t u]
    exact Finset.sum_congr rfl fun t _ ↦
      meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt
  have w220781 : ∀ u, ∀ t₀ ∈ s', (∀ t ∈ s'.erase t₀, u + t ∉ L.lattice) →
      ∀ a, a ≤ meromorphicOrderAt L.derivWeierstrassP (u + t₀) →
        a ≤ meromorphicOrderAt f u := by
    intro u t₀ ht₀ hoff a ha
    rw [w472461, ← Finset.add_sum_erase _ _ ht₀]
    exact le_add_of_le_of_nonneg ha
      (Finset.sum_nonneg fun t ht ↦ w813016 L (hoff t ht))
  have hoff : ∀ u, ∀ t₀ ∈ s', u + t₀ ∈ L.lattice → ∀ t ∈ s'.erase t₀, u + t ∉ L.lattice := by
    intro u t₀ ht₀ h t ht h'
    obtain ⟨w713276, ht⟩ := Finset.mem_erase.1 ht
    exact w713276 (w365315 t ht t₀ ht₀ (by simpa using sub_mem h' h))
  have w325487 : ∀ u ∉ L'.lattice, ∀ t ∈ s', u + t ∉ L.lattice := fun u hu t ht h ↦
    hu (by simpa using sub_mem (hle h) (w135881 t ht))
  have hgf : ∀ u, meromorphicOrderAt L'.derivWeierstrassP u ≤ meromorphicOrderAt f u := by
    intro u
    by_cases hu : u ∈ L'.lattice
    · obtain ⟨t₀, ht₀, h⟩ := w809895 (-u) (neg_mem hu)
      have h' : u + t₀ ∈ L.lattice := by simpa [add_comm] using neg_mem h
      rw [(w585495 L' u).1 hu]
      exact w220781 u t₀ ht₀ (hoff u t₀ ht₀ h') _ ((w585495 L (u + t₀)).1 h').ge
    by_cases h2 : 2 * u ∈ L'.lattice
    · obtain ⟨m, hm⟩ := hEven
      have hx : -(((m + 1 : ℕ) : ℂ) * (2 * u)) ∈ L'.lattice := by
        rw [← nsmul_eq_mul]
        exact neg_mem (nsmul_mem h2 _)
      obtain ⟨t₀, ht₀, h⟩ := w809895 _ hx
      have hmul := w582620 L L' s ⟨hle, hsL, w265636, w143152⟩ _ h2
      have h2t : 2 * (u + t₀) ∈ L.lattice := by
        have e : 2 * (u + t₀) = -(((s.card : ℂ) + 1) * (2 * u)) -
            ((-(((m + 1 : ℕ) : ℂ) * (2 * u)) - t₀) + (-(((m + 1 : ℕ) : ℂ) * (2 * u)) - t₀)) := by
          rw [hm]
          push_cast
          ring
        rw [e]
        exact sub_mem (neg_mem hmul) (add_mem h h)
      rw [(w585495 L' u).2.1 hu h2]
      exact w220781 u t₀ ht₀ (fun t ht ↦ w325487 u hu t (Finset.mem_of_mem_erase ht)) _
        ((w585495 L (u + t₀)).2.1 (w325487 u hu t₀ ht₀) h2t).ge
    · rw [(w585495 L' u).2.2 h2]
      exact w220781 u 0 (Finset.mem_insert_self _ _)
        (fun t ht ↦ w325487 u hu t (Finset.mem_of_mem_erase ht)) _
        (w813016 L (w325487 u hu 0 (Finset.mem_insert_self _ _)))
  have hgtop : ∀ u, meromorphicOrderAt L'.derivWeierstrassP u ≠ ⊤ := by
    intro u
    by_cases hu : u ∈ L'.lattice
    · simp [(w585495 L' u).1 hu]
    by_cases h2 : 2 * u ∈ L'.lattice
    · simp [(w585495 L' u).2.1 hu h2]
    · simp [(w585495 L' u).2.2 h2]
  have hfper : ∀ l ∈ L.lattice, ∀ u, f (u + l) = f u := by
    intro l hl u
    simp only [hf, Finset.prod_apply]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [add_right_comm]
    exact L.derivWeierstrassP_add_coe (u + t) ⟨l, hl⟩
  have w818328 : ∀ l ∈ L.lattice, ∀ u, L'.derivWeierstrassP (u + l) = L'.derivWeierstrassP u :=
    fun l hl u ↦ L'.derivWeierstrassP_add_coe u ⟨l, hle hl⟩
  have w161686 : Meromorphic f := Meromorphic.prod fun t _ ↦ w926604 t
  obtain ⟨c, hc⟩ := w010401 L f L'.derivWeierstrassP w161686 L'.meromorphic_derivWeierstrassP
    hfper w818328 hgtop hgf
  have hcont : ∀ u, (∀ t ∈ s, u + t ∉ L.lattice) →
      ContinuousAt (fun w ↦ ∏ t ∈ s, L.derivWeierstrassP (w + t)) u := fun u hu ↦
    tendsto_finsetProd _ fun t ht ↦ (w796383 L (hu t ht)).tendsto
  have hc0 : c = ∏ t ∈ s, L.derivWeierstrassP t := by
    have h₁ : Tendsto (fun u ↦ u ^ 3 * f u) (𝓝[≠] 0)
        (𝓝 (-2 * ∏ t ∈ s, L.derivWeierstrassP (0 + t))) := by
      simp_rw [hfu, ← mul_assoc]
      exact (w969528 L).2.mul ((hcont 0 fun t ht ↦ by simpa using (hsL t ht).2).tendsto.mono_left
        nhdsWithin_le_nhds)
    have h₂ : Tendsto (fun u ↦ u ^ 3 * f u) (𝓝[≠] 0) (𝓝 (c * -2)) := by
      refine ((w969528 L').2.const_mul c).congr' ?_
      filter_upwards [hc 0] with u hu
      rw [hu]
      ring
    have := tendsto_nhds_unique h₁ h₂
    simp only [zero_add] at this
    linear_combination this / 2
  have hfz : ContinuousAt f z := by
    have w811480 : z ∉ L.lattice := by simpa using w325487 z hz 0 (Finset.mem_insert_self _ _)
    rw [show f = _ from funext hfu]
    exact (L.analyticOnNhd_derivWeierstrassP z w811480).continuousAt.mul
      (hcont z fun t ht ↦ w325487 z hz t (Finset.mem_insert_of_mem ht))
  have w101753 : ContinuousAt (fun u ↦ c * L'.derivWeierstrassP u) z :=
    continuousAt_const.mul (L'.analyticOnNhd_derivWeierstrassP z hz).continuousAt
  have := tendsto_nhds_unique ((hfz.tendsto.mono_left nhdsWithin_le_nhds).congr' (hc z))
    (w101753.tendsto.mono_left nhdsWithin_le_nhds)
  rw [← hfu, this, hc0]

end w387988
