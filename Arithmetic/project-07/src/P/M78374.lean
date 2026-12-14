module
public import P.M16274

@[expose] public section

namespace w387988

private noncomputable def w293066 (L : PeriodPair) (n : ℕ) : Finset ℂ :=
  (Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n).image
    fun p => ((p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂) / n

private theorem w152478 {L : PeriodPair} {n : ℕ} (hn : 0 < n) {z : ℂ}
    (hz : (n : ℂ) * z ∈ L.lattice) : ∃ f ∈ w293066 L n, z - f ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hz
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨((a % n : ℤ) * L.ω₁ + (b % n : ℤ) * L.ω₂) / n, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨(a % n, b % n), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hnz.ne', Int.emod_lt_of_pos _ hnz⟩,
      ⟨Int.emod_nonneg _ hnz.ne', Int.emod_lt_of_pos _ hnz⟩⟩
  · refine PeriodPair.mem_lattice.mpr ⟨a / n, b / n, ?_⟩
    have ha : ((a % n : ℤ) : ℂ) = a - n * ((a / n : ℤ) : ℂ) := by
      rw [Int.emod_def]; push_cast; ring
    have hb : ((b % n : ℤ) : ℂ) = b - n * ((b / n : ℤ) : ℂ) := by
      rw [Int.emod_def]; push_cast; ring
    rw [ha, hb]
    field_simp
    linear_combination hab

theorem w444162 {L L' : PeriodPair} (h : L.lattice ≤ L'.lattice) :
    ∃ s : Finset ℂ, w464293 L L' s := by
  classical
  obtain ⟨n, hn, hmul⟩ := w633071 h
  let q : ℂ → ℂ ⧸ L.lattice.toAddSubgroup := QuotientAddGroup.mk
  have hout : ∀ t : ℂ, (q t).out - t ∈ L.lattice := fun t => by
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_out_eq_add (s := L.lattice.toAddSubgroup) t
    have hc' : (q t).out = t + c := hc
    rw [hc', add_sub_cancel_left]
    exact c.2
  have hq : ∀ t t' : ℂ, t - t' ∈ L.lattice → q t = q t' := fun t t' htt' => by
    refine QuotientAddGroup.eq.mpr ?_
    have : -t + t' = -(t - t') := by ring
    rw [this]
    exact neg_mem htt'
  let F := (w293066 L n).filter fun t => t ∈ L'.lattice ∧ t ∉ L.lattice
  refine ⟨(F.image q).image Quotient.out, h, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨-, w226572, w524057⟩ := Finset.mem_filter.mp hf
    have hd := hout f
    refine ⟨?_, fun hL => w524057 ?_⟩
    · have := add_mem w226572 (h hd)
      rwa [add_sub_cancel] at this
    · have := sub_mem hL hd
      rwa [sub_sub_cancel] at this
  · intro t ht t' ht' htt'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨f', -, rfl⟩ := Finset.mem_image.mp hc'
    have e := hq _ _ htt'
    have e1 : q (q f).out = q f := QuotientAddGroup.out_eq' (q f)
    have e2 : q (q f').out = q f' := QuotientAddGroup.out_eq' (q f')
    rw [e1, e2] at e
    rw [e]
  · intro z hz
    by_cases w811480 : z ∈ L.lattice
    · exact Or.inl w811480
    right
    obtain ⟨f, hf, hzf⟩ := w152478 hn (hmul z hz)
    have w226572 : f ∈ L'.lattice := by
      have := sub_mem hz (h hzf)
      rwa [sub_sub_cancel] at this
    have w524057 : f ∉ L.lattice := fun hL => w811480 (by
      have := add_mem hzf hL
      rwa [sub_add_cancel] at this)
    refine ⟨(q f).out, Finset.mem_image.mpr ⟨q f, Finset.mem_image.mpr ⟨f, ?_, rfl⟩, rfl⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hf, w226572, w524057⟩
    · have := sub_mem hzf (hout f)
      have e : z - f - ((q f).out - f) = z - (q f).out := by ring
      rwa [e] at this

end w387988
