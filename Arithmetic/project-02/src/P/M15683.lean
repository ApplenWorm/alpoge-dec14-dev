import P.M96177

noncomputable section

namespace w439130.w902588.v819083.w579306

open w439130.w902588

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def v240138 (V : Submodule Ω F) : Prop :=
  ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) →
    ∀ v ∈ V, j v ∈ V

theorem w879179 (w477261 : Submodule.span Ω (w960936 Ω F : Set F) = ⊤)
    {V W : Submodule Ω F} (hV : v240138 V) {v : F} (w573381 : v ∈ V) (w002246 : v ∉ W) :
    ∃ w ∈ w960936 Ω F, w ∈ V ∧ w ∉ W := by
  classical
  let comb : (w960936 Ω F →₀ Ω) →ₗ[Ω] F :=
    Finsupp.linearCombination Ω (fun u : w960936 Ω F => (u : F))
  have hex : ∃ n, ∃ c : w960936 Ω F →₀ Ω, c.support.card = n ∧ comb c ∈ V ∧ comb c ∉ W := by
    have hv' : v ∈ Submodule.span Ω (Set.range fun u : w960936 Ω F => (u : F)) := by
      rw [Subtype.range_coe_subtype]
      exact w477261 ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv'
    have w144612 : comb c = v := by rw [← hc, Finsupp.linearCombination_apply]
    exact ⟨_, c, rfl, w144612 ▸ w573381, w144612 ▸ w002246⟩
  obtain ⟨c, w621878, w093242, w673740⟩ := Nat.find_spec hex
  have w159613 : ∀ e : w960936 Ω F →₀ Ω, e.support.card < Nat.find hex → comb e ∈ V →
      comb e ∈ W := fun e he w654133 => by
    by_contra w706962
    exact Nat.find_min hex he ⟨e, rfl, w654133, w706962⟩
  obtain ⟨u₀, w407711⟩ : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    exact w673740 (by rw [map_zero]; exact W.zero_mem)
  have hc₀ : c u₀ ≠ 0 := Finsupp.mem_support_iff.1 w407711
  set b := (c u₀)⁻¹ • c with hb
  have hbs : b.support = c.support := Finsupp.support_smul_eq (inv_ne_zero hc₀)
  have w632953 : comb b ∈ V := by rw [hb, map_smul]; exact V.smul_mem _ w093242
  have w994756 : comb b ∉ W := by
    rw [hb, map_smul]
    intro h
    apply w673740
    have := W.smul_mem (c u₀) h
    rwa [smul_smul, mul_inv_cancel₀ hc₀, one_smul] at this
  have hb₁ : b u₀ = 1 := by simp [hb, hc₀]
  clear_value b
  refine ⟨comb b, ?_, w632953, w994756⟩
  intro j σ hj
  have hact : ∀ e : w960936 Ω F →₀ Ω,
      j (comb e) = comb (e.mapRange σ (map_zero σ)) := fun e => by
    simp only [comb, Finsupp.linearCombination_apply]
    rw [map_finsuppSum, Finsupp.sum_mapRange_index
      (h := fun (i : w960936 Ω F) (a : Ω) => a • (i : F)) fun _ => zero_smul Ω _]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj, u.2 j σ hj]
  set d := b.mapRange σ (map_zero σ) - b with hd
  have w143556 : ∀ u, d u = σ (b u) - b u := fun u => by simp [hd]
  have hdb : ∀ u, b u = 0 → d u = 0 := fun u h => by rw [w143556, h, map_zero, sub_zero]
  have w895817 : comb d = j (comb b) - comb b := by rw [hd, map_sub, hact]
  clear_value d
  have w553822 : comb d ∈ V := w895817 ▸ V.sub_mem (hV j σ hj _ w632953) w632953
  have hlt : ∀ e : w960936 Ω F →₀ Ω, ∀ u ∈ b.support, e.support ⊆ b.support.erase u →
      e.support.card < Nat.find hex := fun e u hu he => by
    rw [← w621878, ← hbs]
    exact (Finset.card_le_card he).trans_lt (Finset.card_erase_lt_of_mem hu)
  have w163277 : comb d ∈ W := by
    refine w159613 d (hlt d u₀ (hbs ▸ w407711) fun u hu => ?_) w553822
    rw [Finsupp.mem_support_iff] at hu
    refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (hdb u h)⟩
    rintro rfl
    exact hu (by rw [w143556, hb₁, map_one, sub_self])
  have w579870 : d = 0 := by
    by_contra w713276
    obtain ⟨u₁, hu₁⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.2 w713276
    have hd₁ : d u₁ ≠ 0 := Finsupp.mem_support_iff.1 hu₁
    set e := b - (b u₁ / d u₁) • d with he
    have hce : comb e = comb b - (b u₁ / d u₁) • comb d := by rw [he, map_sub, map_smul]
    have w551300 : ∀ u, e u = b u - b u₁ / d u₁ * d u := fun u => by simp [he]
    clear_value e
    have w654133 : comb e ∈ V := by
      rw [hce]
      exact V.sub_mem w632953 (V.smul_mem _ w553822)
    have w706962 : comb e ∈ W := by
      have w447063 : u₁ ∈ b.support := Finsupp.mem_support_iff.2 fun h => hd₁ (hdb u₁ h)
      refine w159613 e (hlt e u₁ w447063 fun u hu => ?_) w654133
      rw [Finsupp.mem_support_iff] at hu
      have hu' := w551300 u
      refine Finset.mem_erase.2
        ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (by rw [hu', h, hdb u h]; ring)⟩
      rintro rfl
      exact hu (by rw [hu', div_mul_cancel₀ _ hd₁, sub_self])
    apply w994756
    have : comb b = comb e + (b u₁ / d u₁) • comb d := by
      rw [hce, sub_add_cancel]
    rw [this]
    exact W.add_mem w706962 (W.smul_mem _ w163277)
  have : j (comb b) - comb b = 0 := by rw [← w895817, w579870, map_zero]
  exact sub_eq_zero.1 this

end w439130.w902588.v819083.w579306
