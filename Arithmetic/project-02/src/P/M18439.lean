import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry v861911 w919280

theorem w455830.pow {X : Scheme.{0}} [IsIntegral X] {z : X} {f : X.functionField} (h : w784698 z f) (n : ℕ) :
    w784698 z (f ^ n) := ⟨pow_ne_zero _ h.1, pow_mem h.2.1 _, by rw [← inv_pow]; exact pow_mem h.2.2 _⟩

open w455830 in
theorem w455830 : w090331 := by
  intro b v Φ c f O hc hf a hO
  have : ∀ y, ∃ m > 0, ∃ (W : Φ.X.Opens) (V : Φ.T.Opens), y ∈ W ∧ ∀ k > 0, ∃ η : Φ.K, W ≤ O y ∧ W ≤ Φ.π ⁻¹ᵁ V ∧
      IsAffineOpen V ∧ (∀ z ∈ W, w784698 z (η / c z ^ (m * k)) ∧ w784698 z (f y / f z)) ∧ ∀ z, Φ.π z ∈ V →
        η / c z ^ (m * k) ∈ w461946 z ∧ η / c z ^ (m * k) * (f y / f z) ∈ w461946 z := fun y => by
    obtain ⟨O', h1, h2, h3⟩ := eventually_nhds_iff.1 ((hf y).and ((O y).2.mem_nhds (hO y)))
    obtain ⟨m, hm, V', s, hV', u, r⟩ := a ⟨O', h2⟩ y h3
    obtain ⟨V, hV, w575652, le⟩ := exists_isAffineOpen_mem_and_subset hV'
    have hc' : w538774 fun z => c z ^ m := fun y => (hc y).mono fun z e => by rw [← div_pow]; exact pow e m
    obtain ⟨N, hN, k⟩ := v Φ.X (Φ.π ⁻¹ᵁ V) _ f s (f y) (QuasiCompact.isCompact_preimage _ V.2 hV.isCompact) hc' hf
      fun z hz => ⟨(r z (le hz)).1, fun e => (h1 z ((r z (le hz)).2 e)).1.2.1⟩
    have : ∀ᶠ z in nhds y, Φ.π z ∈ V ∧ w784698 z (s / c z ^ m) := by
      filter_upwards [(Φ.π ⁻¹ᵁ V).2.mem_nhds w575652, hc' y, ((b.w546907 Φ.X).1 _).2.1.mem_nhds u] with z p e e'
      rw [← div_mul_div_cancel₀ (a := s) (div_ne_zero_iff.1 e.1).1]
      exact ⟨p, mul_ne_zero e'.1 e.1, mul_mem e'.2.1 e.2.1, by rw [mul_inv]; exact mul_mem e'.2.2 e.2.2⟩
    obtain ⟨W, w456038, w475049, w303567⟩ := eventually_nhds_iff.1 this
    have o := fun z hz => h1 z ((r z (le (w456038 z hz).1)).2 (w456038 z hz).2)
    refine ⟨m * N, mul_pos hm hN, ⟨W, w475049⟩, V, w303567, fun j hj => ⟨s ^ (N * j), fun z hz => (o z hz).2,
      fun z hz => (w456038 z hz).1, hV, fun z hz => ?_, fun z hz => ?_⟩⟩ <;> rw [mul_assoc, pow_mul (c z), ← div_pow]
    · exact ⟨pow (w456038 z hz).2 _, (o z hz).1⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
      refine ⟨pow_mem (r z (le hz)).1 _, ?_⟩
      rw [mul_add_one, pow_add, mul_assoc]
      exact mul_mem (pow_mem (r z (le hz)).1 _) (k z hz)
  choose m hm W V hW h using this
  have := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => (W y : Set Φ.X)) fun y => (W y).2.mem_nhds (hW y)
  have pos : 0 < ∏ y ∈ t, m y := Finset.prod_pos fun y _ => hm y
  choose k hk using fun i => Finset.dvd_prod_of_mem m (t.equivFin.symm i).2
  choose η hη using fun i => h (t.equivFin.symm i) (k i) (Nat.pos_of_mul_pos_left (hk i ▸ pos))
  refine ⟨_, pos, t.card, fun i => t.equivFin.symm i, fun i => W _, fun i => V _, η, top_le_iff.1 fun z _ => ?_,
    fun i => hk i ▸ hη i⟩
  obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ z))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨t.equivFin ⟨x, hx⟩, by simpa using hz⟩

end w439130.w285463.v296206
