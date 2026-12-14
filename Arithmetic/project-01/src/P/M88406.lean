import P.M45419

open w439130.V.w052580

namespace w439130.w772194

namespace w486443

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w955976 (Y : v827334 k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.w667821 b) := by
  classical
  refine isNoetherianRing_of_fg ⟨(Set.finite_range fun i => Y.x i / Y.x b).toFinset, ?_⟩
  simp [v827334.w667821]

theorem w077676 (Y : v827334 k K) (J : ∀ b, Ideal (Y.w667821 b)) {b c : Fin (Y.M + 1)}
    {s : Y.w667821 b} {e E : ℕ} (he : e ≤ E) {s' : Y.w667821 c} (hs' : s' ∈ J c)
    (w107972 : (s' : K) = s * (Y.x b / Y.x c) ^ e) :
    ∃ y : Y.w667821 c, y ∈ J c ∧ (y : K) = s * Y.x b ^ E / Y.x c ^ E := by
  let u : Y.w667821 c := ⟨Y.x b / Y.x c, Algebra.subset_adjoin ⟨b, rfl⟩⟩
  refine ⟨s' * u ^ (E - e), Ideal.mul_mem_right _ _ hs', ?_⟩
  have hu : (u : K) = Y.x b / Y.x c := rfl
  rw [mul_div_assoc, ← div_pow]
  push_cast
  rw [w107972, hu, mul_assoc, ← pow_add, Nat.add_sub_cancel' he]

end w486443

open w486443 in
theorem w237359 : w372573 := by
  intro k K _ _ _ Y J w513829
  classical
  have hfg : ∀ b, (J b).FG := fun b =>
    haveI := w955976 Y b
    IsNoetherian.noetherian (J b)
  choose S hS using hfg
  let ι := Σ b : Fin (Y.M + 1), (S b : Set (Y.w667821 b))
  have hmem : ∀ i : ι, (i.2 : Y.w667821 i.1) ∈ J i.1 := fun i => hS i.1 ▸ Ideal.subset_span i.2.2
  choose e a' ha' w107972 using fun (i : ι) c => w513829 i.1 c i.2 (hmem i)
  let E := Finset.univ.sup fun p : ι × Fin (Y.M + 1) => e p.1 p.2
  have he : ∀ i c, e i c ≤ E := fun i c =>
    Finset.le_sup (f := fun p : ι × Fin (Y.M + 1) => e p.1 p.2) (Finset.mem_univ (i, c))
  let G : ι → K := fun i => ((i.2 : Y.w667821 i.1) : K) * Y.x i.1 ^ E
  choose y hy hyv using fun (i : ι) c => w077676 Y J (he i c) (ha' i c) (w107972 i c)
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, E, fun l => G (eqv.symm l), fun c l => y (eqv.symm l) c,
    fun c => ⟨fun l => hyv _ _, le_antisymm ?_ ?_⟩⟩
  · rw [← hS c, Ideal.span_le]
    intro s hs
    have w547274 : y ⟨c, ⟨s, hs⟩⟩ c = s := Subtype.ext <| by
      rw [hyv]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Y.x_ne c))
    refine Ideal.subset_span ⟨eqv ⟨c, ⟨s, hs⟩⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact w547274
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hy _ _

end w439130.w772194
