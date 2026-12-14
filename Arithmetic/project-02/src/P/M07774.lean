import P.M53953

noncomputable section

namespace w439130.v917244.v490110

open MvPolynomial Matrix w439130.V.w618655

section Tangent

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

theorem w994002 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (h : v732650 ρ x v) {u : σ ⊕ ν → F} (hu : ∀ i, ∑ l, u l * aeval x (pderiv l (ρ i)) = 0) :
    (u ∘ Sum.inl) ᵥ* Matrix.of v = u := by
  obtain ⟨-, w557112, w559697, w573381⟩ := h
  have hvm : ∀ l, ((u ∘ Sum.inl) ᵥ* Matrix.of v) l = ∑ s, u (.inl s) * v s l := fun l => by
    simp [vecMul, dotProduct]
  have hl : ∀ t, (u - (u ∘ Sum.inl) ᵥ* Matrix.of v) (.inl t) = 0 := fun t => by
    simp [hvm, w559697]
  have hw : ∀ i, ∑ l, ((u ∘ Sum.inl) ᵥ* Matrix.of v) l * aeval x (pderiv l (ρ i)) = 0 := fun i => by
    simp_rw [hvm, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, w573381, mul_zero, Finset.sum_const_zero]
  have hi : ∀ i, ∑ l, (u - (u ∘ Sum.inl) ᵥ* Matrix.of v) l * aeval x (pderiv l (ρ i)) = 0 := fun i => by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hu, hw, sub_zero]
  have hr : (fun j => (u - (u ∘ Sum.inl) ᵥ* Matrix.of v) (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero w557112
    funext i
    have h := hi i
    rw [Fintype.sum_sum_type] at h
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
    simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
  have hz : u - (u ∘ Sum.inl) ᵥ* Matrix.of v = 0 := by
    funext l
    rcases l with t | j
    · exact hl t
    · exact congrFun hr j
  exact (sub_eq_zero.1 hz).symm

end Tangent

section Span

variable {σ F : Type} [Fintype σ] [DecidableEq σ] [Field F]

theorem v317138 {s : ℕ} {e : Fin s → σ → F} (h : LinearIndependent F fun t : σ => fun a => e a t) :
    Submodule.span F (Set.range e) = ⊤ := by
  by_contra w713276
  obtain ⟨f, hf, w428092⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 w713276) inferInstance
  have hfe : ∀ a, f (e a) = 0 := fun a => by
    have hm : f (e a) ∈ (Submodule.span F (Set.range e)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨a, rfl⟩)
    rw [w428092] at hm
    exact (Submodule.mem_bot F).1 hm
  set c : σ → F := fun t => f fun j => if t = j then 1 else 0
  have hc : ∀ y : σ → F, f y = ∑ t, y t * c t := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    rfl
  have hz := Fintype.linearIndependent_iff.1 h c (by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hfe a, hc (e a)]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _)
  apply hf
  refine LinearMap.ext fun y => ?_
  rw [hc y]
  simp [hz]

theorem w679372 {N s : ℕ} (Ψ : MultilinearMap F (fun _ : Fin N => σ → F) F) (hΨ : Ψ ≠ 0)
    {e : Fin s → σ → F} (he : Submodule.span F (Set.range e) = ⊤) :
    ∃ a : Fin N → Fin s, Ψ (fun i => e (a i)) ≠ 0 := by
  by_contra! h0
  apply hΨ
  refine MultilinearMap.ext fun y => ?_
  have hy : ∀ i, ∃ c : Fin s → F, ∑ a, c a • e a = y i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun F).1 (he ▸ Submodule.mem_top)
  choose c hc using hy
  have hyc : y = fun i => ∑ a, c i a • e a := funext fun i => (hc i).symm
  rw [hyc, MultilinearMap.map_sum]
  simp [MultilinearMap.map_smul_univ, h0]

end Span

theorem w964324 {α β R : Type} [CommRing R] (q : α ≃ β) {e : ℕ} {t : β → R}
    (h : w536890 e (t ∘ q)) : w536890 e t := by
  classical
  obtain ⟨H, hH, ⟨w795580, hsum⟩, hz⟩ := h
  refine ⟨rename q H, fun h0 => hH (rename_injective _ q.injective (by rw [h0, map_zero])), ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_rename_le _ _).trans w795580
  · rw [support_rename_of_injective q.injective,
      Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective q.injective hab]
    simpa [coeff_rename_mapDomain _ q.injective] using hsum
  · rw [aeval_rename]
    exact hz

end w439130.v917244.v490110
