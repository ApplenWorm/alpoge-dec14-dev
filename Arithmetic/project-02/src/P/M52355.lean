import P.M74364
import P.M27511

noncomputable section

namespace w439130.w440473.w928540

open w439130.V.w052580 w439130.w691679

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w371487 (h : (⊤ : IntermediateField k K).FG) : Nonempty (v827334 k K) := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨⟨s.card, Fin.cons 1 fun i => if (s.equivFin.symm i : K) = 0 then 1 else s.equivFin.symm i, rfl, fun b => ?_,
    top_le_iff.mp (hs.ge.trans (IntermediateField.adjoin_le_iff.mpr fun a ha => ?_))⟩⟩
  · cases b using Fin.cases
    · exact one_ne_zero
    · simp only [Fin.cons_succ]
      split_ifs with e
      exacts [one_ne_zero, e]
  · by_cases a0 : a = 0
    · exact Set.mem_of_eq_of_mem a0 (zero_mem _)
    · exact IntermediateField.subset_adjoin _ _ ⟨(s.equivFin ⟨a, ha⟩).succ, by simp [a0]⟩

theorem w018845 {p : ℕ} (m : ℕ) {ω : ⋀[K]^p Ω[K⁄k]} (h : ω ≠ 0) {f : K} (hf : f ≠ 0) : v532100 m ω f ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K h
  intro e
  have := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap fun _ => φ)) e
  simp [v532100, hφ, hf] at this

theorem w136036 {p : ℕ} {v : Fin p → Ω[K⁄k]} (w573381 : LinearIndependent K v) :
    exteriorPower.ιMulti K p v ≠ 0 := by
  have := (exteriorPower.ιMulti_family_linearIndependent_field (n := p) w573381).ne_zero
    (Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin p)).toOrderEmbedding))
  simpa [exteriorPower.ιMulti_family] using this

theorem w990844 (O : ValuationSubring K) {p : ℕ} {v : Fin p → Ω[K⁄k]} (w573381 : ∀ i, v i ∈ w435135 k O) :
    ∃ (t : ℕ) (b : Fin t → K) (y : Fin t → Fin p → K), (∀ a, b a ∈ O) ∧
      exteriorPower.ιMulti K p v = ∑ a, (b a / ∏ i, y a i) • w172914 k p (y a) := by
  classical
  choose n f g hfg using fun i => Submodule.mem_span_set'.mp (w573381 i)
  choose a ha using fun i j => (g i j).2
  let r := (Fintype.equivFin (∀ i, Fin (n i))).symm
  refine ⟨_, fun q => ∏ i, (f i (r q i) : K), fun q i => a i (r q i), fun q => prod_mem fun i _ => (f i (r q i)).2, ?_⟩
  have hv' : v = fun i => ∑ j, ((f i j : K) * (a i j)⁻¹) • KaehlerDifferential.D k K (a i j) := by
    funext i
    rw [← hfg i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ha i j, mul_smul]
    rfl
  have hs := (exteriorPower.ιMulti K p).toMultilinearMap.map_sum
    (fun i j => ((f i j : K) * (a i j)⁻¹) • KaehlerDifferential.D k K (a i j))
  simp only [AlternatingMap.coe_multilinearMap] at hs
  rw [hv', hs, ← r.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [AlternatingMap.map_smul_univ, Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rfl

theorem w350952 {p m t : ℕ} {O : ValuationSubring K} {ω : ⋀[K]^p Ω[K⁄k]} {c f : K}
    (b : Fin t → K) (y : Fin t → Fin p → K) (hb : ∀ a, b a ∈ O) (hf : f * c ^ m ∈ O)
    (e' : ω = ∑ a, (c * (b a / ∏ i, y a i)) • w172914 k p (y a)) : w119994 O (v532100 m ω f) := by
  let r := (Fintype.equivFin (Fin m → Fin t)).symm
  refine ⟨_, fun a => f * c ^ m * ∏ j, b (r a j), fun a j => y (r a j),
    fun a => mul_mem hf (prod_mem fun _ _ => hb _), ?_⟩
  rw [v532100, e', MultilinearMap.map_sum, Finset.smul_sum, ← r.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_smul]
  simp [Finset.prod_mul_distrib, Finset.prod_div_distrib, mul_assoc, mul_div_assoc]

theorem w123317 (h : w265516) : w646520 := by
  intro k L Λ _ _ _ _ _ τ m s y hK hτ hm s0 H hy
  classical
  let e : Fin (Fintype.card Λ) ≃ Λ := (Fintype.equivFin Λ).symm
  let σ : Fin (Fintype.card Λ + 1) ≃ Option Λ := (finSuccEquiv _).trans (Equiv.optionCongr e)
  refine h k L (Fintype.card Λ) m (exteriorPower.ιMulti L _ (τ ∘ e)) (Fin.cons s fun i => s * y (σ i))
    (w371487 hK) (w018845 m (w136036 (hτ.comp e e.injective)) s0) (fun i O hO => ?_) ?_
  · obtain ⟨c, hc, h2, h3⟩ := H O hO
    obtain ⟨t, b, z, hb, hz⟩ := w990844 O (v := fun i => (c (e i))⁻¹ • τ (e i))
      fun i => (hc (e i)).2
    refine w350952 (c := ∏ i, c (e i)) b z hb ?_ ?_
    · have hC : (∏ i, c (e i)) ^ m = ∏ i, c i ^ m := by
        rw [← Finset.prod_pow]
        exact e.prod_comp fun i => c i ^ m
      rw [hC]
      cases i using Fin.cases
      · exact h2
      · simp only [Fin.cons_succ]
        exact mul_right_comm s _ _ ▸ h3 _
    · have : τ ∘ e = fun i => c (e i) • ((c (e i))⁻¹ • τ (e i)) := by
        funext i
        simp [smul_smul, (hc (e i)).1]
      rw [this, AlternatingMap.map_smul_univ, hz, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]
  · have : (fun i : Fin (Fintype.card Λ + 1) => (Fin.cons s fun i => s * y (σ i) : Fin (Fintype.card Λ + 2) → L) i.succ /
        (Fin.cons s fun i => s * y (σ i) : Fin (Fintype.card Λ + 2) → L) 0) = y ∘ σ := by
      funext i
      simp [s0]
    rw [this]
    exact hy.comp σ σ.injective

theorem w402300 (h : w265516) : w420940 := w974564 (w123317 h)

end w439130.w440473.w928540
