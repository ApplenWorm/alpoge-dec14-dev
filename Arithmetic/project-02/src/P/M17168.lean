import P.M46461

namespace w439130.w902588.w647378.w671421

open Polynomial IntermediateField

variable {Ω F K Ω' : Type} [Field Ω] [Field F] [Algebra Ω F] [Field K] [Field Ω'] [Algebra Ω' K]

theorem w256947 (T : Set F) (hT : adjoin Ω T = ⊤) (h : F →+* K)
    (M : IntermediateField Ω' K) (hc : ∀ c : Ω, h (algebraMap Ω F c) ∈ M)
    (hs : ∀ t ∈ T, h t ∈ M) (f : F) : h f ∈ M := by
  let N : IntermediateField Ω F := (M.toSubfield.comap h).toIntermediateField hc
  have hN : adjoin Ω T ≤ N := adjoin_le_iff.mpr hs
  rw [hT] at hN
  exact hN (mem_top (x := f))

omit [Algebra Ω' K] in
theorem w277727 {ι : Type} [Fintype ι] (a b : ι → ℕ → F) :
    ((fun n => ∑ k, a k n * b k n : ℕ → F) : w116702 F) = ∑ k, (a k : w116702 F) * (b k : w116702 F) := by
  have e : (fun n => ∑ k, a k n * b k n : ℕ → F) = ∑ k, a k * b k := by
    funext n
    simp [Finset.sum_apply]
  rw [e]
  exact (map_sum (Filter.Germ.coeRingHom ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ))
    (fun k => a k * b k) Finset.univ).trans (Finset.sum_congr rfl fun k _ => map_mul _ _ _)

theorem w761242 {ι : Type} [Fintype ι] (b : ι → F) (φ : ℕ → F →+* F) (ψ : ℕ → Ω →+* Ω)
    (hφ : ∀ n c, φ n (algebraMap Ω F c) = algebraMap Ω F (ψ n c)) (G : w116702 F →+* K)
    (κ : w116702 Ω →+* Ω') (hG : ∀ w, G (w369126 (fun _ => algebraMap Ω F) w) = algebraMap Ω' K (κ w))
    (M : IntermediateField Ω' K) (hb : ∀ k, G ((fun n => φ n (b k) : ℕ → F) : w116702 F) ∈ M)
    (v : ℕ → F) (w573381 : ∀ n, ∃ c : ι → Ω, v n = ∑ k, algebraMap Ω F (c k) * b k) :
    G ((fun n => φ n (v n) : ℕ → F) : w116702 F) ∈ M := by
  choose c hc using w573381
  have h1 : (fun n => φ n (v n) : ℕ → F) =
      fun n => ∑ k, algebraMap Ω F (ψ n (c n k)) * φ n (b k) := by
    funext n
    rw [hc n, map_sum]
    simp only [map_mul, hφ]
  rw [h1, w277727, map_sum]
  refine M.sum_mem fun k _ => ?_
  rw [map_mul]
  refine M.mul_mem ?_ (hb k)
  have h2 := hG ((fun n => ψ n (c n k) : ℕ → Ω) : w116702 Ω)
  rw [w344204] at h2
  rw [h2]
  exact M.algebraMap_mem _

theorem w067298 (S : IntermediateField Ω' K) (h : F →+* S)
    (hS : adjoin Ω' (Set.range fun f => (h f : K)) = S) : adjoin Ω' (Set.range h) = ⊤ := by
  apply map_injective S.val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← Set.range_comp]
  exact hS

theorem w653551 (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) {x : F} (hx : Transcendental Ω x) :
    Transcendental Ω (τ x) := by
  rw [transcendental_iff_injective, injective_iff_map_eq_zero] at hx ⊢
  intro p hp
  have hs : τ.symm.toRingHom.comp (algebraMap Ω F) = (algebraMap Ω F).comp σ.symm.toRingHom := by
    ext c
    apply τ.injective
    simp [hτ]
  have h1 : aeval x (p.map σ.symm.toRingHom) = τ.symm.toRingHom (aeval (τ x) p) := by
    rw [aeval_def, aeval_def, eval₂_map, ← hs, hom_eval₂]
    simp
  rw [hp, map_zero] at h1
  have h2 := hx _ h1
  exact (Polynomial.map_eq_zero_iff σ.symm.injective).mp h2

theorem w357541 [Algebra (w116702 Ω) K] (G : w116702 F →+* K)
    (hK : algebraMap (w116702 Ω) K = G.comp (w369126 fun _ => algebraMap Ω F)) (t : ℕ → F)
    (ht : ∀ n, Transcendental Ω (t n)) : Transcendental (w116702 Ω) (G (t : w116702 F)) := by
  rw [transcendental_iff_injective]
  intro p q hpq
  simp only [aeval_def, hK, ← hom_eval₂] at hpq
  exact w947862 t ht (G.injective hpq)

end w439130.w902588.w647378.w671421
