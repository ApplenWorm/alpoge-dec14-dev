import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w024086

open Polynomial in
theorem w104806 {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    {n : ℕ} (hn : Module.finrank F L ≤ n) (x : L) (m : ℕ) :
    ∃ c : ℕ → F, x ^ m = ∑ j ∈ Finset.range n, c j • x ^ j := by
  have hq : (minpoly F x).Monic := minpoly.monic (IsIntegral.of_finite F x)
  refine ⟨((Polynomial.X : F[X]) ^ m %ₘ minpoly F x).coeff, ?_⟩
  rw [← aeval_eq_sum_range' (((natDegree_modByMonic_lt _ hq (minpoly.ne_one F x)).trans_le
    (minpoly.natDegree_le x)).trans_le hn), aeval_modByMonic_eq_self_of_root (minpoly.aeval F x)]
  simp

def mono {L : Type} [CommRing L] {r n : ℕ} (b : Fin r → L) (α : Fin r → Fin n) : L :=
  ∏ i, b i ^ (α i : ℕ)

theorem w438820 {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    {n r : ℕ} (hn : Module.finrank F L ≤ n) (b : Fin r → L) (i : Fin r) (α : Fin r → Fin n) :
    b i * mono b α ∈ Submodule.span F (Set.range (mono (n := n) b)) := by
  classical
  obtain ⟨c, hc⟩ := w104806 hn (b i) ((α i : ℕ) + 1)
  set P := ∏ j ∈ Finset.univ.erase i, b j ^ (α j : ℕ) with hP
  have key : ∀ β : Fin r → Fin n, (∀ j, j ≠ i → β j = α j) →
      mono b β = b i ^ (β i : ℕ) * P := by
    intro β hβ
    rw [mono, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hβ j (Finset.ne_of_mem_erase hj)]
  rw [key α (fun _ _ => rfl), ← mul_assoc, ← pow_succ', hc, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj' : j < n := Finset.mem_range.mp hj
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Function.update α i ⟨j, hj'⟩, ?_⟩)
  rw [key _ (fun j' h => Function.update_of_ne h _ _), Function.update_self]

theorem w752993 {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    {n r : ℕ} (hn : Module.finrank F L ≤ n) (b : Fin r → L)
    (hb : IntermediateField.adjoin F (Set.range b) = ⊤) (y : L) :
    ∃ c : (Fin r → Fin n) → F, ∑ α, c α • mono b α = y := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  set S := Submodule.span F (Set.range (mono (n := n) b))
  have hpos : 0 < n := Module.finrank_pos.trans_le hn
  have h1 : (1 : L) ∈ S := Submodule.subset_span ⟨fun _ => ⟨0, hpos⟩, by simp [mono]⟩
  have hy : y ∈ Algebra.adjoin F (Set.range b) := by
    have := Algebra.IsAlgebraic.of_finite F L
    rw [← IntermediateField.adjoin_toSubalgebra, hb]
    trivial
  have hmul : ∀ s ∈ S, y * s ∈ S := by
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => ?_) (fun x z _ _ hx hz => ?_)
      (fun x z _ _ hx hz => ?_) hy
    · obtain ⟨i, rfl⟩ := hx
      intro s hs
      refine Submodule.span_induction (fun t ht => ?_) (by simp) (fun u v _ _ hu w573381 => ?_)
        (fun a u _ hu => ?_) hs
      · obtain ⟨α, rfl⟩ := ht
        exact w438820 hn b i α
      · rw [mul_add]
        exact S.add_mem hu w573381
      · rw [mul_smul_comm]
        exact S.smul_mem a hu
    · intro s hs
      rw [← Algebra.smul_def]
      exact S.smul_mem c hs
    · intro s hs
      rw [add_mul]
      exact S.add_mem (hx s hs) (hz s hs)
    · intro s hs
      rw [mul_assoc]
      exact hx _ (hz s hs)
  simpa using hmul 1 h1

theorem v924111 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω]
    {ℓ : (∀ k, L k) →+* Ω} (hℓ : v146281 𝒰 ℓ) (w : ∀ k, L k) : ℓ w⁻¹ = (ℓ w)⁻¹ := by
  by_cases h : ℓ w = 0
  · rw [h, inv_zero, hℓ.2]
    filter_upwards [(hℓ.2 w).1 h] with k hk
    simp [hk]
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← map_mul, ← sub_eq_zero, ← map_one ℓ, ← map_sub, hℓ.2]
    filter_upwards [Ultrafilter.eventually_not.2 (mt (hℓ.2 w).2 h)] with k hk
    simp [hk]

end w024086

theorem w224685 : w715528 := by
  intro _ 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hc M n r b hM
  let M' : IntermediateField K Ω :=
    { carrier := {f | ∃ w : ∀ k, L k, ℓ w = f ∧ ∀ k, w k ∈ M k}
      mul_mem' := by
        rintro _ _ ⟨w, rfl, hw⟩ ⟨v, rfl, w573381⟩
        exact ⟨w * v, map_mul ℓ w v, fun k => (M k).mul_mem (hw k) (w573381 k)⟩
      add_mem' := by
        rintro _ _ ⟨w, rfl, hw⟩ ⟨v, rfl, w573381⟩
        exact ⟨w + v, map_add ℓ w v, fun k => (M k).add_mem (hw k) (w573381 k)⟩
      algebraMap_mem' := fun c => by
        obtain ⟨w, rfl⟩ := he.1 c
        exact ⟨fun k => algebraMap (E k) (L k) (w k), (hc w).symm,
          fun k => (M k).algebraMap_mem _⟩
      inv_mem' := by
        rintro _ ⟨w, rfl, hw⟩
        exact ⟨w⁻¹, w024086.v924111 hℓ w, fun k => (M k).inv_mem (hw k)⟩ }
  have hM' : ∀ f, f ∈ M' ↔ ∃ w, ℓ w = f ∧ ∀ k, w k ∈ M k := fun f => Iff.rfl
  refine ⟨M', hM', ?_⟩
  rw [eq_top_iff]
  rintro f -
  obtain ⟨w, rfl⟩ := hℓ.1 f
  have hex : ∀ k, ∃ c : (Fin r → Fin n) → M k,
      ∑ α, c α • w024086.mono (fun i => b i k) α = w k := fun k => by
    have := (hM k).1
    exact w024086.w752993 (hM k).2.1 _ (hM k).2.2 _
  choose c hc' using hex
  have hw : w = ∑ α, (fun k => ((c k α : M k) : L k)) * w024086.mono b α := by
    funext k
    rw [← hc' k]
    simp [w024086.mono, Finset.sum_apply, Finset.prod_apply, Algebra.smul_def]
  rw [hw, map_sum]
  refine IntermediateField.sum_mem _ fun α _ => ?_
  rw [map_mul, w024086.mono, map_prod]
  refine IntermediateField.mul_mem _ ?_ (IntermediateField.prod_mem _ fun i _ => ?_)
  · have hm : ℓ (fun k => ((c k α : M k) : L k)) ∈ M' :=
      (hM' _).2 ⟨_, rfl, fun k => (c k α).2⟩
    exact (IntermediateField.adjoin M' _).algebraMap_mem ⟨_, hm⟩
  · rw [map_pow]
    exact pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) _

end w439130.w285463.v861911
