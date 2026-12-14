import P.M85983
import P.M05427

set_option autoImplicit false
noncomputable section
namespace w803620.w326398
open Filter MvPolynomial Set IntermediateField w803620.w301416

section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]
theorem w083519 (h : (⊤ : IntermediateField k K).FG) {V : Submodule k K} (v : V.FG) :
    ∃ (σ : Type) (_ : Fintype σ) (ξ : σ → K), adjoin k (range ξ) = ⊤ ∧ V ≤ Submodule.span k (range ξ) := by
  classical
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, rfl⟩ := v
  refine ⟨(s ∪ t : Finset K), inferInstance, Subtype.val, top_unique (hs.ge.trans (adjoin.mono _ _ _ ?_)), Submodule.span_mono ?_⟩ <;> intro x m
  exacts [⟨⟨x, Finset.mem_union_left _ m⟩, rfl⟩, ⟨⟨x, Finset.mem_union_right _ m⟩, rfl⟩]
variable [Fintype σ] {ξ : σ → K}
theorem w384715 {x : K} (m : x ∈ Submodule.span k (range ξ)) : ∃ a : MvPolynomial σ k, a.totalDegree ≤ 1 ∧ aeval ξ a = x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 m
  exact ⟨∑ i, c i • X i, totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (totalDegree_X i).le, by simp⟩
theorem v957874 {E : Submodule k K} (le : E ≤ Submodule.span k (range ξ)) {W : IntermediateField k K} (e : W = adjoin k {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'}) (n : W ≠ ⊥) :
    ∃ (a : σ → MvPolynomial σ k) (b : MvPolynomial σ k), (∀ i, (a i).totalDegree ≤ 1) ∧ b.totalDegree ≤ 1 ∧ aeval ξ b ≠ 0 ∧ W = adjoin k (range fun i => aeval ξ (a i) / aeval ξ b) := by
  obtain ⟨u, m, u0⟩ : ∃ u ∈ E, u ≠ 0 := by
    by_contra! z
    refine n (e.trans (adjoin_eq_bot_iff.2 ?_))
    rintro _ ⟨g, p, g', -, rfl⟩
    rw [z g p, zero_div]
    exact zero_mem _
  obtain ⟨p, hp⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
  choose a a1 a2 using fun i => w384715 (le (p (ξ i)).2)
  obtain ⟨b, w747348, rfl⟩ := w384715 (le m)
  refine ⟨a, b, a1, w747348, u0, e.trans (le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, a2 i ▸ (p (ξ i)).2, _, m, rfl⟩)))⟩
  have k' : ∀ g ∈ E, g / aeval ξ b ∈ adjoin k (range fun i => aeval ξ (a i) / aeval ξ b) := fun g q => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (le q)
    have : g = ∑ i, c i • aeval ξ (a i) := by
      have := congrArg Subtype.val (DFunLike.congr_fun hp ⟨g, q⟩)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
      rw [← this, ← hc]
      simp [a2]
    rw [this, Finset.sum_div]
    refine sum_mem fun i _ => ?_
    rw [smul_div_assoc]
    exact IntermediateField.smul_mem _ (subset_adjoin k _ (mem_range_self i))
  rintro _ ⟨g, q, g', q', rfl⟩
  rw [← div_div_div_cancel_right₀ u0]
  exact div_mem (k' g q) (k' g' q')
theorem w091818 [IsAlgClosed k] (ξ : σ → K) : ∃ δ ≥ 1, ∃ T : Set (MvPolynomial σ k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧
    ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ {x | ∀ A ∈ T, eval x A = 0}, eval x P = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval ξ : MvPolynomial σ k →ₐ[k] K))
  refine ⟨s.sup totalDegree + 1, le_add_self, s, fun A m => (Finset.le_sup (f := totalDegree) m).trans le_self_add, fun P => ⟨fun p x m => ?_, fun p => w814753 (S := s) p fun A m => ?_⟩⟩
  · exact (Submodule.span_le (p := RingHom.ker (eval x))).2 m (hs.ge p)
  · exact (show A ∈ RingHom.ker (aeval ξ : MvPolynomial σ k →ₐ[k] K) from hs ▸ Submodule.subset_span m)
end

variable {k K F G E σ : Type} [Field k] [Field K] [Field F] [Field G] [Field E] [Algebra k K] [Algebra F E] {π : (ℕ → k) →+* F} {ϖ : (ℕ → K) →+* G}
theorem w967464 (ϖ : (ℕ → K) →+* G) (f : ℕ → K) : ϖ f⁻¹ = (ϖ f)⁻¹ := by
  by_cases z : ϖ f = 0
  · have : f⁻¹ = f⁻¹ * f⁻¹ * f := funext fun n => by
      by_cases u : f n = 0 <;> simp [u]
    rw [this, map_mul, z, mul_zero, inv_zero]
  · have : f⁻¹ * f * f = f := funext fun n => inv_mul_mul_self (f n)
    refine eq_inv_of_mul_eq_one_left (mul_right_cancel₀ z ?_)
    rw [← map_mul, ← map_mul, this, one_mul]
variable (l : w977758 π) (w570789 : w977758 ϖ) (ρ : E →+* G) (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k K (f n))
include l w570789 h
theorem v509008 (U : ℕ → IntermediateField k K) {S : Set E} (hS : ∀ z ∈ S, ∃ f, ρ z = ϖ f ∧ ∀ n, f n ∈ U n) {z : E} (m : z ∈ adjoin F S) {g : ℕ → K} (e : ρ z = ϖ g) :
    ∀ᶠ n in hyperfilter ℕ, g n ∈ U n := by
  obtain ⟨f, p, q⟩ : ∃ f, ρ z = ϖ f ∧ ∀ n, f n ∈ U n := by
    clear e
    induction m using adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap c =>
      obtain ⟨f, rfl⟩ := l.w069986 c
      exact ⟨_, h f, fun n => (U n).algebraMap_mem _⟩
    | add x y _ _ a b => exact a.elim fun f p => b.elim fun g q => ⟨f + g, by rw [map_add, map_add, p.1, q.1], fun n => add_mem (p.2 n) (q.2 n)⟩
    | inv x _ a => exact a.elim fun f p => ⟨f⁻¹, by rw [map_inv₀, w967464, p.1], fun n => inv_mem (p.2 n)⟩
    | mul x y _ _ a b => exact a.elim fun f p => b.elim fun g q => ⟨f * g, by rw [map_mul, map_mul, p.1, q.1], fun n => mul_mem (p.2 n) (q.2 n)⟩
  exact ((w570789.eq f g).1 (p.symm.trans e)).mono fun n r => r ▸ q n
variable [Algebra k E]
theorem w118672 (j : K →ₐ[k] E) (hj : ∀ a, ρ (j a) = ϖ fun _ => a) [Finite σ] {w : ℕ → σ → K} {η : σ → E} (hη : ∀ i, ρ (η i) = ϖ fun n => w n i) {C : Set K}
    (e : adjoin F (range η) = adjoin F (j '' C)) : ∃ C' : IntermediateField k K, ∀ᶠ n in hyperfilter ℕ, adjoin k (range (w n)) = C' := by
  choose T T1 w074002 using fun i => exists_finset_of_mem_adjoin (e.le (subset_adjoin F _ ⟨i, rfl⟩))
  have f : (⋃ i, j ⁻¹' T i).Finite := finite_iUnion fun i => (T i).finite_toSet.preimage j.toRingHom.injective.injOn
  have a : ∀ᶠ n in hyperfilter ℕ, ∀ i, w n i ∈ adjoin k (⋃ i, j ⁻¹' T i) := eventually_all.2 fun i => v509008 l w570789 ρ h (fun _ => adjoin k (⋃ i, j ⁻¹' T i)) (fun z m => by
    obtain ⟨c, -, rfl⟩ := T1 i m
    exact ⟨_, hj c, fun _ => subset_adjoin k _ (mem_iUnion.2 ⟨i, m⟩)⟩) (w074002 i) (hη i)
  have b : ∀ᶠ n in hyperfilter ℕ, ∀ c ∈ ⋃ i, j ⁻¹' T i, c ∈ adjoin k (range (w n)) := (eventually_all_finite f).2 fun c m => by
    obtain ⟨i, m⟩ := mem_iUnion.1 m
    exact v509008 l w570789 ρ h (fun n => adjoin k (range (w n))) (forall_mem_range.2 fun i => ⟨_, hη i, fun n => subset_adjoin k _ ⟨i, rfl⟩⟩) (e.ge (subset_adjoin F _ (T1 i m))) (hj c)
  exact ⟨_, (a.and b).mono fun n p => le_antisymm (adjoin_le_iff.2 (range_subset_iff.2 p.1)) (adjoin_le_iff.2 p.2)⟩
theorem v777704 (j : K →ₐ[k] E) (hj : ∀ a, ρ (j a) = ϖ fun _ => a) {w : σ → K} (i : AlgebraicIndependent k w) : AlgebraicIndependent F (j ∘ w) := algebraicIndependent_iff.2 fun P p => by
  obtain ⟨Q, rfl⟩ := map_surjective π l.w069986 P
  have := (w570789.ker _).1 ((w487973 (B := fun _ => K) ρ h (z := fun _ => w) (y := j ∘ w) (fun i => hj _) Q).symm.trans (by rw [p, map_zero]))
  ext α
  rw [coeff_map]
  exact (l.ker _).2 (this.mono fun n e => (coeff_map (Pi.evalRingHom (fun _ => k) n) Q α).symm.trans (congrArg (·.coeff α) (algebraicIndependent_iff.1 i _ e)))
theorem w590595 [Algebra k F] [IsScalarTower k F E] (hk : ∀ r, algebraMap k F r = π fun _ => r) [Finite σ] {ξ : σ → K} (top : adjoin k (range ξ) = ⊤) {y : σ → E}
    (hy : ∀ i, ρ (y i) = ϖ fun _ => ξ i) (top' : adjoin F (range y) = ⊤) :
    ∃ j : K →ₐ[k] E, (∀ a, ρ (j a) = ϖ fun _ => a) ∧ adjoin F (range j) = ⊤ ∧ Algebra.trdeg F E = Algebra.trdeg k K := by
  obtain ⟨c, hc⟩ : ∃ c : K →+* G, ∀ a, c a = ϖ fun _ => a := ⟨ϖ.comp (Pi.constRingHom ℕ K), fun _ => rfl⟩
  have hr : ∀ r, ρ (algebraMap k E r) = c (algebraMap k K r) := fun r => by rw [IsScalarTower.algebraMap_apply k F E, hk, h, hc]
  have : ∀ a, ∃ z, ρ z = c a := fun a => by
    have m : a ∈ adjoin k (range ξ) := top.ge mem_top
    induction m using adjoin_induction with
    | mem x hx => exact hx.elim fun i e => ⟨y i, by rw [hy, hc, e]⟩
    | algebraMap r => exact ⟨_, hr r⟩
    | add x y _ _ a b => exact a.elim fun f p => b.elim fun g q => ⟨f + g, by rw [map_add, map_add, p, q]⟩
    | inv x _ a => exact a.elim fun f p => ⟨f⁻¹, by rw [map_inv₀, map_inv₀, p]⟩
    | mul x y _ _ a b => exact a.elim fun f p => b.elim fun g q => ⟨f * g, by rw [map_mul, map_mul, p, q]⟩
  choose j₀ hj using this
  obtain ⟨j, hj⟩ : ∃ j : K →ₐ[k] E, ∀ a, ρ (j a) = ϖ fun _ => a :=
    ⟨{ toFun := j₀
       map_one' := ρ.injective (by simp only [hj, map_one])
       map_mul' := fun _ _ => ρ.injective (by simp only [hj, map_mul])
       map_zero' := ρ.injective (by simp only [hj, map_zero])
       map_add' := fun _ _ => ρ.injective (by simp only [hj, map_add])
       commutes' := fun r => ρ.injective ((hj _).trans (hr r).symm) }, fun a => (hj a).trans (hc a)⟩
  obtain rfl : y = j ∘ ξ := funext fun i => ρ.injective ((hy i).trans (hj _).symm)
  refine ⟨j, hj, top_unique (top'.ge.trans (adjoin.mono _ _ _ (range_comp_subset_range ξ j))), ?_⟩
  obtain ⟨κ, _, e, -, b⟩ := w909611 top
  refine (w533037 top' (v777704 l w570789 ρ h j hj b.1) fun i p => ?_).cardinalMk_eq_trdeg.symm.trans b.cardinalMk_eq_trdeg
  refine (b.1.option_iff_transcendental (ξ i)).1 (.of_comp j ?_) (b.isAlgebraic.1 _)
  convert p.restrictScalars (algebraMap k F).injective using 1
  funext o
  cases o <;> rfl
end w803620.w326398
