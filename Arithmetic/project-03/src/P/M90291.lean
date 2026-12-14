module
public import P.M67838

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w272880
open w439130.V.w564828 Submodule

section w738162
variable {K κ : Type} [Field K] [CharZero K] [Fintype κ] (f g : κ → K)

def w037375 : Derivation ℚ K K →ₗ[K] K where
  toFun := w563317 f g
  map_add' v w := by
    simp only [w563317, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [w563317, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

@[simp] theorem w468828 (v : Derivation ℚ K K) : w037375 f g v = w563317 f g v := rfl

def w170090 : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (w893584 f g)
    (fun v v' h => by
      simp only [w893584, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [w893584, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h h' => by
      simp only [w893584, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [w893584, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

@[simp] theorem w228931 (v h : Derivation ℚ K K) : w170090 f g v h = w893584 f g v h := rfl

theorem w692015 (v h : Derivation ℚ K K) : w170090 f g h v = -w170090 f g v h := by
  simp only [w228931, w893584, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
end w738162

section Abstract
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

theorem w225667 {ι : Type} [Fintype ι] (φ : M →ₗ[K] K) (b : ι ⊕ Unit → M)
    (h0 : ∀ x, φ (b (.inl x)) = 0) (h1 : φ (b (.inr ())) ≠ 0) :
    span K (Set.range (b ∘ Sum.inl)) = span K (Set.range b) ⊓ LinearMap.ker φ := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨subset_span ⟨_, rfl⟩, h0 x⟩
  · rintro d ⟨hd, hk⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hd
    replace hk : φ (∑ i, c i • b i) = 0 := hk
    rw [map_sum, Fintype.sum_sum_type] at hk
    simp only [Finset.univ_unique, Finset.sum_singleton, map_smul, h0, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, zero_add] at hk
    have hc : c (.inr ()) = 0 := (mul_eq_zero.1 hk).resolve_right h1
    rw [Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    change _ + c (.inr ()) • _ ∈ _
    rw [hc, zero_smul, add_zero]
    exact sum_mem fun x _ => smul_mem _ _ (subset_span ⟨x, rfl⟩)

theorem w545808 {ι : Type} (φ : M →ₗ[K] K) (W : Submodule K M) (b : ι ⊕ Unit → M)
    (hH : span K (Set.range (b ∘ Sum.inl)) = W ⊓ LinearMap.ker φ) (hW : b (.inr ()) ∈ W)
    (h1 : φ (b (.inr ())) ≠ 0) : span K (Set.range b) = W := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨x | u, rfl⟩
    · exact (hH ▸ subset_span ⟨x, rfl⟩ : b (.inl x) ∈ W ⊓ LinearMap.ker φ).1
    · exact hW
  · intro d hd
    have hk : d - (φ d / φ (b (.inr ()))) • b (.inr ()) ∈ W ⊓ LinearMap.ker φ :=
      ⟨W.sub_mem hd (W.smul_mem _ hW), by
        show φ _ = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h1, sub_self]⟩
    rw [← hH] at hk
    have := add_mem (span_mono (Set.range_comp_subset_range Sum.inl b) hk)
      (smul_mem _ (φ d / φ (b (.inr ()))) (subset_span ⟨.inr (), rfl⟩ : b (.inr ()) ∈ span K (Set.range b)))
    simpa using this

theorem w952360 {ι : Type} [Fintype ι] (φ : M →ₗ[K] K) (b : ι ⊕ Unit → M)
    (hl : LinearIndependent K (b ∘ Sum.inl)) (h0 : ∀ x, φ (b (.inl x)) = 0) (h1 : φ (b (.inr ())) ≠ 0) :
    LinearIndependent K b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hk := congrArg φ hc
  rw [map_sum, Fintype.sum_sum_type, map_zero] at hk
  simp only [Finset.univ_unique, Finset.sum_singleton, map_smul, h0, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, zero_add] at hk
  have hu : c (.inr ()) = 0 := (mul_eq_zero.1 hk).resolve_right h1
  rw [Fintype.sum_sum_type] at hc
  simp only [Finset.univ_unique, Finset.sum_singleton] at hc
  change _ + c (.inr ()) • _ = _ at hc
  rw [hu, zero_smul, add_zero] at hc
  have hx := Fintype.linearIndependent_iff.1 hl (fun x => c (.inl x)) hc
  rintro (x | u)
  · exact hx x
  · exact hu

variable (B : M →ₗ[K] M →ₗ[K] K)

theorem w300008 {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : ι₁ ⊕ ι₂ → M)
    (w062432 : ∀ a y, B (b (.inl a)) (b y) = 0) (w557112 : (Matrix.of fun c c' => B (b (.inr c)) (b (.inr c'))).det ≠ 0)
    (d : M) : d ∈ span K (Set.range (b ∘ Sum.inl)) ↔
      d ∈ span K (Set.range b) ∧ ∀ x ∈ span K (Set.range b), B d x = 0 := by
  constructor
  · intro hd
    refine ⟨span_mono (Set.range_comp_subset_range _ _) hd, fun x hx => ?_⟩
    obtain ⟨α, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hd
    obtain ⟨γ, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hx
    simp [map_sum, map_smul, w062432]
  · rintro ⟨hd, h⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hd
    have hβ : Matrix.vecMul (fun k => c (.inr k)) (Matrix.of fun c c' => B (b (.inr c)) (b (.inr c'))) = 0 := by
      funext c'
      have := h (b (.inr c')) (subset_span ⟨_, rfl⟩)
      rw [map_sum, LinearMap.sum_apply, Fintype.sum_sum_type] at this
      simpa [Matrix.vecMul, dotProduct, w062432] using this
    have h0 := Matrix.eq_zero_of_vecMul_eq_zero w557112 hβ
    rw [Fintype.sum_sum_type]
    have : ∑ k, c (.inr k) • b (.inr k) = 0 := by
      simp [show ∀ k, c (.inr k) = 0 from fun k => congrFun h0 k]
    rw [this, add_zero]
    exact sum_mem fun a _ => smul_mem _ _ (subset_span ⟨a, rfl⟩)

theorem v121621 {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂] (b : ι₁ ⊕ ι₂ → M)
    (hb : LinearIndependent K b)
    (hR : ∀ d, d ∈ span K (Set.range (b ∘ Sum.inl)) ↔
      d ∈ span K (Set.range b) ∧ ∀ x ∈ span K (Set.range b), B d x = 0)
    (hanti : ∀ x ∈ span K (Set.range b), ∀ y ∈ span K (Set.range b), B y x = -B x y) :
    (Matrix.of fun c c' => B (b (.inr c)) (b (.inr c'))).det ≠ 0 := by
  intro w557112
  obtain ⟨β, w814361, hβ⟩ := Matrix.exists_vecMul_eq_zero_iff.2 w557112
  have w317364 : ∑ k, β k • b (.inr k) ∈ span K (Set.range b) :=
    sum_mem fun k _ => smul_mem _ _ (subset_span ⟨_, rfl⟩)
  have hdR : ∑ k, β k • b (.inr k) ∈ span K (Set.range (b ∘ Sum.inl)) := by
    refine (hR _).2 ⟨w317364, fun x hx => ?_⟩
    obtain ⟨γ, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hx
    have h1 : ∀ a, B (∑ k, β k • b (.inr k)) (b (.inl a)) = 0 := fun a => by
      rw [hanti _ (subset_span ⟨_, rfl⟩) _ w317364, neg_eq_zero]
      exact ((hR _).1 (subset_span ⟨a, rfl⟩ : (b ∘ Sum.inl) a ∈ span K (Set.range (b ∘ Sum.inl)))).2 _ w317364
    have h2 : ∀ k', B (∑ k, β k • b (.inr k)) (b (.inr k')) = 0 := fun k' => by
      have := congrFun hβ k'
      simpa [Matrix.vecMul, dotProduct, map_sum, map_smul] using this
    rw [map_sum, Fintype.sum_sum_type]
    simp only [map_smul, h1, h2, smul_zero, Finset.sum_const_zero, add_zero]
  have hdisj := (linearIndependent_sum.1 hb).2.2
  have w579870 := Submodule.disjoint_def.1 hdisj _ hdR (sum_mem fun k _ => smul_mem _ _ (subset_span ⟨k, rfl⟩))
  exact w814361 (funext fun k => Fintype.linearIndependent_iff.1 (linearIndependent_sum.1 hb).2.1 β w579870 k)

theorem w829261 {μ : Type} [Fintype μ] (φ : M →ₗ[K] K) (v : μ → M) {a₀ : μ} (ha₀ : φ (v a₀) ≠ 0)
    (d : M) : (∀ x ∈ span K (Set.range v) ⊓ LinearMap.ker φ, B d x = 0) ↔
      ∀ a b, B d (v a) * φ (v b) - B d (v b) * φ (v a) = 0 := by
  constructor
  · intro h a b
    have hx : φ (v b) • v a - φ (v a) • v b ∈ span K (Set.range v) ⊓ LinearMap.ker φ :=
      ⟨sub_mem (smul_mem _ _ (subset_span ⟨a, rfl⟩)) (smul_mem _ _ (subset_span ⟨b, rfl⟩)), by
        show φ _ = 0
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring⟩
    have := h _ hx
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    linear_combination this
  · rintro h x ⟨hxW, hx0⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hxW
    replace hx0 : φ (∑ a, c a • v a) = 0 := hx0
    rw [map_sum] at hx0
    simp only [map_smul, smul_eq_mul] at hx0
    have key : φ (v a₀) * B d (∑ a, c a • v a) = 0 := by
      rw [map_sum, Finset.mul_sum]
      calc ∑ a, φ (v a₀) * B d (c a • v a)
          = ∑ a, B d (v a₀) * (c a * φ (v a)) :=
            Finset.sum_congr rfl fun a _ => by
              rw [map_smul, smul_eq_mul]
              linear_combination c a * h a a₀
        _ = 0 := by rw [← Finset.mul_sum, hx0, mul_zero]
    exact (mul_eq_zero.1 key).resolve_left ha₀
end Abstract

end w439130.V.w121505.w272880
