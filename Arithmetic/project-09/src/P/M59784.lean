module
public import P.M48907

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w772755.w063982
open Matrix Module w439130.V.w564828

theorem w101943 {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, w477261, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (w477261.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have w382661 : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp w382661)).ne_zero

variable {K : Type} [Field K] [CharZero K]

theorem w910200 {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K) (x : K) :
    (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

def v279246 {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) : Fin r → Derivation ℚ K K :=
  fun a => ∑ c, B a c • v c

theorem w947504 {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) (a : Fin r) (x : K) :
    v279246 B v a x = ∑ c, B a c * v c x := by
  simp only [v279246, w910200, Derivation.smul_apply, smul_eq_mul]

theorem w243571 {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    v279246 A (v279246 B v) = v279246 (A * B) v := by
  funext a
  simp only [v279246, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem w227449 {r : ℕ} (v : Fin r → Derivation ℚ K K) : v279246 1 v = v := by
  funext a
  simp [v279246, Matrix.one_apply, ite_smul]

theorem w755368 {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (v279246 B v)) ≤ Submodule.span K (Set.range v) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

theorem w406195 {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (hAB : A * B = 1) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (v279246 B v)) = Submodule.span K (Set.range v) := by
  refine le_antisymm (w755368 B v) ?_
  have h := w755368 A (v279246 B v)
  rwa [w243571, hAB, w227449] at h

theorem w845114 (f g : K) (u w : Derivation ℚ K K) :
    ⁅f • u, g • w⁆ = (f * g) • ⁅u, w⁆ + (f * u g) • w - (g * w f) • u := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz,
    Derivation.add_apply, Derivation.sub_apply]
  ring

theorem w014086 {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (w573381 : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span K (Set.range v)) {u w : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) (hw : w ∈ Submodule.span K (Set.range v)) :
    ⁅u, w⁆ ∈ Submodule.span K (Set.range v) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  rw [sum_lie]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [lie_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [w845114]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (w573381 a b))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

end w439130.V.w564828.w772755.w063982

namespace w439130.V.w564828.w772755
open Matrix Module w439130.V.w564828 w439130.V.w564828.v786994 w439130.V.w564828.w772755.w063982

theorem w064051 : w181169 := by
  intro expansion 𝒮 X r v w573381
  classical
  obtain ⟨⟨hκ, hli⟩, w751357⟩ := w573381
  have w637352 : w850248.w101243 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let E : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have w606282 : ∀ y, E y = ∑ a, x a * v a y := fun y => by
      simp only [E, w910200, Derivation.smul_apply, smul_eq_mul]
    have w225853 : ∀ y ∈ X.κ, E y = 0 := fun y hy => by
      rw [w606282]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hE : E = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis w637352 E w225853]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [w606282, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hE a
  obtain ⟨f, hf⟩ := w101943 M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have w571516 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [w571516, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  let v' := v279246 A⁻¹ v
  have w202720 : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [w947504]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have w639332 : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [w910200, Derivation.smul_apply, smul_eq_mul, w202720, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have w477261 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    w406195 A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have w579418 : ∀ E ∈ Submodule.span X.K (Set.range v'), (∀ b, E (X.T (f b)) = 0) → E = 0 := by
    intro E hE hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hE
    have hβ : β = 0 := funext fun b => (w639332 β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    w477261 ▸ Submodule.subset_span ⟨a, rfl⟩
  refine ⟨v', ⟨fun a x hx => ?_, ?_⟩, w477261, fun a b => w579418 _ ?_ fun d => ?_⟩
  · rw [w947504]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    rw [← w639332 g b, hg, Derivation.zero_apply]
  · rw [w477261]
    exact w014086 v w751357 (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, w202720, w202720]
    split_ifs <;> simp

theorem w124926 : w519471 := by
  intro 𝒮 X Φ r v v' μ w573381 w477261 w968821
  classical
  obtain ⟨e, he, hs⟩ := w968821
  have hg : ∀ a, ∃ c : Fin r → X.K, ∑ b, c b • v' b = v a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (w477261 ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose g hg using hg
  have w557112 : (Matrix.of g).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hc0
    have hsum : ∑ a, c a • v a = 0 := by
      calc ∑ a, c a • v a = ∑ b, (c ᵥ* Matrix.of g) b • v' b := by
            simp only [← hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = 0 := by simp [hc]
    funext a
    exact Fintype.linearIndependent_iff.1 w573381.2 c hsum a
  refine ⟨e * (Matrix.of g).map X.ι, ?_, fun a => ?_⟩
  · have w428092 : ((Matrix.of g).map X.ι).det = X.ι (Matrix.of g).det := (RingHom.map_det X.ι _).symm
    rw [det_mul, w428092]
    exact mul_ne_zero he ((map_ne_zero X.ι).2 w557112)
  · have w990265 : (fun f => (e * (Matrix.of g).map X.ι) *ᵥ X.w628129 v' f) = fun f => e *ᵥ X.w628129 v f := by
      funext f
      rw [← Matrix.mulVec_mulVec]
      congr 1
      funext a
      simp only [w156643.w628129, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
      rw [← hg a, w910200, Finset.sum_div, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, map_mul]
    rw [w990265]
    exact hs a

end w439130.V.w564828.w772755
