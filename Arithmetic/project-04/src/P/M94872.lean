import Mathlib
set_option autoImplicit false

noncomputable section
namespace w258468.w840271.S
open IntermediateField Set
theorem v952775 {N δ B m a t L : ℕ} (hB : B = (N + 1) * (δ + 1 + 2) ^ N) (hm : m = 2 ^ 2 ^ (N + 12)) (ha : a = 2 * N * m) (ht : t = N * (B * (B + B)))
    (hL : L = B * N * a + (t * B + 1) * m + B * B) : (N * L + t) * B + (B + 1) * B ≤ (δ + 2) ^ 2 ^ (N + 16) := by
  have w570428 : N < 2 ^ N := N.lt_two_pow_self
  have e : 3 * N ≤ 2 ^ (N + 12) := by rw [pow_add]; omega
  have w377402 : m ≤ (δ + 2) ^ 2 ^ (N + 12) := hm ▸ Nat.pow_le_pow_left (by omega) _
  have w039685 : B ≤ (δ + 2) ^ 2 ^ (N + 12) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) e)
    rw [hB, show 3 * N = N + 2 * N by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul (w570428.trans_le (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by nlinarith) _)
  have NT : N ≤ (δ + 2) ^ 2 ^ (N + 12) := le_trans (le_trans N.le_succ (Nat.le_mul_of_pos_right _ (by positivity))) (hB ▸ w039685)
  have w074002 : 2 ≤ (δ + 2) ^ 2 ^ (N + 12) := (Nat.le_add_left 2 δ).trans (Nat.le_self_pow (by positivity) _)
  rw [show 2 ^ (N + 16) = 2 ^ (N + 12) * 16 by ring, pow_mul, hL, ht, ha]
  generalize (δ + 2) ^ 2 ^ (N + 12) = T at w377402 w039685 NT w074002
  have p : ∀ k ≤ 7, T ^ k ≤ T ^ 7 := fun k l => Nat.pow_le_pow_right (by omega) l
  calc _ ≤ (T * (T * T * (2 * T * T) + (T * (T * (T + T)) * T + 1) * T + T * T) + T * (T * (T + T))) * T + (T + 1) * T := by gcongr
    _ = 2 * T ^ 7 + 2 * T ^ 6 + 3 * T ^ 4 + T ^ 3 + T ^ 2 + T ^ 1 := by ring
    _ ≤ 2 ^ 9 * T ^ 7 := by have := p 6; have := p 4; have := p 3; have := p 2; have := p 1; omega
    _ ≤ T ^ 9 * T ^ 7 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w074002 9)
    _ = T ^ 16 := by ring
variable {k W σ : Type} [Field k] [Field W] [Algebra k W]
theorem v418731 [CharZero k] (fg : (⊤ : IntermediateField k W).FG) {z : σ → W} (tb : IsTranscendenceBasis k z) (V : Submodule k W) (w504903 : adjoin k (V : Set W) = ⊤) :
    ∃ w : Option σ → W, IsTranscendenceBasis k (w ∘ some) ∧ adjoin k (range w) = ⊤ ∧ ∀ o, w o ∈ V := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (V : Set W)) W := ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, w504903.ge trivial⟩ : adjoin k (V : Set W)))⟩
  obtain ⟨t, s, tt⟩ := exists_isTranscendenceBasis_subset (R := k) (V : Set W)
  obtain ⟨e⟩ := Cardinal.eq.1 (tb.cardinalMk_eq_trdeg.trans tt.cardinalMk_eq_trdeg.symm)
  obtain ⟨y, ty, my⟩ : ∃ y : σ → W, IsTranscendenceBasis k y ∧ ∀ i, y i ∈ V := ⟨_, tt.comp_equiv e, fun i => s (e i).2⟩
  have := ty.isAlgebraic_field
  have := fg_top_iff.1 fg
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range y)) W
  have : FiniteDimensional (adjoin k (range y)) W := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := Field.finite_intermediateField_of_exists_primitive_element _ W (Field.exists_primitive_element (adjoin k (range y)) W)
  obtain ⟨θ, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun F : {F : IntermediateField (adjoin k (range y)) W // F ≠ ⊤} =>
    (F.1.restrictScalars k).toSubalgebra.toSubmodule.comap V.subtype) fun F q => F.2 (eq_top_iff.2 fun a _ =>
      (w504903.ge.trans (adjoin_le_iff.2 fun v m => (q.ge trivial : (⟨v, m⟩ : V) ∈ _)) : ⊤ ≤ F.1.restrictScalars k) trivial)
  refine ⟨(Option.elim · θ.1 y), ty, ?_, fun o => by cases o; exacts [θ.2, my _]⟩
  have q : adjoin (adjoin k (range y)) {θ.1} = ⊤ := by_contra fun n => h ⟨_, n⟩ (mem_adjoin_simple_self _ θ.1)
  have := adjoin_adjoin_left k (S := range y) {θ.1}
  rw [q, restrictScalars_top] at this
  exact eq_top_iff.2 (this.le.trans (adjoin.mono _ _ _ (union_subset (range_subset_iff.2 fun i => ⟨some i, rfl⟩) (singleton_subset_iff.2 ⟨none, rfl⟩))))
theorem v343061 [CharZero k] (fg : (⊤ : IntermediateField k W).FG) {z : σ → W} (tb : IsTranscendenceBasis k z) {A : W → Prop} (w504903 : adjoin k {a | ∃ g g', A g ∧ A g' ∧ a = g / g'} = ⊤)
    (o : IsEmpty σ → A 1) : ∃ g ≠ 0, A g ∧ ∃ w : Option σ → W, IsTranscendenceBasis k (w ∘ some) ∧ adjoin k (range w) = ⊤ ∧ ∀ o, g * w o ∈ Submodule.span k {g | A g} := by
  obtain ⟨g, w586492, a⟩ : ∃ g ≠ 0, A g := by_contra fun n => n ⟨1, one_ne_zero, o ⟨fun i => tb.1.transcendental i (by
    obtain ⟨c, e⟩ := mem_bot.1 ((w504903.ge.trans (adjoin_le_iff.2 fun _ ⟨g, g', p, _, e⟩ => by
      rw [e, by_contra fun z => n ⟨g, z, p⟩, zero_div]; exact zero_mem (⊥ : IntermediateField k W)) : ⊤ ≤ ⊥) (trivial : z i ∈ ⊤))
    exact e ▸ isAlgebraic_algebraMap c)⟩⟩
  refine ⟨g, w586492, a, v418731 fg tb ((Submodule.span k {g | A g}).comap (LinearMap.mulLeft k g)) (eq_top_iff.2 (w504903.ge.trans (adjoin_le_iff.2 ?_)))⟩
  rintro _ ⟨p, q, hp, hq, rfl⟩
  have m : ∀ p, A p → g⁻¹ * p ∈ adjoin k ((Submodule.span k {g | A g}).comap (LinearMap.mulLeft k g) : Set W) := fun p h =>
    subset_adjoin _ _ (Submodule.subset_span (show A (g * (g⁻¹ * p)) by rwa [mul_inv_cancel_left₀ w586492]))
  rw [← mul_div_mul_left _ _ (inv_ne_zero w586492)]
  exact div_mem (m p hp) (m q hq)
open MvPolynomial
theorem w395834 {L ι : Type} [Field L] [Algebra k L] (f : W →ₗ[k] L) (ξ : ι → L) {c : ℕ} {A : Set W} (h : ∀ g ∈ A, ∃ P : MvPolynomial ι k, P.totalDegree ≤ c ∧ aeval ξ P = f g) {g : W}
    (m : g ∈ Submodule.span k A) : ∃ P : MvPolynomial ι k, P.totalDegree ≤ c ∧ aeval ξ P = f g := by
  obtain ⟨P, p, q⟩ := (Submodule.span_le (p := ((restrictTotalDegree ι k c).map (aeval ξ).toLinearMap).comap f)).2
    (fun g a => (h g a).elim fun P p => ⟨P, (mem_restrictTotalDegree _ _ _).2 p.1, p.2⟩) m
  exact ⟨P, (mem_restrictTotalDegree _ _ _).1 p, q⟩
theorem v957874 {ι : Type} {ξ : ι → W} {y : σ → W} (ty : IsTranscendenceBasis k y) (s : range y ⊆ range ξ) {θ : W} (m : θ ∈ Submodule.span k (range ξ)) (δ : ℕ) :
    ∃ a : Option σ → MvPolynomial ι k, (∀ o, (a o).totalDegree ≤ δ + 1) ∧ (fun o => aeval ξ (a o) / aeval ξ (1 : MvPolynomial ι k)) = (Option.elim · θ y) ∧
      ¬ AlgebraicIndependent k (Option.elim · θ y) := by
  have : ∀ o : Option σ, ∃ P : MvPolynomial ι k, P.totalDegree ≤ δ + 1 ∧ aeval ξ P = o.elim θ y := fun o => w395834 .id ξ (A := range ξ)
    (forall_mem_range.2 fun i => ⟨X i, by rw [totalDegree_X]; omega, aeval_X ξ i⟩) (by cases o; exacts [m, Submodule.subset_span (s ⟨_, rfl⟩)])
  choose a a1 a2 using this
  exact ⟨a, a1, funext fun o => by rw [map_one, div_one, a2], fun h => (AlgebraicIndependent.option_iff.1 h).2 (ty.isAlgebraic.1 θ)⟩
end w258468.w840271.S
