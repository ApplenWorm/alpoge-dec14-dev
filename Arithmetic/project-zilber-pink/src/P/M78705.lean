import P.M17705

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem w546767 {α β : Type} [Fintype β] (C : β → ℝ) {y : ℝ} {S : Finset α} (P : β → α → Prop) (h : ∀ a ∈ S, ∃ b, P b a)
    (hc : (∑ b, C b) * y < S.card) : ∃ b, ∃ S' ⊆ S, (∀ a ∈ S', P b a) ∧ C b * y < S'.card := by
  classical
  by_contra! h'
  refine hc.not_ge ((Nat.cast_le.2 ((Finset.card_le_card (t := Finset.univ.biUnion fun b => S.filter (P b))
    fun a ha => by simpa [ha] using h a ha).trans Finset.card_biUnion_le)).trans ?_)
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun b _ => h' b _ (S.filter_subset _) fun a ha => (Finset.mem_filter.1 ha).2
theorem w506890 {c c' : ℝ} (h0 : 0 < c') (h : c' ≤ c) {τ : w300491 g} (a : v354052 c τ) : v354052 c' τ :=
  ⟨a.1, fun i => h.trans (a.2.1 i), fun i j => (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (a.2.2.1 i j), fun m =>
    (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i _ => mul_nonneg ((h0.le.trans h).trans (a.2.1 i))
      (sq_nonneg _))).trans (a.2.2.2.1 m), a.2.2.2.2⟩
theorem w427449 {A κ : Type} [Finite κ] (θ : A → κ → ℂ) (W : Set A) : ∃ s : Finset (MvPolynomial κ ℂ),
    (∀ P ∈ s, (∃ k, P.IsHomogeneous k) ∧ ∀ T ∈ W, eval (θ T) P = 0) ∧ ∀ x, (∀ P ∈ s, eval x P = 0) →
      ∀ P k, P.IsHomogeneous k → (∀ T ∈ W, eval (θ T) P = 0) → eval x P = 0 := by
  obtain ⟨s, a, b⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial κ ℂ)
    {P : MvPolynomial κ ℂ | (∃ k, P.IsHomogeneous k) ∧ ∀ T ∈ W, eval (θ T) P = 0}).1 (IsNoetherian.noetherian _)
  exact ⟨s, a, fun x h P k h1 h2 => (Submodule.span_le (p := RingHom.ker (eval x))).2 h
    (b.le (Submodule.subset_span ⟨⟨k, h1⟩, h2⟩))⟩
theorem w011656 {κ κ' : Type} (α : κ' → κ →₀ ℕ) (x : κ → ℂ) (i : κ') : v454453 α x i = eval x (monomial (α i) 1) := by
  simp [eval_monomial, v454453]

theorem w731930 {o κ : Type} (π : o → κ → κ) (e : ℕ) (β : o × κ →₀ ℕ) :
    (e • β.mapDomain fun k => (k.1, π k.1 k.2)).degree = e * β.degree ∧ (∀ χ : o → ℚ,
      ((e • β.mapDomain fun k => (k.1, π k.1 k.2)).sum fun k n => (n : ℚ) * χ k.1) = e * β.sum fun k n => (n : ℚ) * χ k.1) ∧
    ∀ (x y : o × κ → ℂ) (s : ℂ), (∀ k, x (k.1, π k.1 k.2) ^ e = s * y k ^ e) →
      ((e • β.mapDomain fun k => (k.1, π k.1 k.2)).prod fun k n => x k ^ n) = s ^ β.degree * (β.prod fun k n => y k ^ n) ^ e := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapDomain_add, smul_add, map_add, map_add, ha.1, hb.1]
    refine ⟨(mul_add _ _ _).symm, fun χ => ?_, fun x y s h => ?_⟩
    · simp [Finsupp.sum_add_index', add_mul, ha.2.1, hb.2.1, mul_add]
    · simp only [Finsupp.prod_add_index', pow_zero, pow_add, implies_true, ha.2.2 x y s h, hb.2.2 x y s h]
      ring
  | single k n =>
    rw [Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul]
    exact ⟨by simp [-Finsupp.single_mul], fun χ => by simp [-Finsupp.single_mul, mul_assoc], fun x y s h => by
      simp [-Finsupp.single_mul, pow_mul, h, mul_pow, pow_right_comm _ n]⟩
theorem w567340 (G : w486896) (l : w326116) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (w841755 : w521616 g r M 𝒯) {𝔲 : Sub r}
    (Z : w380327 g r M 𝔲) {γ : w467740 (g + r)} (hγ : w419489 γ) : ∃ Z' : w380327 g r M 𝔲, ∀ δ ∈ w457624 g r M, ∀ T ∈ Z.v129527 ∩ Z.Z,
      v089970 (γ * δ).1 T ∈ Z'.v129527 ∩ Z'.Z := by
  obtain ⟨e, e0, h⟩ := w841755.mono
  obtain ⟨π, ζ, h1, -, h2⟩ := h γ hγ
  have t := w731930 (fun o => π o) e
  refine ⟨⟨_, _, fun i => (t _).1.trans ((congrArg _ (Z.deg i)).trans (t _).1.symm), fun S hS a => Z.ind S hS fun i =>
    ⟨Z.deg i, fun S' b => mul_left_cancel₀ (Nat.cast_ne_zero.2 e0.ne') (((t _).2.1 fun o => v821038 o ⬝ᵥ S' *ᵥ v821038 o).symm.trans
      (((a i).2 S' b).trans ((t _).2.1 fun o => v821038 o ⬝ᵥ S' *ᵥ v821038 o)))⟩⟩, fun δ hδ T ⟨⟨a, b⟩, c⟩ => ?_⟩
  obtain ⟨d1, d2⟩ := (w841755.mem δ).1 hδ
  obtain ⟨u, -, d3⟩ := d2 T a
  obtain ⟨s, -, w485701⟩ := h2 _ (w893910 G l d1 a)
  rw [← w963817 G l d1 hγ a, d3] at w485701
  have m := w893910 G l (w698765 l hγ d1) a
  have w531433 : ∀ k : w247873 g r M, co M (v089970 (γ * δ).1 T) (k.1, π k.1 k.2) ^ e = (s * u) ^ e * co M T k ^ e := fun k => by
    rw [w485701, Pi.smul_apply, smul_eq_mul, mul_pow, mul_pow, h1, mul_one, mul_pow, mul_pow, mul_assoc]
  have w644158 : (s * u) ^ e ≠ 0 := fun z => ((w841755.off _ m).2 none).elim fun k hk => pow_ne_zero e hk (by
    simpa [z] using w531433 (none, (π none).symm k))
  have w933416 := fun β => (t β).2.2 _ _ _ w531433
  exact ⟨⟨m, fun i => ⟨(w933416 _).trans_ne (mul_ne_zero (pow_ne_zero _ w644158) (pow_ne_zero _ (b i).1)), (w933416 _).trans_ne
    (mul_ne_zero (pow_ne_zero _ w644158) (pow_ne_zero _ (b i).2))⟩⟩, m, funext fun i => (w933416 _).trans
      ((congrArg₂ (_ ^ · * · ^ e) (Z.deg i) (congrFun c.2 i)).trans (w933416 _).symm)⟩

end N
end w228282
