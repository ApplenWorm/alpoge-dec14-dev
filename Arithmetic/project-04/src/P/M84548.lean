module
public import P.M41613
import P.M35996
import P.M88644
import P.M83746

@[expose] public section

noncomputable section
namespace w439130.w534333
open MvPolynomial w439130.V w439130.V.w618655

namespace w221525

theorem w385598 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    w854558 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (w573381 : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (w573381 i)

theorem w808768 {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Empty → K) (z : Fin n → K) (y : K)
    (p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ)) :
    w492717 z y (p.map (rename (Equiv.emptySum Empty (Fin n))).toRingHom) = w930919 c z y p := by
  have h : (aeval z).toRingHom.comp (rename (Equiv.emptySum Empty (Fin n))).toRingHom = w021680 c z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [w021680]
    · rintro (k | i)
      · exact k.elim
      · simp [w021680]
  rw [w492717, Polynomial.eval₂_map, h]
  rfl

end w221525

theorem w662403 : w221525 := by
  intro hS dual G G' hL w080602 hmonic g K _ _ n z w477261
  classical
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := w477261
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  let c : Empty → K := fun k => k.elim
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) z := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 hb
  obtain ⟨D, w363338, w637352⟩ := dual K (gen c) n z hbasis
  have hmem : ∀ x : K, x ∈ gen w := fun x => hgen ▸ IntermediateField.mem_top
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro x _
    have h1 : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin (gen c) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w))
    exact h1 (hmem x)
  let X : v386368 :=
    { K := K
      κ := gen c
      w775708 := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := n
      T := z
      basis := hbasis
      D := D
      vertical := w363338
      dual := w637352 }
  have w692249 : Field.v686540 (3 * g + 1) X z c w := by
    refine ⟨hz, rfl, ?_, ?_, fun k => k.elim, fun l => w056610.w637777.w968506 (by omega) (hw l),
      fun i => w056610.w637777.w968506 (by omega) (w221525.w385598 z i)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w)) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact hgen
    · change Fintype.card (Fin n) + Fintype.card Empty + Fintype.card (Fin s) + n ≤ 3 * g + 1
      simp only [Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, w370961, w703229, w939007, w432456, w197245, -, hrep⟩ := hmonic (3 * g + 1) X _ _ _ z c w w692249
  have hbound : G (3 * g + 1) ≤ G' g := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact hL.le (i := 2) (show G (3 * g + 1) ≤ G (G g) from hG.1 ((h2.trans h1).trans (hG.2 g))) (by norm_num)
  have htop : (gen fun o : Option (Fin n) => o.elim ϑ z) = ⊤ := by
    set L := gen fun o : Option (Fin n) => o.elim ϑ z
    have w811480 : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩
    have w775709 : ϑ ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have hcz : ∀ k, Sum.elim c z k ∈ L := by
      rintro (k | i)
      · exact k.elim
      · exact w811480 i
    have w118161 : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ), w930919 c z ϑ p ∈ L := by
      intro p
      rw [w930919, Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun k _ => mul_mem (w221525.eval₂_mem L _ hcz _) (pow_mem w775709 _)
    rw [eq_top_iff]
    intro x _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem x)
    rintro _ ⟨l, rfl⟩
    obtain ⟨q, p, -, -, w190203, w221290⟩ := hrep (3 * g + 1) le_rfl (w l)
      (w056610.w637777.w968506 (by omega) (hw l))
    have hwl : w l = w930919 c z ϑ p / w021680 c z q := eq_div_of_mul_eq w190203 (by rw [mul_comm]; exact w221290)
    rw [hwl]
    exact div_mem (w118161 p) (w221525.eval₂_mem L _ hcz q)
  refine ⟨ϑ, W.map (rename (R := ℤ) (Equiv.emptySum Empty (Fin n))).toRingHom,
    ⟨w939007.map _, ?_, ?_, htop⟩, ⟨?_, fun k => ?_⟩,
    w056610.w637777.w968506 hbound w370961⟩
  · rw [w221525.w808768 c]
    exact w432456
  · rw [Polynomial.derivative_map, w221525.w808768 c]
    exact w197245
  · exact (Polynomial.natDegree_map_le).trans (w703229.1.trans hbound)
  · rw [Polynomial.coeff_map]
    exact w056610.w637777.w586498 hbound
      ((w951798 _ (Fin n) (G (3 * g + 1)) 0 (W.coeff k) 0).2.2.2.2.2.2.2.2.2.1 (w703229.2 k) _)

end w439130.w534333
