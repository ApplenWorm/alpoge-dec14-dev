import P.M73138
import P.M01991
import P.M92859

set_option autoImplicit false
noncomputable section
namespace w581521.Z.v080436
open Matrix w581521.w063846 w581521.H w581521.L w581521.w234091 IntermediateField Module NumberField
open w399838 (A w123946)
open w399838.Z (w599283 w541192 w857491 w069397 w214441)

theorem w280591 (D : w063846) {M : ℕ} (M0 : 0 < M) : ∃ Δ : Finset (w473129 D.n), Δ.card ≤ (M ^ D.n) ^ D.n ∧
    ∀ γ ∈ D.w499190 3, ∃ δ ∈ Δ, δ ∈ D.w499190 3 ∧ γ * δ⁻¹ ∈ D.w499190 M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ ∈ D.w499190 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp), fun γ g => ⟨_, Finset.mem_image_of_mem r (Finset.mem_univ _),
    r1 _ ⟨γ, g, rfl⟩, (w257436 g (r1 _ ⟨γ, g, rfl⟩)).2 (w014140.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem w740368 {d d' Y c : ℕ} {l R : ℝ} (w669257 : 0 ≤ R) (d0 : 0 < d') (h : d' ≤ d * Y) (h' : l ≤ d' ^ 2 * (R + Y))
    (e : Y + 1 + Y ≤ c) : l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  have t : Y + 1 ≤ (d + 2) ^ Y := Nat.lt_pow_self (by omega)
  have k : (d' * (Y + 1) : ℝ) ≤ (d + 2) ^ c := by
    exact_mod_cast (Nat.mul_le_mul (h.trans (Nat.mul_le_mul (d.le_add_right 2) (Y.le_succ.trans t))) t).trans
      (by rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by omega) e)
  have u : l / d' ≤ d' * (R + Y) := (div_le_iff₀' (Nat.cast_pos.2 d0)).2 (h'.trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_right k (show 0 ≤ R + 1 by linarith), mul_nonneg (mul_nonneg d'.cast_nonneg Y.cast_nonneg) w669257]

theorem w977672 (f1 : w230523.w459039) (w444202 : w810138.w527224.w248785) (r2 : w757445) (ga : w994896) (fl : w399838.K.w663842) (fr : w399838.Z.w670279) : w399838.Z.w551620 := by
  intro D C b M a 𝒜 B w433119 y k _ R I w570589 x m p c₀
  classical
  have L := w433119.lv.1
  have w654583 := v395425 L
  have hN := fr D C b M a 𝒜 B w433119
  obtain ⟨Δ, w085129, hΔ⟩ := w280591 D L.1
  obtain ⟨E, _, e1, e2, w694113⟩ : ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E), (∀ z : ℂ, w123946 b z → z ∈ E) ∧
      finrank ℚ E ≤ A 1 b ∧ |discr E| ≤ A 1 b := by
    obtain ⟨-, -, ζ, -, i, e, -, h⟩ := fl b {z | w123946 b z} B fun _ => id
    haveI : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | w123946 b z}) := e ▸ adjoin.finiteDimensional i.tower_top
    haveI w086941 : NumberField (adjoin ℚ {z : ℂ | w123946 b z}) := {}
    exact ⟨_, w086941, fun z m => subset_adjoin _ _ m, h⟩
  have w492572 := mul_ne_zero (A 30 b).factorial_ne_zero (Int.natAbs_ne_zero.2 (discr_ne_zero E))
  have w352017 : (A 30 b).factorial * (discr E).natAbs ≤ A 31 b := (Nat.mul_le_mul (Nat.factorial_le_pow _)
    (le_trans (by rw [Int.abs_eq_natAbs] at w694113; exact_mod_cast w694113) (w599283 (by omega) b))).trans
      (((pow_succ _ _).ge.trans (w857491 (by omega) (by omega))).trans_eq (w541192 1 30 b))
  have sz := w433119.sz.1
  have w926680 : finrank ℚ E * Δ.card ≤ A 31 b := ((Nat.mul_le_mul (e2.trans (w214441 1 _)) (w085129.trans (w857491 (b := A 1 b)
    ((w857491 (by omega) (by omega)).trans (Nat.le_add_right _ _)) (by have := w214441 1 b; omega)))).trans
      ((pow_two _).ge.trans (w857491 (Nat.le_add_right _ 3) (by omega)))).trans (by rw [w541192, w541192]; exact w599283 (by omega) b)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((w462446 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → (∀ b ∈ E, σ b = b) → ∃ γ ∈ D.w499190 3,
      w810138.F.v089376 D.X (C.θ M) σ x (v089970 γ x) ∧ ∀ c₀ j, σ (v066965 C M 𝒜 c₀ x j) = v066965 C M 𝒜 c₀ (v089970 γ x) j := fun σ s z => by
    have w966821 := z _ (e1 _ w433119.sz.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := w374647 C L.1 w654583 (s _ I.2.2.1) w966821 m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (w772619 p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 w654583 w966821).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L (s _ I.2.2.1) w966821 a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ E) _ (v066965 C M 𝒜 c₀ x) (Δ.image fun δ => v066965 C M 𝒜 c₀ (v089970 δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w)) fun b w => s b (le_sup_right (a := k) w)
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← w796925 C L d3 (w308752 d2 m), ← w964983.P.w963817, inv_mul_cancel_right]
  obtain ⟨K, _, K0, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (v066965 C M 𝒜 c₀ x)) ⊔ E ≤ K :=
    sup_le (adjoin_le_iff.2 (Set.range_subset_iff.2 K2)) (le_sup_right.trans K0)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI w086941 : NumberField ↥(adjoin ℚ (Set.range (v066965 C M 𝒜 c₀ x)) ⊔ E) := {}
  have w553964 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, w086941, fun j => le_sup_left (b := E) (subset_adjoin _ _ ⟨j, rfl⟩), fun z w => le_sup_right (b := E) (e1 z w),
    w740368 (Y := A 31 b) (Finset.sum_empty.ge.trans (w570589 ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans ((mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ w926680)))))
      ((w810138.w557246.w408519.P.w413376 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      ((le_trans (by rw [pow_two]; nlinarith only []) (w857491 (b := A 31 b) (k := 2) le_rfl (by omega))).trans
        (by rw [w541192]; exact w599283 (by omega) b))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ w839332 C y O]
  refine add_le_add (w570589 _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    ((Finset.sum_le_sum_of_subset_of_nonneg (t := ((A 30 b).factorial * (discr E).natAbs).primeFactors) (fun q h => ?_)
      fun q _ _ => w553964 q).trans ?_)
  swap
  · rw [← Real.log_prod fun q h => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors h).ne', ← Nat.cast_prod]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero w492572) (Nat.prod_primeFactors_dvd _)).trans w352017))
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, w492572⟩
  obtain ⟨O, σ, v, w711549, b, w747348, w583709⟩ := w444202 _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  have w392112 : ∀ b ∈ E, σ b = b := fun b w => by_contra fun z =>
    nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v w711549 ⟨_, w, z⟩)).mul_left _)
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v w711549 ⟨b, w, z⟩))) w392112
  obtain ⟨s, s1, s2⟩ := w372730 O ((C.base M L.1 w654583).1.model.ne x m)
  obtain ⟨K', _, -, -, w513889⟩ := fin s
  have w285131 := hN q qp (not_le.1 fun z => nd ((qp.dvd_factorial.2 z).mul_right _)) O v x m γ g s
    (fun ⟨t, t1, t2, w823203⟩ => h' (.inr ⟨O, v, t, by simpa only [w772619 p] using t1, (w854379 p t).1 t2,
      by simpa only [w772619 p] using w823203⟩)) s1 ((w949594 j s).2 s1) fun i => ⟨s2 i, by
        rw [← w217535 j]
        exact w711549 _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, w513889 (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := w956837 σ
  exact w583709 ((hF b).1 (sup_le (c := F) (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (w796925 C L w285131 m c₀) i)))) (fun z w => (hF z).2 (w392112 z w)) w747348))

end w581521.Z.v080436
