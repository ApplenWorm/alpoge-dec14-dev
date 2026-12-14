import P.M42450
import P.M33266
import P.M88060
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w175273.R.w715144
open Matrix Filter Topology w581521 w581521.H w581521.Z w581521.Z.v080436 w581521.Z.w117227 IntermediateField NumberField
open w810138.F (w340002 v343061)
open w228282.w642562 (w958879 w909225 ht w022064 w654877 w930260 w337852 w521768 w773707)
open Module (finrank)
open w399838 (A w123946)
open w399838.Z (w857491 w541192)

theorem w248670 (hc : w837530.w272498) (wt : w930260) (f1 : w230523.w459039) : ∀ (K : w870640) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → w654877 K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → w521768 O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : w870640) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      w909225 k ≤ w909225 K + 2 * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  intro K _ κ _ ξ S n Q l hn hS hQ h
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI w086941 : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ w773707 K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => w322135 wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, w086941, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add le_rfl ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (w839249 hQ)

attribute [local irreducible] A
theorem w977672 (wt : w930260) (f1 : w230523.w459039) (r2 : w757445) (ga : w994896) (fl : w399838.K.w663842) (fr : w399838.Z.w670279) (w685942 : w837530.w272498) {D : w063846} {C : D.v410370}
    {b M a : ℕ} {𝒜 : Fin (a + 1) → w427199 D.n ℚ} (B : w399838.w524132 b) (w433119 : w399838.Z.w016176 C b M 𝒜) {y} {k : w870640} [NumberField k] {t : ℝ}
    (I : C.w231743 k y) (w757149 : w654877 k (w839332 C y) t) {x} (m : x ∈ D.X) (p : w810138.w478944 (C.θ 3 y) (C.θ 3 x)) : ∃ (k' : w870640) (_ : NumberField k'),
      (∀ c₀ j, v066965 C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, w123946 b z → z ∈ k') ∧
        w909225 k' + finrank ℚ k' ≤ A 32 b * (w909225 k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have L := w433119.lv.1
  have w654583 := v395425 L
  have hN := fr D C b M a 𝒜 B w433119
  have z := w433119.sz.1
  obtain ⟨Δ, w085129, hΔ⟩ := w280591 D L.1
  replace w085129 : Δ.card ≤ A 31 b := w085129.trans (w399838.w693945.w857491 (j := 30) B (w399838.w693945.w857491 (j := 29) B (w399838.w693945.v381367 (by omega)) (w399838.w693945.v381367 (by omega)))
    (w399838.w693945.v381367 (by omega)))
  have hc := w248670 w685942 wt f1
  obtain ⟨-, -, ζ, ⟨P, P0, w237790, -, hP⟩, w662402, e, -, w352017⟩ := fl b {z | w123946 b z} B fun _ => id
  rw [← e] at w352017
  haveI := adjoin.finiteDimensional (w662402.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace w352017 : (discr ℚ⟮ζ⟯).natAbs ≤ A 31 b := w399838.w693945.up (j := 1) (Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le w352017.2))
  obtain ⟨S, cS, hS⟩ : ∃ S : Finset (Unit → ℂ), S.card ≤ A 31 b ∧ ∀ σ : ℂ ≃+* ℂ, (fun _ => σ ζ) ∈ S :=
    ⟨(P.aroots ℂ).toFinset.image fun z _ => z, Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (w399838.w693945.up w237790)))), fun σ => Finset.mem_image.2
        ⟨σ ζ, Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom _ P).trans
          (by rw [hP, map_zero])⟩), rfl⟩⟩
  have w492572 := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮ζ⟯)
  have w553964 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  obtain ⟨k₁, _, l1, w617143, d1, w747348⟩ := hc k Unit (fun _ => ζ) S _ _ _ cS (fun σ _ => hS σ) ((wt k).2.1 _ w492572)
    fun O q σ τ qp v w711549 _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v w711549 ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  have w942729 : ∀ z : ℂ, w123946 b z → z ∈ k₁ := fun z h => adjoin_simple_le_iff.2 (w617143 ()) (e.ge (subset_adjoin _ _ h))
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((w462446 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.w499190 3,
      w810138.F.v089376 D.X (C.θ M) σ x (v089970 γ x) ∧ ∀ c₀ j, σ (v066965 C M 𝒜 c₀ x j) = v066965 C M 𝒜 c₀ (v089970 γ x) j := fun σ s => by
    have w966821 := s _ (w942729 _ w433119.sz.2.1)
    have w209388 := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := w374647 C L.1 w654583 w209388 w966821 m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (w772619 p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 w654583 w966821).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L w209388 w966821 a1 a2⟩
  obtain ⟨k₂, w086941, w079641, w020316, d2, w583709⟩ := hc k₁ _ (fun j : _ × _ => v066965 C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => v066965 C M 𝒜 j.1 (v089970 δ x) j.2) _ _ _ (Finset.card_image_le.trans w085129)
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← w796925 C L d3 (w308752 d2 m), ← w964983.P.w963817, inv_mul_cancel_right])
    (w359202 wt (((wt k).2.2.2 k₁ _ t 0 l1).1 w757149) ((wt k₁).2.1 _ (A 30 b).factorial_pos)) fun O q σ τ qp v w711549 al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := w372730 O ((C.base M L.1 w654583).1.model.ne x m)
      have w285131 := hN q qp (not_le.1 fun l => h' (.inr ((v1 O _).lt_of_ne fun z =>
        v.ne (w167232 O (Nat.dvd_factorial qp.pos l) z)))) O v x m γ g s
        (fun ⟨t, t1, t2, w823203⟩ => h' (.inl ⟨t, by simpa only [w772619 p] using t1, (w854379 p t).1 t2,
          by simpa only [w772619 p] using w823203⟩)) s1 ((w949594 j s).2 s1) fun i => ⟨s2 i, by
            rw [← w217535 j, show τ (v343061 (C.θ M) s x i) = σ (v343061 (C.θ M) s x i) from e (s, .inl i)]
            exact w711549 _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (w796925 C L w285131 m i.1) i.2)
  have w214124 : (0 : ℝ) ≤ A 31 b := Nat.cast_nonneg _
  have w446746 : ∀ {q : ℕ}, q ≤ A 31 b → A 31 b * Real.log q ≤ A 31 b * A 31 b := fun h =>
    mul_le_mul_of_nonneg_left ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 h)) w214124
  refine ⟨k₂, w086941, fun c₀ j => w020316 (c₀, j), fun z h => w079641 (w942729 z h), (v957874 zero_le_two w214124 (w553964 _) w214124 (w553964 _) (w539130 k) (w839249 w757149) (w473141 k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 w747348 w583709).trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (add_nonneg (w539130 k) (w839249 w757149)) (sq_nonneg _)))⟩
  have a1 := w446746 w352017
  have a2 := w446746 (w399838.w693945.w249014 (j := 30) B le_rfl)
  have a3 : ((A 31 b + 3 : ℕ) : ℝ) ^ 5 ≤ A 32 b := by
    exact_mod_cast (w857491 le_rfl (le_add_right (w399838.w693945.w220534 B (by decide)))).trans_eq (w541192 1 31 b)
  push_cast at a3
  generalize (A 31 b : ℝ) = X at w214124 a1 a2 a3 ⊢
  nlinarith [pow_nonneg w214124 2, pow_nonneg w214124 3, pow_nonneg w214124 4, pow_nonneg w214124 5]
end w175273.R.w715144
