module
public import P.M63776
public import P.M35996
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v518328
open w439130.V.w618655 w439130.V.w618655.Field MvPolynomial

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, w450958.w586498 h hb, he⟩

private theorem w181239 {γ K : Type} [CommRing K] (c : Option γ → K) (P : MvPolynomial (Option γ) ℤ) :
    aeval c P = ((optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom).eval (c none) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem w455369 {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (p : Polynomial K) (x : K)
    (S : Finset K) (hS : p.roots.toFinset ⊆ S) :
    p.eval x = p.leadingCoeff * ∏ b ∈ S, (x - b) ^ p.roots.count b := by
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_multiset_map_count p.roots (fun b => x - b)]
  congr 1
  refine Finset.prod_subset hS fun b _ hb => ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hb
  simp [hb]

theorem w295778 : w382002 := by
  intro G G' hL hS hR E _ g γ _ c f hc hf w029106 w596599
  classical
  have hG := hL.1
  obtain ⟨w571516, w890316, -, -, hQ, -⟩ := hS
  obtain ⟨A, B, hA, hB, w068587, hAB⟩ := hQ E g (Option γ) c f hc w596599 hf
  set L := gen (c ∘ some)
  let ψ : MvPolynomial γ ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun i => ⟨c (some i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hψ : ∀ q, algebraMap L E.K (ψ q) = aeval (c ∘ some) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C n => simp [ψ]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [ψ]
  have hw : ∀ l, w854558 (G g) E.y ((c ∘ some) l) := fun l => w968506 (hG.v269580 g).le (hc.2.2 (some l))
  have key : ∀ P : MvPolynomial (Option γ) ℤ, v992012 (G g) P → aeval c P ≠ 0 →
      ∃ p : Polynomial E.K, p.eval (c none) = aeval c P ∧ p ≠ 0 ∧ p.natDegree ≤ G g ∧
        w854558 (G (G g)) E.y p.leadingCoeff ∧ p.leadingCoeff ∈ L ∧
        ∀ b ∈ p.roots, w854558 (G (G (G g))) E.y b ∧ IsAlgebraic L b := by
    intro P hP hP0
    have hPb := w450958.w670129 hP
    set q := (optionEquivLeft ℤ γ P).map ψ
    have w428092 : q.map (algebraMap L E.K) = (optionEquivLeft ℤ γ P).map (aeval (c ∘ some)).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext hψ
    have hcoeff : ∀ k, (q.map (algebraMap L E.K)).coeff k = aeval (c ∘ some) ((optionEquivLeft ℤ γ P).coeff k) := by
      intro k
      rw [w428092, Polynomial.coeff_map]
      rfl
    have hsize : ∀ k, w854558 (G (G g)) E.y ((q.map (algebraMap L E.K)).coeff k) := by
      intro k
      refine (w890316 E (G g) γ).1 (c ∘ some) _ hw ⟨_, 1, hPb.2 k, ?_, by simp, by rw [hcoeff]; simp⟩
      simpa using w450958.w191211 (σ := γ) (g := G g) (m := 1) (by simp [Nat.one_le_two_pow])
    have w000881 : (q.map (algebraMap L E.K)).eval (c none) = aeval c P := by
      rw [w428092, w181239]
    have hp0 : q.map (algebraMap L E.K) ≠ 0 := fun h => hP0 (by rw [← w000881, h, Polynomial.eval_zero])
    have w795580 : (q.map (algebraMap L E.K)).natDegree ≤ G g :=
      (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_map_le.trans hPb.1)
    refine ⟨q.map (algebraMap L E.K), w000881, hp0, w795580, hsize _, ?_, fun b hb => ⟨?_, ?_⟩⟩
    · rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
      exact (q.coeff _).2
    · have w432456 := (Polynomial.mem_roots hp0).1 hb
      exact hR E (G (G g)) _ b (hc.1.trans ((hG.v269580 g).le.trans (hG.v269580 _).le)) hp0
        (w795580.trans (hG.v269580 _).le) hsize w432456
    · refine ⟨q, fun h => hp0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hp0).1 hb
  have w346887 : aeval c A ≠ 0 := by rw [← hAB]; exact mul_ne_zero w068587 w029106
  obtain ⟨w191004, w588466, w861591, dA, w053395, w895254, w365380⟩ := key A hA w346887
  obtain ⟨pB, w294026, w302772, w187344, w635617, w860936, w769371⟩ := key B hB w068587
  set x := c none
  set R := w191004.roots.toFinset ∪ pB.roots.toFinset
  have w713276 : ∀ b ∈ R, x - b ≠ 0 := by
    intro b hb h
    rw [sub_eq_zero] at h
    rcases Finset.mem_union.1 hb with hb | hb
    · have w432456 := (Polynomial.mem_roots w861591).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, w588466] at w432456
      exact w346887 w432456
    · have w432456 := (Polynomial.mem_roots w302772).1 (Multiset.mem_toFinset.1 hb)
      rw [Polynomial.IsRoot.def, ← h, w294026] at w432456
      exact w068587 w432456
  have w725415 : ∀ p : Polynomial E.K, p.natDegree ≤ G g → ∀ b, p.roots.count b ≤ G g := fun p hp b =>
    (Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans hp)
  have hcard : ∀ p : Polynomial E.K, p.natDegree ≤ G g → p.roots.toFinset.card ≤ G g := fun p hp =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp)
  refine ⟨w191004.leadingCoeff * pB.leadingCoeff⁻¹, R, fun b => (w191004.roots.count b : ℤ) - pB.roots.count b, ?_,
    ⟨?_, fun b hb => ?_⟩, ?_, ?_, fun b hb => ⟨?_, ?_⟩⟩
  · have hf' : f = aeval c A / aeval c B := eq_div_of_mul_eq w068587 (by rw [mul_comm]; exact hAB)
    rw [hf', ← w588466, ← w294026, w455369 w191004 x R Finset.subset_union_left,
      w455369 pB x R Finset.subset_union_right, mul_div_mul_comm, div_eq_mul_inv w191004.leadingCoeff,
      ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun b hb => ?_
    rw [zpow_sub₀ (w713276 b hb), zpow_natCast, zpow_natCast]
  · calc R.card ≤ w191004.roots.toFinset.card + pB.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ G g + G g := add_le_add (hcard w191004 dA) (hcard pB w187344)
      _ ≤ G' g := hL.le (hG.v707039 (i := 1) le_rfl le_rfl) (by norm_num)
  · have w240261 : w854558 (G (G (G g))) E.y b := by
      rcases Finset.mem_union.1 hb with hb | hb
      · exact (w365380 b (Multiset.mem_toFinset.1 hb)).1
      · exact (w769371 b (Multiset.mem_toFinset.1 hb)).1
    exact w968506 (hL.le (i := 3) le_rfl (by norm_num)) w240261
  · have hinv := (w571516 E _ _ _ w635617 w635617).2.2.2.1
    have hlead := w968506 (hG.v269580 _).le w053395
    exact w968506 (hL.le (i := 4) le_rfl (by norm_num)) (w571516 E _ _ _ hlead hinv).2.1
  · exact isAlgebraic_algebraMap (⟨_, mul_mem w895254 (inv_mem w860936)⟩ : L)
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact (w365380 b (Multiset.mem_toFinset.1 hb)).2
    · exact (w769371 b (Multiset.mem_toFinset.1 hb)).2
  · have h1 := w725415 w191004 dA b
    have h2 := w725415 pB w187344 b
    have h3 : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
    simp only
    omega

end w439130.V.w214750.v518328
