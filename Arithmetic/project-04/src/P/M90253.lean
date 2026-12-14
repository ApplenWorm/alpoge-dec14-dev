module

public import P.M97412

@[expose] public section

noncomputable section

namespace w439130.V.w052580

open Polynomial NumberField Module Finset Real w439130.V.w618655

private lemma w384922 (f : ℤ[X]) (hf : f ≠ 0) {Y : ℝ} (hY : 0 ≤ Y)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ Y) (z : ℂ) (hz : (f.map (Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖ ≤ Y + 1 := by
  set p := f.map (Int.castRingHom ℂ) with hp
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf
  have hlc : p.leadingCoeff = (f.leadingCoeff : ℂ) := by
    rw [hp, Polynomial.leadingCoeff_map_of_injective hinj]
    rfl
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf
  have w350021 : 1 ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hp0 hz
  have hsup : (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) ≤ Y.toNNReal := by
    refine Finset.sup_le fun j _ => ?_
    rw [Real.le_toNNReal_iff_coe_le hY, coe_nnnorm, hp, Polynomial.coeff_map, eq_intCast,
      Complex.norm_intCast]
    exact hc j
  have w089846 : (((Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) : NNReal) : ℝ) ≤ Y := by
    have := NNReal.coe_le_coe.2 hsup
    rwa [Real.coe_toNNReal _ hY] at this
  have hb : (Polynomial.cauchyBound p : ℝ) ≤ Y / |(f.leadingCoeff : ℝ)| + 1 := by
    unfold Polynomial.cauchyBound
    rw [NNReal.coe_add, NNReal.coe_div, coe_nnnorm, hlc, Complex.norm_intCast, NNReal.coe_one]
    gcongr
  have hY' : Y / |(f.leadingCoeff : ℝ)| ≤ Y := div_le_self hY w350021
  have h2 := NNReal.coe_lt_coe.2 h
  rw [coe_nnnorm] at h2
  linarith

private lemma w330297 (K : Type*) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (hgen : IsIntegral ℤ pb.gen) :
    |(discr K : ℚ)| ≤ |Algebra.discr ℚ pb.basis| := by
  classical
  set b := integralBasis K
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    rw [Fintype.card_fin, ← pb.finrank, Module.finrank_eq_card_basis b]
  let e : Fin pb.dim ≃ Free.ChooseBasisIndex ℤ (𝓞 K) := Fintype.equivOfCardEq hcard
  let c := pb.basis.reindex e
  have hc : Algebra.discr ℚ c = Algebra.discr ℚ pb.basis := by
    rw [Basis.coe_reindex, Algebra.discr_reindex]
  let g : 𝓞 K := ⟨pb.gen, hgen⟩
  let P : Matrix (Free.ChooseBasisIndex ℤ (𝓞 K)) (Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ :=
    fun i j => (RingOfIntegers.basis K).repr (g ^ (e.symm j : ℕ)) i
  have w430188 : ∀ i j, b.repr (c j) i = algebraMap ℤ ℚ (P i j) := by
    intro i j
    have hcj : c j = algebraMap (𝓞 K) K (g ^ (e.symm j : ℕ)) := by
      simp [c, g, PowerBasis.coe_basis]
      rfl
    rw [hcj, integralBasis_repr_apply]
  have w619250 : (⇑c) = Matrix.vecMul (⇑b) ((P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K)) := by
    funext j
    conv_lhs => rw [← b.sum_repr (c j)]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w430188, Algebra.smul_def, mul_comm]
  have key : Algebra.discr ℚ pb.basis = (algebraMap ℤ ℚ P.det) ^ 2 * (discr K : ℚ) := by
    rw [← hc, w619250, Algebra.discr_of_matrix_vecMul, coe_discr, RingHom.map_det,
      RingHom.mapMatrix_apply]
  have w557112 : P.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [key, h0]
    simp
  have h1 : (1 : ℚ) ≤ (algebraMap ℤ ℚ P.det) ^ 2 := by
    have w512847 : (1 : ℤ) ≤ P.det ^ 2 := by nlinarith [Int.one_le_abs w557112, sq_abs P.det]
    rw [algebraMap_int_eq, eq_intCast]
    exact_mod_cast w512847
  rw [key, abs_mul, abs_of_nonneg (sq_nonneg (algebraMap ℤ ℚ P.det))]
  exact le_mul_of_one_le_left (abs_nonneg _) h1

private lemma w119240 (K : Type*) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) {B : ℝ} (hB : 1 ≤ B) (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ pb.gen‖ ≤ B) :
    |(Algebra.discr ℚ pb.basis : ℝ)| ≤ (2 * B) ^ (2 * pb.dim ^ 2) := by
  classical
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have hd := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  have hnorm : |(Algebra.discr ℚ pb.basis : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ := by
    rw [eq_ratCast, Complex.norm_ratCast]
  have h2B : 1 ≤ 2 * B := by linarith
  rw [hnorm, hd, norm_prod]
  calc ∏ i : Fin pb.dim, ‖∏ j ∈ Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖
      ≤ ∏ _i : Fin pb.dim, (2 * B) ^ (2 * pb.dim) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [norm_prod]
        calc ∏ j ∈ Ioi i, ‖(e j pb.gen - e i pb.gen) ^ 2‖ ≤ ∏ _j ∈ Ioi i, (2 * B) ^ 2 := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
              rw [norm_pow]
              have hs : ‖e j pb.gen - e i pb.gen‖ ≤ 2 * B := by
                calc ‖e j pb.gen - e i pb.gen‖ ≤ ‖e j pb.gen‖ + ‖e i pb.gen‖ := norm_sub_le _ _
                  _ ≤ B + B := add_le_add (h _) (h _)
                  _ = 2 * B := by ring
              exact pow_le_pow_left₀ (norm_nonneg _) hs 2
          _ = (2 * B) ^ (2 * #(Ioi i)) := by rw [prod_const, ← pow_mul]
          _ ≤ (2 * B) ^ (2 * pb.dim) := by
              refine pow_le_pow_right₀ h2B ?_
              have := (Finset.card_le_univ (Ioi i)).trans_eq (Fintype.card_fin pb.dim)
              omega
    _ = (2 * B) ^ (2 * pb.dim ^ 2) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
        ring_nf

private lemma w533803 {g : ℕ} {H : MvPolynomial Unit ℤ} (hH : v992012 g H) :
    (MvPolynomial.uniqueAlgEquiv ℤ Unit H).natDegree ≤ g ∧
      ∀ i, |((MvPolynomial.uniqueAlgEquiv ℤ Unit H).coeff i : ℝ)| ≤ 2 ^ g := by
  obtain ⟨w795580, hsum⟩ := hH
  refine ⟨?_, fun i => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h
    have hmem : Finsupp.single default n ∈ H.support := MvPolynomial.mem_support_iff.2 h
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_single_index rfl] at hle
    have : (n : WithBot ℕ) ≤ g := by exact_mod_cast hle.trans w795580
    exact absurd hn (not_lt.2 (by exact_mod_cast this))
  · rw [MvPolynomial.coeff_uniqueAlgEquiv]
    have hz : (H.coeff (Finsupp.single default i)).natAbs ≤ 2 ^ g := by
      by_cases hm : Finsupp.single default i ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) hm).trans hsum
      · rw [MvPolynomial.notMem_support_iff.1 hm]
        simp
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hz

private lemma w849090 {k : Type} [Field k] (θ x : 𝓞 k)
    (hx : (x : k) ∈ Algebra.adjoin ℤ {(θ : k)}) : x ∈ Algebra.adjoin ℤ {θ} := by
  let f : 𝓞 k →ₐ[ℤ] k := (Algebra.ofId (𝓞 k) k).restrictScalars ℤ
  have h := Algebra.adjoin_image ℤ f {θ}
  rw [Set.image_singleton] at h
  have hx' : f x ∈ (Algebra.adjoin ℤ {θ}).map f := by
    rw [← h]
    exact hx
  obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hx'
  have hxy : y = x := RingOfIntegers.coe_injective hyx
  exact hxy ▸ hy

private lemma w150169 {S : Type*} [CommRing S] {a : S} {z : ℤ} (h : a ∣ (z : S)) :
    a ∣ ((z.natAbs : ℕ) : S) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice z with h' | h'
  · rwa [h']
  · rw [h', Int.cast_neg]
    exact (dvd_neg).2 h

private lemma w428225 {S : Type*} [CommRing S] (T : Subalgebra ℤ S) {z : ℤ} {c : S}
    (h : (z : S) * c ∈ T) : ((z.natAbs : ℕ) : S) * c ∈ T := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice z with h' | h'
  · rwa [h']
  · rw [h', Int.cast_neg, neg_mul]
    exact neg_mem h

private lemma w483424 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 ^ (3 * (g + 2) ^ 3) ≤ G' g := by
  obtain ⟨⟨-, hG⟩, hG'⟩ := hL
  have hle : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG b)
  have htwo : ∀ b, 2 ^ b ≤ G b := fun b =>
    ((Nat.pow_le_pow_left (by omega : 2 ≤ b + 2) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG b)
  have w453135 : ∀ m b, b ≤ G^[m] b := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply']
      have := hle (G^[m] b)
      have := ih b
      omega
  have w036682 : 3 * (g + 2) ^ 3 ≤ G (G g) := by
    have hx : g + 4 ≤ G g + 2 := by have := hle g; omega
    calc 3 * (g + 2) ^ 3 ≤ (G g + 2) * (G g + 2) ^ 3 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (G g + 2) ^ 4 := by ring
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG _
  calc 2 ^ (3 * (g + 2) ^ 3) ≤ 2 ^ G (G g) := Nat.pow_le_pow_right (by norm_num) w036682
    _ ≤ G (G (G g)) := htwo _
    _ = G^[3] g := rfl
    _ ≤ G^[96] (G^[3] g) := w453135 _ _
    _ = G^[99] g := (Function.iterate_add_apply G 96 3 g).symm
    _ ≤ G' g := hG' g

theorem w051603 : w362557 := by
  intro G G' hL g k _ _ θ w965683 hgen w647923
  obtain ⟨H, w152520, w954584, w247058⟩ := w647923
  set f : ℤ[X] := MvPolynomial.uniqueAlgEquiv ℤ Unit H with w388461
  have w029106 : f ≠ 0 := by
    rw [w388461, ne_eq, map_eq_zero_iff _ (MvPolynomial.uniqueAlgEquiv ℤ Unit).injective]
    exact w152520
  obtain ⟨w547617, hfc⟩ := w533803 w954584
  have w432456 : aeval (θ : k) f = 0 := by
    have h : Polynomial.eval₂ (algebraMap ℤ k) (θ : k) f =
        MvPolynomial.eval₂ (algebraMap ℤ k) (fun _ : Unit => (θ : k)) H :=
      MvPolynomial.eval₂_uniqueAlgEquiv (f := H) (φ := algebraMap ℤ k) (a := fun _ => (θ : k))
    rw [Polynomial.aeval_def, h, ← MvPolynomial.aeval_def]
    exact w247058
  have w332492 : IsIntegral ℚ (θ : k) := .of_finite ℚ _
  have w478185 : IsIntegral ℤ (θ : k) := RingOfIntegers.isIntegral_coe θ
  have w826368 : (θ : k) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 w965683
  have hadj : Algebra.adjoin ℚ {(θ : k)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w332492.isAlgebraic, hgen,
      IntermediateField.top_toSubalgebra]
  have hn : finrank ℚ k ≤ g := by
    have h1 := IntermediateField.adjoin.finrank w332492
    rw [hgen, IntermediateField.finrank_top'] at h1
    rw [h1]
    have w639494 : f.map (algebraMap ℤ ℚ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 w029106
    have hdvd : minpoly ℚ (θ : k) ∣ f.map (algebraMap ℤ ℚ) :=
      minpoly.dvd ℚ _ (by rw [aeval_map_algebraMap, w432456])
    exact (natDegree_le_of_dvd hdvd w639494).trans (natDegree_map_le.trans w547617)
  set B : ℝ := 2 ^ g + 1 with hB
  have w827248 : (0 : ℝ) ≤ 2 ^ g := by positivity
  have hB1 : 1 ≤ B := by linarith
  have hconj : ∀ φ : k →+* ℂ, ‖φ (θ : k)‖ ≤ B := by
    intro φ
    have h0 : aeval (φ (θ : k)) f = 0 := by
      have := Polynomial.aeval_algHom_apply φ.toIntAlgHom (θ : k) f
      rw [w432456, map_zero] at this
      simpa using this
    have hz : (f.map (Int.castRingHom ℂ)).IsRoot (φ (θ : k)) := by
      rw [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def, h0]
    exact w384922 f w029106 w827248 hfc _ hz
  let pb := PowerBasis.ofAdjoinEqTop w332492 hadj
  have w875231 : pb.gen = (θ : k) := rfl
  have hdim : pb.dim = finrank ℚ k := pb.finrank.symm
  have w417391 := w330297 k pb (by rw [w875231]; exact w478185)
  have w901024 := w119240 k pb hB1 (fun σ => hconj σ)
  have w175572 : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ fun i => by rw [PowerBasis.coe_basis]; exact w478185.pow _
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.1 w175572
  have hd' : (d : ℚ) = Algebra.discr ℚ pb.basis := by simpa using hd
  have w994962 : d ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [← hd', h]
    simp
  have hdk : |discr k| ≤ |d| := by
    rw [← hd'] at w417391
    exact_mod_cast w417391
  have hdR : |(d : ℝ)| ≤ (2 * B) ^ (2 * finrank ℚ k ^ 2) := by
    have hc : ((d : ℚ) : ℝ) = (d : ℝ) := Rat.cast_intCast d
    rw [← hc, hd', ← hdim]
    exact w901024
  set n₀ : ℤ := Algebra.intNorm ℤ (𝓞 k) θ with hn₀
  have w192851 : algebraMap ℤ ℚ n₀ = Algebra.norm ℚ (θ : k) := Algebra.algebraMap_intNorm (L := k) θ
  have w977205 : algebraMap ℚ ℂ (Algebra.norm ℚ (θ : k)) = ∏ σ : k →ₐ[ℚ] ℂ, σ (θ : k) :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ _
  have w410080 : |(n₀ : ℝ)| ≤ B ^ finrank ℚ k := by
    have h1 : |(n₀ : ℝ)| = ‖∏ σ : k →ₐ[ℚ] ℂ, σ (θ : k)‖ := by
      rw [← w977205, ← w192851]
      simp
    rw [h1, norm_prod]
    calc ∏ σ : k →ₐ[ℚ] ℂ, ‖σ (θ : k)‖ ≤ ∏ _σ : k →ₐ[ℚ] ℂ, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => hconj σ
      _ = B ^ finrank ℚ k := by rw [prod_const, card_univ, AlgHom.card]
  have w605708 : n₀ ≠ 0 := by
    intro h
    have : Algebra.norm ℚ (θ : k) = 0 := by rw [← w192851, h, map_zero]
    exact Algebra.norm_ne_zero_iff.2 w826368 this
  have w030396 : θ ∣ algebraMap ℤ (𝓞 k) n₀ := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 k) θ
  set A : ℝ := 2 ^ (g + 2) with hA
  set T : ℝ := 2 ^ (3 * (g + 2) ^ 3) with hT
  have w743664 : T ≤ (G' g : ℝ) := by
    have h := w483424 hL g
    rw [hT]
    exact_mod_cast h
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hBA : 2 * B ≤ A := by
    have h2 : (2 : ℝ) ≤ 2 ^ (g + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hB, hA, pow_succ, pow_succ] at *
    nlinarith
  have hgA : (g : ℝ) ≤ A := by
    have h1 : (g : ℝ) ≤ 2 ^ g := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have w074880 : ∀ j, j ≤ 3 * (g + 2) ^ 2 → A ^ j ≤ T := by
    intro j hj
    calc A ^ j ≤ A ^ (3 * (g + 2) ^ 2) := pow_le_pow_right₀ hA1 hj
      _ = T := by rw [hA, hT, ← pow_mul]; congr 1; ring
  have hnR : (finrank ℚ k : ℝ) ≤ g := by exact_mod_cast hn
  have hn2 : 2 * finrank ℚ k ^ 2 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  have w985529 : B ≤ A := by linarith
  have w958299 : |(d : ℝ)| ≤ T :=
    hdR.trans ((pow_le_pow_left₀ (by linarith) hBA _).trans (w074880 _ hn2))
  have w321812 : |(n₀ : ℝ)| ≤ A ^ finrank ℚ k :=
    w410080.trans (pow_le_pow_left₀ (by linarith) w985529 _)
  have w143579 : |(d : ℝ)| ≤ A ^ (2 * finrank ℚ k ^ 2) :=
    hdR.trans (pow_le_pow_left₀ (by linarith) hBA _)
  refine ⟨hn, ?_, ?_, (n₀ * d).natAbs, Int.natAbs_pos.2 (mul_ne_zero w605708 w994962), ?_, ?_, ?_⟩
  · have h1 : ((|discr k| : ℤ) : ℝ) ≤ (G' g : ℝ) := by
      have : ((|discr k| : ℤ) : ℝ) ≤ |(d : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast hdk
      exact this.trans (w958299.trans w743664)
    exact_mod_cast h1
  · rw [NumberField.logHeight₁_eq]
    have hfin : ∀ w : FinitePlace k, log⁺ (w (θ : k)) = 0 := by
      intro w
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _),
        ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one k (FinitePlace.maximalIdeal w) θ
    rw [finsum_eq_zero_of_forall_eq_zero hfin, add_zero]
    calc ∑ v : InfinitePlace k, (v.mult : ℝ) * log⁺ (v (θ : k))
        ≤ ∑ v : InfinitePlace k, (v.mult : ℝ) * B := by
          gcongr with v
          refine (posLog_le_abs _).trans ?_
          rw [abs_of_nonneg (apply_nonneg _ _), ← InfinitePlace.norm_embedding_eq]
          exact hconj _
      _ = (finrank ℚ k : ℝ) * B := by
          rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]
          push_cast
          rfl
      _ ≤ A * A := mul_le_mul (hnR.trans hgA) w985529 (by linarith) (by linarith)
      _ = A ^ 2 := by ring
      _ ≤ T := w074880 _ (by nlinarith)
      _ ≤ G' g := w743664
  · have h1 : (((n₀ * d).natAbs : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
      calc |(n₀ : ℝ)| * |(d : ℝ)| ≤ A ^ finrank ℚ k * A ^ (2 * finrank ℚ k ^ 2) :=
            mul_le_mul w321812 w143579 (abs_nonneg _) (by positivity)
        _ = A ^ (finrank ℚ k + 2 * finrank ℚ k ^ 2) := (pow_add _ _ _).symm
        _ ≤ T := w074880 _ (by nlinarith)
        _ ≤ G' g := w743664
    exact_mod_cast h1
  · refine w150169 ?_
    rw [Int.cast_mul]
    refine Dvd.dvd.mul_right ?_ _
    rwa [algebraMap_int_eq, eq_intCast] at w030396
  · intro c
    refine w428225 _ (w849090 θ _ ?_)
    have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) w478185
      (RingOfIntegers.isIntegral_coe c)
    rw [← hd', w875231, Algebra.smul_def, map_intCast] at h
    have h2 : (n₀ : k) * ((d : k) * (c : k)) ∈ Algebra.adjoin ℤ {(θ : k)} :=
      Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ n₀) h
    have h3 : algebraMap (𝓞 k) k (((n₀ * d : ℤ) : 𝓞 k) * c) =
        (n₀ : k) * ((d : k) * algebraMap (𝓞 k) k c) := by
      rw [map_mul, map_intCast]
      push_cast
      ring
    rw [← h3] at h2
    exact h2

end w439130.V.w052580
