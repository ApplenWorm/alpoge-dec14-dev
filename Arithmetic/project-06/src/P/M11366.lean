import P.M41258
import P.M41634
import P.M54425
import P.M13524
import P.M85641
import P.M80254
import P.M68459

noncomputable section
namespace w439130.w660845.w517469
open NumberField Polynomial w357961 w437650
open w357961.w080701 (w702044)
open D (w947286 w845157 w845592 w257917 w444649)
open v896959 (w168457)
open w906888 (w856141)

theorem w183463 : w087107 := w743018 w172623

theorem w695621 : w455637 := by
  intro n N F _ _ A B L w671926 hAn w109975 hA hB hR
  classical
  have hz : w168457 (0 : 𝓞 F) = 0 := by simp [w168457, house]
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left _ _)) (hA 0)
  set M := w947286 n A.natDegree A B with hM
  have hMb : ∀ i j, w168457 (M i j) ≤ L := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hM, w947286, Matrix.of_apply, w845157, Fin.addCases_left]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hA _
      · rw [hz]; exact hL
    | right j =>
      simp only [hM, w947286, Matrix.of_apply, w845157, Fin.addCases_right]
      rw [coeff_X_pow_mul']
      split_ifs
      · exact hB _
      · rw [hz]; exact hL
  obtain ⟨E₁, w371426, hl₁, hK₁⟩ := w856141 F _ _ M L hL hMb
  set M₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => A.coeff A.natDegree with w140021
  obtain ⟨E₂, w463963, hl₂, hK₂⟩ := w856141 F 1 1 M₀ L hL fun _ _ => hA _
  have inj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  refine ⟨E₁ * E₂, mul_ne_zero w371426 w463963, ?_, fun K _ φ hE => ?_⟩
  · have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm : ((n + A.natDegree : ℕ) : ℝ) ≤ 2 * n := by
      have : (A.natDegree : ℝ) ≤ n := by exact_mod_cast hAn
      push_cast; linarith
    have hm0 : (0 : ℝ) ≤ ((n + A.natDegree : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((n + A.natDegree : ℕ) : ℝ) = m at hl₁ hm hm0
    have g₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m + m + 1 by positivity)
    have g₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    have w607361 : 0 ≤ (n : ℝ) * L := mul_nonneg w143865 hL
    have b₁ : L + Real.log (m + m + 1) ≤ 4 * (n + 1) * (1 + L) := by nlinarith
    have b₂ : L + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ 4 * (n + 1) * (1 + L) := by
      push_cast at g₂ ⊢; nlinarith
    have c₁ : w168457 E₁ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₁.trans (mul_le_mul_of_nonneg_left b₁ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have c₂ : w168457 E₂ ≤ 4 * (n + 1) * (4 * (n + 1) * (1 + L)) :=
      (hl₂.trans (mul_le_mul_of_nonneg_left b₂ (by positivity))).trans
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity))
    have e : (0 : ℝ) ≤ (n + 1) ^ 2 * (1 + L) := by positivity
    calc w168457 (E₁ * E₂) ≤ w168457 E₁ + w168457 E₂ := w137327 _ _
      _ ≤ 32 * ((n + 1) ^ 2 * (1 + L)) := by linarith
      _ ≤ 50 * (n + 1) ^ 2 * (1 + L) := by linarith
  · rw [map_mul] at hE
    have hlc : φ (A.coeff A.natDegree) ≠ 0 := by
      intro h0
      have hr := hK₂ K φ (right_ne_zero_of_mul hE)
      have w579418 : M₀.map φ = 0 := by
        ext i j
        simp only [w140021, Matrix.map_apply, Matrix.of_apply, h0, Matrix.zero_apply]
      have hunit : IsUnit (M₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ inj).2 (leadingCoeff_ne_zero.2 w671926))
      rw [w579418, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have w795580 : (A.map φ).natDegree = A.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc
    have w713276 : A.map φ ≠ 0 := fun h0 => hlc (by rw [← coeff_map, h0, coeff_zero])
    refine ⟨w713276, fun h h₁ h₂ => ?_⟩
    have k₁ := w257917 (e := n) w795580.le w713276 (natDegree_map_le.trans w109975) h₁ h₂
    have k₂ := w444649 (e := n) (φ := B.map (algebraMap (𝓞 F) F))
      (natDegree_map_eq_of_injective inj A) ((Polynomial.map_ne_zero_iff inj).2 w671926) (natDegree_map_le.trans w109975)
    have k₃ := hR _ (gcd_dvd_right _ _) (gcd_dvd_left _ _)
    have k₄ := hK₁ K φ (left_ne_zero_of_mul hE)
    rw [hM, w845592, w845592] at k₄
    omega

open w660845.w647871 w768123 in
theorem w298239 : w647871 := by
  have h0 := D.w198499
  have hp := D.w133196
  intro a N F _ _ w452882 Λ ha hN w498175 hB hirr
  have hΛ : 0 ≤ Λ := hB.v479103
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.w392837 a N := Nat.succ_le_of_lt (by unfold D.w392837; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.w392837 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.w392837 a N); linarith
  have w107109 : D.w710569 (w768123.w475112 a N w452882) = w452882 := w945620 w498175.deg.le w498175.wt
  obtain ⟨w628797, w201918⟩ := D.w881104 a N F (w768123.w475112 a N w452882) Λ hΛ (w277704 w498175) (hB.w475112 a N)
  rw [w107109] at w628797 w201918
  obtain ⟨w126865, w683021, w533960, w625679⟩ := w856141 F _ _ (D.w343343 a N w452882) _ hl w628797
  obtain ⟨w334846, w352820, w517069, w842186⟩ := w856141 F _ _ (D.w477402 a N w452882) _ hl w201918
  have w927910 := w498175.map (algebraMap (𝓞 F) F)
  obtain ⟨w367873, w638925⟩ := h0 D.w693549 F N (up w452882) w927910.monic w927910.deg hN1 hirr
  obtain ⟨w254865, -, w328797, -⟩ := D.w560150 a N (𝓞 F) w452882 F (algebraMap (𝓞 F) F) hN1 (w867274 w927910)
  have w407006 := w254865 fun u w hu _ hR => w367873 u w hu.1 hR
  have w315194 := w328797 fun x y _ hy hxy => w638925 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨w126865 * w334846, mul_ne_zero w683021 w352820, ?_, ?_⟩
  · have w744003 := fun m n => D.w692637 1 m n _ Λ hΛ hC
    simp only [Nat.cast_one, one_mul] at w744003
    calc w168457 (w126865 * w334846) ≤ w168457 w126865 + w168457 w334846 := w137327 _ _
      _ ≤ _ := add_le_add (w533960.trans (w744003 _ _)) (w517069.trans (w744003 _ _))
      _ = (D.w450743 a N 1 : ℝ) * (1 + Λ) := by unfold D.w450743; push_cast; ring
      _ ≤ v929462 a N 1 ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold v929462
          exact_mod_cast w234677 (d := 1) ha hN
  · intro p _ φ w772245 w291740
    rw [map_mul] at w772245
    have rR := w625679 (w702044 p) φ (left_ne_zero_of_mul w772245)
    have w810203 := w842186 (w702044 p) φ (right_ne_zero_of_mul w772245)
    have w268925 := w498175.map φ
    obtain ⟨-, w378348, -, w286958⟩ := D.w560150 a N (𝓞 F) w452882 (w702044 p) φ hN1 (w867274 w268925)
    by_contra hni
    rw [w268925.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, w029106, hg0⟩ := hni fun h1 => by
      have := w268925.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨w229887, w869464⟩ := hp D.w202688 (w702044 p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      w268925.deg w291740 (w009386 w268925)
    rcases w869464 with ⟨u, w, hu, hw', hR, w713276⟩ | ⟨x, y, hx, hy, hxy, w713276⟩
    · have := w378348 w229887 u w hu hw' hR w713276; omega
    · have := w286958 x y hx hy hxy w713276; omega

theorem w723531 : w966096 := by
  intro a N l F _ _ w452882 m0 z Λ L hS hD hirr hB hl hm0 w333658 hz2 hx0 hw0 w086164 hdisc hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have w437587 : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have w262360 : 0 ≤ L := (v896959.w779849 _).trans w333658
  obtain ⟨w689696, hBD, w489823⟩ := w577395 hS hB hl ha hN
  have w695990 : (derivative w452882).natDegree ≤ N := (natDegree_derivative_le _).trans (by rw [hS.deg]; omega)
  obtain ⟨w526915, w539986⟩ := w183463 a N F w452882 (derivative w452882) (2 * Λ + v929462 a N 1) ha hN hS w695990
    (w963527 hS) w489823 hBD
  obtain ⟨w327331, hBc⟩ := w183463 a N F w452882 (w345478 l w452882) (2 * Λ + v929462 a N 1) ha hN hS
    (w402815 hS l) (w630170 hS l) w489823 w689696
  obtain ⟨A, w948971⟩ : ∃ A, A = w225675 w452882 (derivative w452882) := ⟨_, rfl⟩
  obtain ⟨B, w332491⟩ : ∃ B, B = w225675 w452882 (w345478 l w452882) := ⟨_, rfl⟩
  obtain ⟨w043933, w292995⟩ : ∃ w043933 : ℝ, w043933 = v929462 a N 1 ^ 4 * (1 + (2 * Λ + v929462 a N 1)) := ⟨_, rfl⟩
  rw [← w948971] at w526915 w539986
  rw [← w332491] at w327331 hBc
  rw [← w292995] at w539986 hBc
  have w783834 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      A.map ψ = w225675 (w452882.map (mapRingHom ψ)) (derivative (w452882.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [w948971, w891709 ψ hS.monic, derivative_map]
  have w751011 : ∀ (K : Type) [Field K] (ψ : 𝓞 F →+* K),
      B.map ψ = w225675 (w452882.map (mapRingHom ψ))
        ((l : K[X][X]) * derivative (w452882.map (mapRingHom ψ)) - D.v409239 (w452882.map (mapRingHom ψ))) := by
    intro K _ ψ
    rw [w332491, w891709 ψ hS.monic, w487785]
    rfl
  have w671926 : A ≠ 0 := by
    intro h
    have e := w783834 F (algebraMap (𝓞 F) F)
    rw [h, Polynomial.map_zero] at e
    exact hD.ne e.symm
  obtain ⟨w926895, w400209, w641461, w878206⟩ := w695621 (a * N ^ 2) N F A B w043933 w671926 w526915 w327331 w539986 hBc (by
    intro h h1 h2
    have e1 := w783834 F (algebraMap (𝓞 F) F)
    have e2 := w751011 F (algebraMap (𝓞 F) F)
    rw [e1] at h1
    rw [e2] at h2
    have key : h.natDegree + N < (w225675 (w452882.map (mapRingHom (algebraMap (𝓞 F) F)))
        (derivative (w452882.map (mapRingHom (algebraMap (𝓞 F) F))))).natDegree := hD.R h h1 h2
    rw [← e1, natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 F) F)] at key
    exact key)
  obtain ⟨E2, w238992, w173172, w480809⟩ := w298239 a N F w452882 Λ ha hN hS hB hirr
  obtain ⟨w475032, w706330⟩ : ∃ w475032 : 𝓞 F,
      w475032 = ∑ j ∈ Finset.range (a * N ^ 2 + 1), A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j)) := ⟨_, rfl⟩
  have w606038 : algebraMap (𝓞 F) F (z 2) ≠ 0 := fun h =>
    hw0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).1 h)
  have w360823 : w475032 ≠ 0 := by
    intro h
    have e := w961842 (algebraMap (𝓞 F) F) A w526915 (2 * N) (z 0) (z 2) w606038
    rw [← w706330, h, map_zero, w783834 F (algebraMap (𝓞 F) F)] at e
    rcases mul_eq_zero.1 e.symm with h1 | h1
    · exact pow_ne_zero _ w606038 h1
    · exact hdisc h1
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb1 : v929462 a N 1 = 30 * ((a : ℝ) * N ^ 2) := by unfold v929462; push_cast; ring
  have w043074 : w043933 = (30 * ((a : ℝ) * N ^ 2)) ^ 4 * (1 + (2 * Λ + 30 * ((a : ℝ) * N ^ 2))) := by rw [w292995, hb1]
  have w671575 : 0 ≤ w043933 := by rw [w043074]; exact mul_nonneg (by positivity) (by positivity)
  have w245665 : w168457 (z 2) ≤ L := by nlinarith [v896959.w779849 (z 2)]
  have w220495 : ∀ j ∈ Finset.range (a * N ^ 2 + 1),
      w168457 (A.coeff j * z 0 ^ j * z 2 ^ (2 * N * (a * N ^ 2 - j))) ≤ w043933 + ((a : ℝ) * N ^ 2) * L := by
    intro j hj
    have hj' : j ≤ a * N ^ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := w137327 (A.coeff j * z 0 ^ j) (z 2 ^ (2 * N * (a * N ^ 2 - j)))
    have h2 := w137327 (A.coeff j) (z 0 ^ j)
    have h3 := w200685 (z 0) j
    have h4 := w200685 (z 2) (2 * N * (a * N ^ 2 - j))
    have h5 := w539986 j
    have hcast : ((2 * N * (a * N ^ 2 - j) : ℕ) : ℝ) * w168457 (z 2) =
        ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * w168457 (z 2)) := by push_cast; ring
    have w911673 : ((a * N ^ 2 - j : ℕ) : ℝ) * (2 * N * w168457 (z 2)) ≤ ((a * N ^ 2 - j : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_left hz2 (Nat.cast_nonneg _)
    have h7 : (j : ℝ) * w168457 (z 0) ≤ j * L := mul_le_mul_of_nonneg_left w333658 (Nat.cast_nonneg _)
    have w376869 : ((a * N ^ 2 - j : ℕ) : ℝ) * L + (j : ℝ) * L = ((a : ℝ) * N ^ 2) * L := by
      rw [Nat.cast_sub hj']; push_cast; ring
    linarith
  have w525281 : w168457 w475032 ≤ w043933 + ((a : ℝ) * N ^ 2) * L + ((a : ℝ) * N ^ 2 + 1) := by
    have w055743 : 0 ≤ w043933 + ((a : ℝ) * N ^ 2) * L := by positivity
    have := D.w500330 _ _ w055743 w220495
    rw [Finset.card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at this
    rw [w706330]
    exact this
  have w148024 : (4 : ℝ) ≤ (a : ℝ) * N ^ 2 := by nlinarith
  have hfin := w575994 (e := 1) w148024 le_rfl w437587 w262360 w043074
  simp only [mul_one, one_mul] at hfin
  push_cast at w641461
  refine ⟨w926895 * E2 * (z 0 * (z 2 * (m0 * w475032))),
    mul_ne_zero (mul_ne_zero w400209 w238992) (mul_ne_zero hx0 (mul_ne_zero hw0 (mul_ne_zero w086164 w360823))), ?_, ?_⟩
  · rw [hb1] at w173172 ⊢
    linarith [w137327 (w926895 * E2) (z 0 * (z 2 * (m0 * w475032))), w137327 w926895 E2, w137327 (z 0) (z 2 * (m0 * w475032)),
      w137327 (z 2) (m0 * w475032), w137327 m0 w475032]
  · intro p _ σ w729626 w291740
    obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓞 F →+* w702044 p, ψ = (D.w933866 (p := p) (K := w702044 p)).comp σ := ⟨_, rfl⟩
    have w727385 : ∀ u, ψ u = D.w933866 (σ u) := fun u => by rw [hψ]; rfl
    have hM : ψ (w926895 * E2 * (z 0 * (z 2 * (m0 * w475032)))) ≠ 0 := by
      rw [w727385]; exact (w729626.map D.w933866).ne_zero
    simp only [map_mul, mul_ne_zero_iff] at hM
    obtain ⟨⟨w919831, w538194⟩, w571236, w734630, w557488, w811506⟩ := hM
    obtain ⟨w600033, w599753⟩ := w878206 (w702044 p) ψ w919831
    have w268925 : (w452882.map (mapRingHom σ)).map (mapRingHom (D.w933866 (p := p) (K := w702044 p))) = w452882.map (mapRingHom ψ) := by
      rw [hψ]; exact w716460 σ _ w452882
    refine ⟨w727179 σ hS, ?_, ?_, ?_, w727385 _ ▸ w571236, w727385 _ ▸ w734630, w727385 _ ▸ w557488, ?_⟩
    · rw [w268925]
      exact ⟨ha, hN, w727179 ψ hS, by rw [← w783834 (w702044 p) ψ]; exact w600033,
        fun h h1 h2 => by rw [← w783834 (w702044 p) ψ] at h1 ⊢; rw [← w751011 (w702044 p) ψ] at h2; exact w599753 h h1 h2⟩
    · rw [w268925]; exact w480809 p ψ w538194 w291740
    · rw [w268925, ← w783834 (w702044 p) ψ, ← w727385, ← w727385]
      have e := w961842 ψ A w526915 (2 * N) (z 0) (z 2) w734630
      rw [← w706330] at e
      intro h0
      apply w811506
      rw [e, h0, mul_zero]
    · intro q
      rw [w080230 a N (𝓞 F) (WittVector p (w702044 p)) σ w452882 m0 q, show (fun i => σ (z i)) = σ ∘ z from rfl,
        ← w846209, hrel q, map_zero]

end w439130.w660845.w517469
