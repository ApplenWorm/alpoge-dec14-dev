module
public import P.M93393
public import P.M62184

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162
open MvPolynomial w439130.w966260.Core w439130.w966260.v534810

namespace w001593

theorem w019039 {γ ι S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (c : γ → ℤ) (x : ι → S)
    (F : MvPolynomial (γ ⊕ ι) ℤ) : φ (w294026 c x F) = w294026 c (fun i => φ (x i)) F := by
  simp only [w294026, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem w836545 {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    w294026 c (fun i => (t i : K)) F = ((w294026 c t F : ℚ) : K) := by
  have h := w019039 (Rat.castHom K) c t F
  simp only [Rat.coe_castHom] at h
  exact h.symm

theorem w745390 {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (y : K) :
    w634623 c (fun i => (t i : K)) y P = (P.map (w294026 c t)).eval₂ (Rat.castHom K) y := by
  rw [w634623, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => by simp only [RingHom.comp_apply, Rat.coe_castHom]; exact w836545 c t F

theorem w453301 {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℝ) {V : ℝ} (hV : 1 ≤ V) (hx : ∀ i, |x i| ≤ V)
    {g : ℕ} (hg : F.totalDegree ≤ g) :
    |eval₂ (Int.castRingHom ℝ) x F| ≤ (∑ a ∈ F.support, ((F.coeff a).natAbs : ℝ)) * V ^ g := by
  rw [MvPolynomial.eval₂_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, Finset.abs_prod]
  have h1 : |(Int.castRingHom ℝ) (F.coeff a)| = ((F.coeff a).natAbs : ℝ) := by
    simp only [eq_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  calc ∏ i ∈ a.support, |x i ^ a i| ≤ ∏ i ∈ a.support, V ^ a i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = V ^ ∑ i ∈ a.support, a i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ V ^ g := pow_le_pow_right₀ hV hle

theorem w921721 {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℚ) (d : ℕ)
    (hx : ∀ i, ∃ z : ℤ, (d : ℚ) * x i = z) {g : ℕ} (hg : F.totalDegree ≤ g) :
    ∃ z : ℤ, (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F = z := by
  suffices h : (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F ∈ (Int.castRingHom ℚ).range by
    obtain ⟨z, hz⟩ := RingHom.mem_range.1 h
    exact ⟨z, by rw [← hz]; simp⟩
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Subring.sum_mem _ fun a ha => ?_
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  have key : (d : ℚ) ^ g * ((Int.castRingHom ℚ) (F.coeff a) * ∏ i ∈ a.support, x i ^ a i) =
      (F.coeff a : ℚ) * (d : ℚ) ^ (g - ∑ i ∈ a.support, a i) * ∏ i ∈ a.support, ((d : ℚ) * x i) ^ a i := by
    rw [Finset.prod_congr rfl fun i _ => mul_pow (d : ℚ) (x i) (a i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
    simp only [eq_intCast]
    ring
  rw [key]
  refine Subring.mul_mem _ (Subring.mul_mem _ (RingHom.mem_range.2 ⟨F.coeff a, by simp⟩)
    (Subring.pow_mem _ (RingHom.mem_range.2 ⟨(d : ℤ), by simp⟩) _)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  obtain ⟨z, hz⟩ := hx i
  exact RingHom.mem_range.2 ⟨z, by simp [hz]⟩

theorem w898443 {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) (hP : P.Monic) (D : ℕ)
    (hD : ∀ j < P.natDegree, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (w370961 : P.eval₂ (Rat.castHom L) ϑ = 0) : IsIntegral ℤ ((D : L) * ϑ) := by
  have hlift : Polynomial.scaleRoots P (D : ℚ) ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy j P.natDegree with hj | hj | hj
    · obtain ⟨z, hz⟩ := hD j hj
      obtain ⟨m, hm⟩ : ∃ m, P.natDegree - j = m + 1 := ⟨P.natDegree - j - 1, by omega⟩
      refine ⟨z * (D : ℤ) ^ m, ?_⟩
      rw [hm, pow_succ]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [← hz]
      ring
    · subst hj
      rw [Polynomial.coeff_natDegree, hP.leadingCoeff]
      exact ⟨1, by simp⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      exact ⟨0, by simp⟩
  obtain ⟨Q, hQ, -, w544475⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift ((Polynomial.monic_scaleRoots_iff _).2 hP)
  refine ⟨Q, w544475, ?_⟩
  have h1 : algebraMap ℤ L = (Rat.castHom L).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
  rw [h1, ← Polynomial.eval₂_map, hQ]
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := P) (Rat.castHom L) ϑ (D : ℚ)
  rw [w370961, mul_zero] at h2
  have h3 : (Rat.castHom L) (D : ℚ) = (D : L) := by simp
  rwa [h3] at h2

theorem w995054 {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) {b : ℕ}
    (hP : P.natDegree ≤ b) (D : ℕ) (hc : ∀ j, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (w370961 : IsIntegral ℤ ((D : L) * ϑ)) : IsIntegral ℤ ((D : L) ^ (b + 1) * P.eval₂ (Rat.castHom L) ϑ) := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  have w246939 : j ≤ b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hP
  obtain ⟨z, hz⟩ := hc j
  have hz' : (D : L) * (P.coeff j : L) = (z : L) := by
    have := congrArg (fun q : ℚ => (q : L)) hz
    push_cast at this
    exact this
  have key : (D : L) ^ (b + 1) * ((Rat.castHom L) (P.coeff j) * ϑ ^ j) =
      (z : L) * (D : L) ^ (b - j) * ((D : L) * ϑ) ^ j := by
    rw [← hz', mul_pow]
    conv_lhs => rw [show b + 1 = 1 + (b - j) + j by omega, pow_add, pow_add]
    simp only [Rat.coe_castHom]
    ring
  rw [key]
  have hzI : IsIntegral ℤ (z : L) := by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L z))
  have w468990 : IsIntegral ℤ (D : L) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (D : ℤ)))
  exact (hzI.mul (w468990.pow _)).mul (w370961.pow _)

theorem w521418 (P : Polynomial ℚ) (hP : P.Monic) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j < P.natDegree, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ) (hθ : P.eval₂ (Rat.castHom ℂ) θ = 0) :
    ‖θ‖ ≤ M + 1 := by
  have hQ : (P.map (Rat.castHom ℂ)).Monic := hP.map _
  have w432456 : (P.map (Rat.castHom ℂ)).IsRoot θ := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hθ
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hQ.ne_zero w432456
  have hsup : (Finset.range (P.map (Rat.castHom ℂ)).natDegree).sup (fun j => ‖(P.map (Rat.castHom ℂ)).coeff j‖₊) ≤
      M.toNNReal := by
    refine Finset.sup_le fun j hj => ?_
    rw [hP.natDegree_map, Finset.mem_range] at hj
    rw [Real.le_toNNReal_iff_coe_le hM, coe_nnnorm, Polynomial.coeff_map, Rat.coe_castHom, Complex.norm_ratCast]
    exact hc j hj
  have hb : Polynomial.cauchyBound (P.map (Rat.castHom ℂ)) ≤ M.toNNReal + 1 := by
    unfold Polynomial.cauchyBound
    rw [hQ.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add hsup le_rfl
  have h2 := NNReal.coe_lt_coe.2 (h.trans_le hb)
  push_cast [Real.coe_toNNReal _ hM] at h2
  exact h2.le

theorem w324537 (P : Polynomial ℚ) {M R : ℝ} (hR : 1 ≤ R) (hc : ∀ j, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ)
    (hθ : ‖θ‖ ≤ R) : ‖P.eval₂ (Rat.castHom ℂ) θ‖ ≤ (P.natDegree + 1) * (M * R ^ P.natDegree) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have w220495 : ∀ i ∈ Finset.range (P.natDegree + 1),
      ‖(Rat.castHom ℂ) (P.coeff i) * θ ^ i‖ ≤ M * R ^ P.natDegree := by
    intro i hi
    rw [norm_mul, norm_pow, Rat.coe_castHom, Complex.norm_ratCast]
    have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact mul_le_mul (hc i) ((pow_le_pow_left₀ (norm_nonneg _) hθ i).trans (pow_le_pow_right₀ hR hi'))
      (by positivity) ((abs_nonneg _).trans (hc i))
  refine (Finset.sum_le_sum w220495).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem w188585 {x : ℤ} {J : ℝ} (h : v023688 x ≤ J) : |(x : ℝ)| ≤ Real.exp J := by
  simp only [v023688] at h
  have hpos : (0 : ℝ) < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).1 h)

theorem w556523 {q : ℚ} {B : ℝ} (h : Height.logHeight₁ q ≤ B) :
    |(q : ℝ)| ≤ Real.exp B ∧ (q.den : ℝ) ≤ Real.exp B := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le q.den_pos (le_max_right _ _))
  have hmax := (Real.log_le_iff_le_exp hpos).1 h
  rw [Nat.cast_max, max_le_iff] at hmax
  refine ⟨le_trans ?_ hmax.1, hmax.2⟩
  rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (Nat.one_le_cast.2 q.den_pos)

end w001593

open w001593

def w269308 (b : ℕ) : ℕ :=
  (b * b * b + (b + b * b) + b * b * b * b) + (b + ((b + b * b) + (b + b * b + 1) * b) + b * b * b)

theorem w186197 {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) {k b : ℕ} (hk : 0 < k) (w777486 : k ≤ b)
    (w718680 : s ≤ b) (hdl : v992012 b 𝓜.dl) (hW : w596923 b 𝓜.W) (w298783 : ∀ f, w596923 b (𝓜.el f))
    {J : ℝ} {κ : γ → ℤ} {t : Fin s → ℚ} {L : Type} [Field L] [NumberField L] {ϑ : L} (w513829 : 1 ≤ J)
    (hκ : ∀ g, v023688 (κ g) ≤ J) (ht : ∀ i, Height.logHeight₁ (t i) ≤ k * J) (w487927 : w294026 κ t 𝓜.dl ≠ 0)
    (w370961 : w634623 κ (fun i => (t i : L)) ϑ 𝓜.W = 0) :
    ∃ v : ℤ, v ≠ 0 ∧ v023688 v ≤ w269308 b * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (w269308 b * J) := by
  have w238992 : 2 ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
  have w400209 : 1 ≤ Real.exp J := by linarith
  have w533077 : ∀ g, |((κ g : ℤ) : ℝ)| ≤ Real.exp J ^ b := fun g =>
    (w188585 (hκ g)).trans (le_self_pow₀ w400209 (by omega))
  have w802162 : ∀ i, |((t i : ℚ) : ℝ)| ≤ Real.exp J ^ b ∧ ((t i).den : ℝ) ≤ Real.exp J ^ k := by
    intro i
    have h := w556523 (ht i)
    rw [Real.exp_nat_mul] at h
    exact ⟨h.1.trans (pow_le_pow_right₀ w400209 w777486), h.2⟩
  have hx : ∀ v, |Sum.elim (fun g => ((κ g : ℤ) : ℝ)) (fun i => ((t i : ℚ) : ℝ)) v| ≤ Real.exp J ^ b := by
    rintro (g | i)
    · exact w533077 g
    · exact (w802162 i).1
  have w700477 : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, v992012 b F →
      |((w294026 κ t F : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := by
    intro F hF
    rw [← w836545]
    simp only [w294026, coe_eval₂Hom]
    refine (w453301 F _ (one_le_pow₀ w400209) hx hF.1).trans ?_
    rw [pow_add, ← pow_mul]
    gcongr
    have h2 : ((∑ a ∈ F.support, (F.coeff a).natAbs : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 hF.2
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) w238992 b)
  set w982008 : ℕ := ∏ i, (t i).den with w333809
  have w098522 : w982008 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (t i).den_nz
  have w070265 : (w982008 : ℝ) ≤ Real.exp J ^ (b * b) := by
    rw [w333809, Nat.cast_prod]
    calc ∏ i, ((t i).den : ℝ) ≤ ∏ _i : Fin s, Real.exp J ^ k :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (w802162 i).2
      _ = Real.exp J ^ (k * s) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ Real.exp J ^ (b * b) := pow_le_pow_right₀ w400209 (Nat.mul_le_mul w777486 w718680)
  have hxq : ∀ v, ∃ z : ℤ, (w982008 : ℚ) * Sum.elim (fun g => ((κ g : ℤ) : ℚ)) t v = z := by
    rintro (g | i)
    · exact ⟨w982008 * κ g, by push_cast; rfl⟩
    · obtain ⟨r, hr⟩ : (t i).den ∣ w982008 := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨r * (t i).num, ?_⟩
      simp only [Sum.elim_inr]
      rw [hr]
      push_cast
      rw [← Rat.mul_den_eq_num (t i)]
      ring
  have w843856 : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, F.totalDegree ≤ b →
      ∃ z : ℤ, ((w982008 ^ b : ℕ) : ℚ) * w294026 κ t F = z := by
    intro F hF
    obtain ⟨z, hz⟩ := w921721 F _ w982008 hxq hF
    exact ⟨z, by push_cast; simpa [w294026] using hz⟩
  have hD : ((w982008 ^ b : ℕ) : ℝ) ≤ Real.exp J ^ (b * b * b) := by
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) w070265 b
  obtain ⟨z, hz⟩ := w843856 𝓜.dl hdl.1
  have w333658 : z ≠ 0 := by
    rintro rfl
    have hD0 : ((w982008 ^ b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ w098522)
    exact mul_ne_zero hD0 w487927 (by simpa using hz)
  have w484762 : (z : ℝ) = ((w982008 ^ b : ℕ) : ℝ) * ((w294026 κ t 𝓜.dl : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this ⊢
    linarith
  have w922698 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs w333658
  have hzb : |(z : ℝ)| ≤ Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b) := by
    rw [w484762, abs_mul, Nat.abs_cast]
    exact mul_le_mul hD (w700477 _ hdl) (abs_nonneg _) (by positivity)
  have w384754 : (𝓜.W.map (w294026 κ t)).Monic := 𝓜.monic.1.map _
  have w208193 : (𝓜.W.map (w294026 κ t)).eval₂ (Rat.castHom L) ϑ = 0 := by rw [← w745390]; exact w370961
  have w639332 : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), w596923 b P → ∀ j,
      |(((P.map (w294026 κ t)).coeff j : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact w700477 _ (hP.2 j)
  have w338768 : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), w596923 b P → ∀ j,
      ∃ z : ℤ, ((w982008 ^ b : ℕ) : ℚ) * (P.map (w294026 κ t)).coeff j = z := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact w843856 _ (hP.2 j).1
  have w458613 : IsIntegral ℤ (((w982008 ^ b : ℕ) : L) * ϑ) :=
    w898443 _ w384754 _ (fun j _ => w338768 _ hW j) ϑ w208193
  have w790177 : ((w294026 κ t 𝓜.dl : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 w487927
  have w107972 : ∀ a, 𝓜.val κ t ϑ a =
      ((𝓜.el a).map (w294026 κ t)).eval₂ (Rat.castHom L) ϑ / ((w294026 κ t 𝓜.dl : ℚ) : L) := fun a => by
    simp only [v827334.val]
    rw [w745390, w836545]
  set v : ℤ := z * ((w982008 ^ b : ℕ) : ℤ) ^ b with w895335
  have w961853 : v ≠ 0 := mul_ne_zero w333658 (pow_ne_zero _ (by exact_mod_cast pow_ne_zero _ w098522))
  have hvb : |(v : ℝ)| ≤ Real.exp J ^ w269308 b := by
    rw [w895335]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (w982008 : ℝ) ^ b)]
    have hD' : ((w982008 : ℝ) ^ b) ≤ Real.exp J ^ (b * b * b) := by exact_mod_cast hD
    calc |(z : ℝ)| * ((w982008 : ℝ) ^ b) ^ b ≤
          (Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b)) * (Real.exp J ^ (b * b * b)) ^ b := by
          gcongr
      _ = Real.exp J ^ (b * b * b + (b + b * b) + b * b * b * b) := by ring
      _ ≤ Real.exp J ^ w269308 b := pow_le_pow_right₀ w400209 (by unfold w269308; exact Nat.le_add_right _ _)
  refine ⟨v, w961853, ?_, fun a => ⟨?_, fun τ => ?_⟩⟩
  ·
    simp only [v023688]
    have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs w961853
    rw [max_eq_right h1]
    calc Real.log |(v : ℝ)| ≤ Real.log (Real.exp J ^ w269308 b) := Real.log_le_log (by linarith) hvb
      _ = w269308 b * J := by rw [Real.log_pow, Real.log_exp]
  ·
    have heq : (v : L) * 𝓜.val κ t ϑ a =
        ((w982008 ^ b : ℕ) : L) ^ (b + 1) * ((𝓜.el a).map (w294026 κ t)).eval₂ (Rat.castHom L) ϑ := by
      have w811480 : (z : L) = ((w982008 ^ b : ℕ) : L) * ((w294026 κ t 𝓜.dl : ℚ) : L) := by
        have := congrArg (fun q : ℚ => (q : L)) hz
        push_cast at this ⊢
        exact this.symm
      rw [w107972, w895335]
      push_cast
      push_cast at w811480
      rw [w811480]
      field_simp
      ring
    rw [heq]
    exact w995054 _ ((Polynomial.natDegree_map_le).trans (w298783 a).1) _ (w338768 _ (w298783 a)) ϑ w458613
  ·
    have hτ : τ.comp (Rat.castHom L) = Rat.castHom ℂ := RingHom.ext_rat _ _
    have hθ : (𝓜.W.map (w294026 κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ) = 0 := by
      have := congrArg τ w208193
      rw [Polynomial.hom_eval₂, map_zero, hτ] at this
      exact this
    have hM : (0 : ℝ) ≤ Real.exp J ^ (b + b * b) := by positivity
    have hM1 : (1 : ℝ) ≤ Real.exp J ^ (b + b * b) := one_le_pow₀ w400209
    have w511358 := w521418 _ w384754 hM (fun j _ => w639332 _ hW j) (τ ϑ) hθ
    have hR : Real.exp J ^ (b + b * b) + 1 ≤ Real.exp J ^ (b + b * b + 1) := by
      rw [pow_succ]
      nlinarith
    have w795580 : ((𝓜.el a).map (w294026 κ t)).natDegree ≤ b := (Polynomial.natDegree_map_le).trans (w298783 a).1
    have w195222 := w324537 ((𝓜.el a).map (w294026 κ t)) (by linarith) (w639332 _ (w298783 a)) (τ ϑ) w511358
    have hb1 : ((b : ℝ) + 1) ≤ Real.exp J ^ b := by
      have h2b : ((b + 1 : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self
      push_cast at h2b
      exact h2b.trans (pow_le_pow_left₀ (by norm_num) w238992 b)
    set w497977 : ℝ := Real.exp J ^ b * (Real.exp J ^ (b + b * b) * (Real.exp J ^ (b + b * b + 1)) ^ b) with w505258
    have hPb : ‖((𝓜.el a).map (w294026 κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ w497977 := by
      refine w195222.trans ?_
      have w110546 : (((𝓜.el a).map (w294026 κ t)).natDegree : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (((𝓜.el a).map (w294026 κ t)).natDegree : ℝ) ≤ b := by exact_mod_cast w795580
        linarith
      have w467552 : (Real.exp J ^ (b + b * b) + 1) ^ ((𝓜.el a).map (w294026 κ t)).natDegree ≤
          (Real.exp J ^ (b + b * b + 1)) ^ b :=
        (pow_le_pow_right₀ (by linarith) w795580).trans (pow_le_pow_left₀ (by positivity) hR b)
      rw [w505258]
      gcongr
      exact w110546.trans hb1
    have w399202 : ‖(((w294026 κ t 𝓜.dl : ℚ) : ℂ))‖ = |((w294026 κ t 𝓜.dl : ℚ) : ℝ)| := Complex.norm_ratCast _
    have w925871 : 0 < |((w294026 κ t 𝓜.dl : ℚ) : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 w487927)
    have w064332 : |(z : ℝ)| = ((w982008 ^ b : ℕ) : ℝ) * |((w294026 κ t 𝓜.dl : ℚ) : ℝ)| := by
      rw [w484762, abs_mul, Nat.abs_cast]
    rw [w107972, map_div₀, Polynomial.hom_eval₂, hτ, map_ratCast, norm_div, w399202, div_le_iff₀ w925871,
      Real.exp_nat_mul]
    have w772296 : 0 ≤ w497977 := by positivity
    calc ‖((𝓜.el a).map (w294026 κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ w497977 := hPb
      _ ≤ w497977 * |(z : ℝ)| := le_mul_of_one_le_right w772296 w922698
      _ = (w497977 * ((w982008 ^ b : ℕ) : ℝ)) * |((w294026 κ t 𝓜.dl : ℚ) : ℝ)| := by rw [w064332]; ring
      _ ≤ Real.exp J ^ w269308 b * |((w294026 κ t 𝓜.dl : ℚ) : ℝ)| := by
        gcongr
        calc w497977 * ((w982008 ^ b : ℕ) : ℝ) ≤ w497977 * Real.exp J ^ (b * b * b) := by gcongr
          _ = Real.exp J ^ (b + ((b + b * b) + (b + b * b + 1) * b) + b * b                * b) := by rw [w505258]; ring
          _ ≤ Real.exp J ^ w269308 b := pow_le_pow_right₀ w400209 (by unfold               w269308; exact Nat.le_add_left _ _)

theorem w358695 : w874400 := by
  intro γ Φ B _ _ s 𝓜 k hk
  obtain ⟨b, hsk, hdl, hW, w298783⟩ := ((Filter.eventually_ge_atTop (s + k)).and ((w692499 𝓜.dl).and
    ((w562374 𝓜.W).and (Filter.eventually_all.2 fun f => w562374 (𝓜.el f))))).exists
  refine ⟨w269308 b, 1, fun J κ t L _ _ ϑ w513829 hκ _ ht w487927 w370961 => ?_⟩
  exact w186197 𝓜 hk (by omega) (by omega) hdl hW w298783 (by exact_mod_cast w513829) hκ ht w487927 w370961

end w439130.w966260.w738162
