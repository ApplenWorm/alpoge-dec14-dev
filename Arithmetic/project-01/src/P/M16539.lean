module
public import P.M96147

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w901816
open NumberField IsDedekindDomain Module

def w109672 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K)
    (h : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : ValuationSubring K where
  toSubring := O.toSubring
  mem_or_inv_mem' := h

section w930170
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem w094742 {c : L} (hc : c ≠ 0) : w.valuation L c = WithZero.exp (-w316878 w c) := by
  unfold w316878
  rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hc)]

theorem v559863 {c : L} (hc : c ≠ 0) : w.valuation L c ≤ 1 ↔ 0 ≤ w316878 w c := by
  rw [w094742 w hc, WithZero.exp_le_one_iff, neg_nonpos]

theorem v331342 {c : L} (hc : c ≠ 0) : w.valuation L c < 1 ↔ 0 < w316878 w c := by
  rw [w094742 w hc, WithZero.exp_lt_one_iff, neg_lt_zero]

theorem w273439 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    w316878 w (x * y) = w316878 w x + w316878 w y := by
  unfold w316878
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem w821658 (x : L) : w316878 w x⁻¹ = -w316878 w x := by
  unfold w316878
  rw [map_inv₀, WithZero.log_inv]

theorem w603117 (x : L) (k : ℤ) : w316878 w (x ^ k) = k * w316878 w x := by
  unfold w316878
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

theorem v830223 : (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem w271583 : 0 < w316878 w (Ideal.absNorm w.asIdeal : L) := by
  have h := (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)
  have h' : w.valuation L (Ideal.absNorm w.asIdeal : L) < 1 := by simpa using h
  exact (v331342 w (v830223 w)).1 h'

end w930170

section w652623
variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

theorem w317394 (h : w886516 w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have key := h c⁻¹
  rw [map_inv₀, v331342 _ (inv_ne_zero hc'), v331342 _ (inv_ne_zero hc),
    w821658, w821658] at key
  rw [v559863 _ hc', v559863 _ hc]
  constructor
  · intro h1; by_contra h2; push_neg at h2; have := key.2 (by omega); omega
  · intro h1; by_contra h2; push_neg at h2; have := key.1 (by omega); omega

theorem w227276 (h : w886516 w w') :
    ∃ e : ℤ, 0 < e ∧ ∀ y : L, y ≠ 0 → w316878 w' (algebraMap L L' y) = e * w316878 w y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have w452736 : π ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hpo : w316878 w π = 1 := by
    unfold w316878
    rw [hπ]
    rfl
  have hπ' : algebraMap L L' π ≠ 0 := (map_ne_zero _).2 w452736
  refine ⟨w316878 w' (algebraMap L L' π), ?_, fun y hy => ?_⟩
  · rw [← v331342 _ hπ', h π, v331342 _ w452736, hpo]
    exact one_pos
  set k := w316878 w y
  set u := y * π ^ (-k) with hu
  have hu0 : u ≠ 0 := mul_ne_zero hy (zpow_ne_zero _ w452736)
  have hpu : w316878 w u = 0 := by
    rw [hu, w273439 _ hy (zpow_ne_zero _ w452736), w603117, hpo]
    ring
  have hu' : algebraMap L L' u ≠ 0 := (map_ne_zero _).2 hu0
  have h1 := (w317394 h u).2 ((v559863 _ hu0).2 hpu.ge)
  have h2 := (w317394 h u⁻¹).2 ((v559863 _ (inv_ne_zero hu0)).2
    (by rw [w821658, hpu]; rfl))
  rw [v559863 _ hu'] at h1
  rw [map_inv₀, v559863 _ (inv_ne_zero hu'), w821658] at h2
  have w003997 : y = u * π ^ k := by
    rw [hu, mul_assoc, ← zpow_add₀ w452736, neg_add_cancel, zpow_zero, mul_one]
  rw [w003997, map_mul, map_zpow₀, w273439 _ hu' (zpow_ne_zero _ hπ'), w603117,
    mul_comm (w316878 w' (algebraMap L L' π)) k]
  omega

end w652623

theorem w890030 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (a : Fin n → Fin n → R) (v : Fin n → M) :
    exteriorPower.ιMulti R n (fun j => ∑ k, a j k • v k) = (Matrix.of a).det • exteriorPower.ιMulti R n v := by
  let e := Pi.basisFun R (Fin n)
  let F := (exteriorPower.ιMulti R n (M := M)).compLinearMap (Fintype.linearCombination R v)
  have hF : F = e.det.smulRight (F e) := by
    refine e.ext_alternating fun u hu => ?_
    let σ := Equiv.ofBijective u (Finite.injective_iff_bijective.1 hu)
    have hσ : (fun i => e (u i)) = e ∘ σ := rfl
    rw [hσ, AlternatingMap.smulRight_apply, F.map_perm, e.det.map_perm, e.det_self]
    simp
  have w826622 : F e = exteriorPower.ιMulti R n v := by
    simp [F, e, Fintype.linearCombination_apply, Pi.single_apply]
  have := congrArg (fun G => G a) hF
  simp only [AlternatingMap.smulRight_apply, Pi.basisFun_det_apply, w826622, e] at this
  rw [← this]
  simp [F, Fintype.linearCombination_apply]

theorem w444226 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (O : Set K)
    (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (T : Fin g → K)
    (w477261 : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
      KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) (y : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K y = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hO y with h | h
  · obtain ⟨a, -, ha⟩ := w477261 y h
    exact ⟨a, ha⟩
  · obtain ⟨a, -, ha⟩ := w477261 _ h
    refine ⟨fun i => -y ^ 2 * a i, ?_⟩
    have hinv := (KaehlerDifferential.D L K).leibniz_inv y⁻¹
    rw [inv_inv] at hinv
    rw [hinv, ha, Finset.smul_sum]
    simp only [smul_smul]

theorem w114710 {L₁ K₁ L₄ w241775 : Type} [Field L₁] [Field K₁] [Field L₄] [Field w241775]
    [Algebra L₁ K₁] [Algebra L₁ L₄] [Algebra L₄ w241775] [Algebra K₁ w241775] [Algebra L₁ w241775]
    [IsScalarTower L₁ K₁ w241775] [IsScalarTower L₁ L₄ w241775] {g : ℕ} (T : Fin g → K₁) (y : K₁) (a : Fin g → K₁)
    (h : KaehlerDifferential.D L₁ K₁ y = ∑ i, a i • KaehlerDifferential.D L₁ K₁ (T i)) :
    KaehlerDifferential.D L₄ w241775 (algebraMap K₁ w241775 y) =
      ∑ i, algebraMap K₁ w241775 (a i) • KaehlerDifferential.D L₄ w241775 (algebraMap K₁ w241775 (T i)) := by
  have := congrArg (KaehlerDifferential.map L₁ L₄ K₁ w241775) h
  rw [KaehlerDifferential.map_D, map_sum] at this
  simp only [map_smul, KaehlerDifferential.map_D] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => (algebraMap_smul w241775 (a i) _).symm

theorem w264944 : w427712 := by
  intro g L K _ _ _ _ m ℓ hfin hle
  classical
  set s := hfin.toFinset
  have hs : ∀ w ∉ s, ℓ w = 0 := fun w hw => by simpa [s] using hw
  rw [finsum_eq_sum ℓ hfin]
  have e₁ : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  set P := ∑ w ∈ s, max (ℓ w) 0
  set Q := ∑ w ∈ s, max (-ℓ w) 0
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have w307765 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hpos : ENNReal.ofReal P ≤ ∑' w, (m.w229363 w).toENNReal := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => le_max_right _ _]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (ENNReal.sum_le_tsum s)
    rw [← e₁, ← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_le_toENNReal (hle w)
  have hneg : ∑' w, (-m.w229363 w).toENNReal ≤ ENNReal.ofReal Q := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => le_max_right _ _]
    calc ∑' w, (-m.w229363 w).toENNReal ≤ ∑' w, ENNReal.ofReal (-ℓ w) := ENNReal.tsum_le_tsum fun w => by
          rw [← EReal.real_coe_toENNReal, EReal.coe_neg]
          exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hle w))
      _ = ∑ w ∈ s, ENNReal.ofReal (-ℓ w) := tsum_eq_sum fun w hw => by
          rw [hs w hw, neg_zero, ENNReal.ofReal_zero]
      _ = _ := Finset.sum_congr rfl fun w _ => e₁ _
  unfold w219925.w548492
  calc ((∑ w ∈ s, ℓ w : ℝ) : EReal) = (ENNReal.ofReal P : EReal) - (ENNReal.ofReal Q : EReal) := by
        rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hP0, max_eq_left w307765,
          ← EReal.coe_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun w _ => (max_zero_sub_max_neg_zero_eq_self (ℓ w)).symm)
    _ ≤ _ := EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hpos)
        (EReal.coe_ennreal_le_coe_ennreal_iff.2 hneg)

end w439130.w611278.w681870.w901816
