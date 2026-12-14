module
public import P.M26888
public import P.M09036
public import P.M16074
public import P.M89979
public import P.M65355
public import P.M19109

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace w883580.Field.v690086.w993584.w220813
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

theorem w901780 {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (h : n ≤ n') : w849085 n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (le_trans h hm)⟩

theorem w489256 (g : w566519) (s : Finset ℕ) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.w158275 i) :
    ∑ j ∈ s, (g.w158275 j).indicator (1 : ℝ → ℝ≥0) μ = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj =>
      Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.w638674 hj) h' hμ) _]
    simp [hi, Set.indicator_of_mem hμ]
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem
      (fun h' => Set.disjoint_left.mp (g.w638674 (by rintro rfl; exact hi hj)) h' hμ) _

theorem w126136 (g : w566519) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.w616240 (g.w771401 i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold w566519.w771401
    split_ifs
    · rw [w489256 g _ hμ, w489256 g _ hμ']
    · rfl
  · unfold w566519.w771401
    split_ifs
    · refine Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hμ j ?_) _
      exact lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 h
    · rfl

theorem w290242 {t a : ℝ} (ht : 1 ≤ t) {m k : ℕ} (h : a ≤ t ^ k) :
    a * (t ^ (m + k))⁻¹ ≤ (t ^ m)⁻¹ := by
  have w256465 : 0 < t ^ k := pow_pos (by linarith) _
  have htm : 0 < t ^ m := pow_pos (by linarith) _
  rw [pow_add, mul_inv, ← mul_assoc, mul_comm a, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.mpr htm.le)
    (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ h w256465.le)

theorem w018836 {x T : ℝ} (hT : 1 ≤ T) (h : x ^ 10 ≤ T) : x ≤ T ∧ x ^ 2 ≤ T := by
  constructor
  · by_cases hx : x ≤ 1
    · linarith
    · exact le_trans (le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)) h
  · by_cases hx : x ^ 2 ≤ 1
    · linarith
    · have : x ^ 2 ≤ (x ^ 2) ^ 5 := le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)
      calc x ^ 2 ≤ (x ^ 2) ^ 5 := this
        _ = x ^ 10 := by ring
        _ ≤ T := h

end w883580.Field.v690086.w993584.w220813

namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w536798 (hH : w416668 L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ w753192 : ℕ, c₂ ≤ w753192 ∧ ∀ cF : ℕ, w753192 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ sc₂ : w816080, w960510 w sc sc₂ g c₂ cF →
      ∀ p ∈ Ps, ∃ K : w446630 w c₂ cF sc₂ (w477810 g sc.T) sc.T σ p κ,
        K.iA = iA ∧ K.Γ = w263051 (w147085 p) (w685664 g sc.T) ∧
          K.w702867 (w115894 (Ps := Ps) g sc.T sc.n q) (w652656 g σ sc.n iA w563421 S) := by
  obtain ⟨cH, w702812, w513829⟩ := w569795 hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨c₁, hc₁⟩ := w513829 cF hcF
  obtain ⟨c₃, hc₃⟩ := w220813.w569182 (L := L) cF
  refine ⟨max c₁ c₃, fun c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s h sc₂ hI p hp => ?_⟩
  obtain ⟨sc₁, ⟨w563930, w709795, w443357, w750563⟩, w952356, w142746, w310858, w037510, w596979, w423672, w208410, w365556⟩ :=
    hc₁ c (le_of_max_le_left hc) w sc sc₂ g h.w654594 h.eta hI
  have w910240 := hc₃ c (le_of_max_le_right hc) w sc g σ κ iA w563421 S q X V Ps s h fun α => (J α 1).w221366
  obtain ⟨⟨w137392, h2n, w550375, w194575, w791868⟩, w032940, ⟨w501310, w558229, w883918⟩, w119071, w346027, w080981⟩ := hI
  obtain ⟨w613992, w527216, w513159, -⟩ := h.w473136 p hp
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w421401 : sc.T ≤ sc₂.T := by rw [w791868]; exact le_self_pow₀ w857782 (by norm_num)
  have w038255 : (1 : ℝ) ≤ sc₂.T := le_trans w857782 w421401
  have w284934 : (100 : ℝ) ≤ sc₂.T := le_trans hT w421401
  have w491383 : Real.exp (g.K * g.η) ≤ sc.T := h.w654594.2.1.2.1
  have w971392 : sc.T ^ c ≤ g.β := h.w654594.2.1.2.2.1
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w971392
  have w881279 : w.w809109 ^ 10 ≤ sc.T := h.w654594.2.2.2
  obtain ⟨w798550, w078799⟩ := w220813.w018836 w857782 w881279
  have hP2 : 2 ≤ w147085 p := (p.1.P).2.two_le
  have hP1 : (1 : ℝ) ≤ (w147085 p : ℝ) := by exact_mod_cast le_trans (by norm_num) hP2
  have w811978 : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have w110546 : 1 ≤ Fintype.card w.D := by rw [w811978]; exact Module.finrank_pos
  have w790002 : (w147085 p : ℝ) ≤ sc.T :=
    le_trans (le_self_pow₀ hP1 (by omega)) w513159
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have w682118 : (Fintype.card w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card w.D)).le
    refine le_trans w682118 (le_trans ?_ w513159)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
  have w900837 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← w811978]; exact w958299
  have w544534 : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  set Q := w998438 p with hQ
  have w146387 : 1 ≤ Q := one_le_pow₀ hP1
  have w869645 : Q ≤ sc.T := by
    refine le_trans (pow_le_pow_right₀ hP1 ?_) w513159
    have := (w219854 p).2.2
    rw [← w811978] at this
    exact le_trans (Nat.sub_le _ _) this
  have htop : ∀ α, w054848 (w477810 g sc.T) (iA α) Q ≤ (w477810 g sc.T).K := by
    intro α
    have w838541 : iA α ≤ g.K := le_trans (h.tiles α).1 (h.tiles α).2
    have hfl : ⌊Real.log Q / g.η⌋₊ ≤ ⌈Real.log sc.T / g.η⌉₊ :=
      le_trans (Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) w869645) g.w890138.le)) (Nat.floor_le_ceil _)
    show iA α + ⌊Real.log Q / g.η⌋₊ - 1 ≤ g.K + ⌈Real.log sc.T / g.η⌉₊
    omega
  have w532384 : ∀ α, w849085 sc.n (w564402 (w477810 g sc.T) (iA α) Q) := fun α =>
    w220813.w901780 (w962778 (w477810 g sc.T) (iA α) w146387).2.1 sc.w098468
  have w648676 : ∀ α, (w477810 g sc.T).w616240 (w564402 (w477810 g sc.T) (iA α) Q) := fun α =>
    w220813.w126136 _ (htop α)
  have w399561 : ∀ α, ∀ m μ, w564402 (w477810 g sc.T) (iA α) Q m μ ≤ 1 := fun α =>
    (w962778 (w477810 g sc.T) (iA α) w146387).2.2.1
  have w407964 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le w195375 w038255
  have hadm : ∀ N : ℕ, sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ N →
      sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N := by
    intro N hN
    rw [w750563, w709795, w952356, Real.rpow_natCast] at hN
    rcases le_or_gt 0 (sc.Y ^ sc.n) with w597482 | w597482
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w407964 (by omega)) w597482) hN
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg w597482.le (pow_nonneg (by linarith) _))
        (Nat.cast_nonneg _)
  let U : w.w613840 sc₁ σ κ (fun α => w564402 (w477810 g sc.T) (iA α) Q) g.β cF :=
    { w277285 := fun α N _ hN w463900 => Classical.choose
        (w365556 σ (w564402 (w477810 g sc.T) (iA α) Q) N (w532384 α) (w648676 α) (w399561 α) (hadm N hN)
          (by rw [← w952356]; exact w463900)) }
  have he₂ : sc₂.e ≤ 1 / 100 := by
    rw [w032940, one_div]
    exact inv_anti₀ (by norm_num) (le_trans w284934 (le_self_pow₀ w038255 (by omega)))
  have w370146 : 0 ≤ sc₂.e := sc₂.w126749.le
  have w336326 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have he : 3600 * (Fintype.card κ : ℝ) * sc₁.e ≤ sc₂.e := by
    rw [w310858, w032940]
    refine w220813.w290242 w038255 ?_
    calc 3600 * (Fintype.card κ : ℝ) ≤ sc₂.T ^ 2 * sc₂.T := by
          have w859713 : (3600 : ℝ) ≤ sc₂.T ^ 2 :=
            le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w284934 2)
          exact mul_le_mul w859713 (le_trans w544534 w421401) w336326 (pow_nonneg (by linarith) 2)
      _ = sc₂.T ^ 3 := by ring
      _ ≤ sc₂.T ^ 10 := pow_le_pow_right₀ w038255 (by norm_num)
  have hε : (Fintype.card κ : ℝ) * sc₁.e + sc₂.e / 2 ≤ 1 / 10 := by
    have w537649 : 0 ≤ sc₁.e := sc₁.w126749.le
    have : 0 ≤ (Fintype.card κ : ℝ) * sc₁.e := mul_nonneg w336326 w537649
    linarith
  have hG : (50 * w.w809109 * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2 * sc₁.G ≤ sc₂.G := by
    have w736210 : 0 ≤ sc₁.G := by linarith [sc₁.w935568, sc₁.w487912]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ w736210) w423672
    have hc : 2500 * w.w809109 ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc₂.T := by
      calc 2500 * w.w809109 ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 2 * sc.T * sc.T ^ 4 := by
            have w944431 : (2500 : ℝ) ≤ sc.T ^ 2 :=
              le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
            have e1 : 2500 * w.w809109 ^ 2 ≤ sc.T ^ 2 * sc.T :=
              mul_le_mul w944431 w078799 (sq_nonneg _) (pow_nonneg w404670.le 2)
            have e2 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 4 := pow_le_pow_left₀ w336326 w544534 4
            exact mul_le_mul e1 e2 (pow_nonneg w336326 4) (mul_nonneg (pow_nonneg w404670.le 2) w404670.le)
        _ = sc.T ^ 7 := by ring
        _ ≤ sc.T ^ 30 := pow_le_pow_right₀ w857782 (by norm_num)
        _ = sc₂.T := w791868.symm
    calc (50 * w.w809109 * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2
        = (2500 * w.w809109 ^ 2 * (Fintype.card κ : ℝ) ^ 4) * sc₂.T ^ 2 := by ring
      _ ≤ sc₂.T * sc₂.T ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = sc₂.T ^ 3 := by ring
  have ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₁.e * sc₁.T ^ 2 ≤ (sc₂.T ^ 5)⁻¹ := by
    rw [w310858, w952356, show c₂ + 10 = 5 + (c₂ + 5) by omega]
    have w736210 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T ^ (c₂ + 5) := by
      calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T * sc₂.T ^ 2 * sc₂.T ^ 2 := by
            have w846707 : (0 : ℝ) ≤ sc₂.T := by linarith
            have w850987 : (1000 : ℝ) ≤ sc₂.T :=
              le_trans (by norm_num) (le_trans (pow_le_pow_left₀ (by norm_num) hT 2)
                (by rw [w791868]; exact pow_le_pow_right₀ w857782 (by norm_num)))
            have e1 : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 ≤ sc₂.T * sc₂.T ^ 2 :=
              mul_le_mul w850987 (pow_le_pow_left₀ w736210 (le_trans w900837 w421401) 2) (pow_nonneg w736210 2) w846707
            exact mul_le_mul e1 le_rfl (pow_nonneg w846707 2) (mul_nonneg w846707 (pow_nonneg w846707 2))
        _ = sc₂.T ^ 5 := by ring
        _ ≤ sc₂.T ^ (c₂ + 5) := pow_le_pow_right₀ w038255 (by omega)
    calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ * sc₂.T ^ 2
        = (1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2) * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ := by ring
      _ ≤ (sc₂.T ^ 5)⁻¹ := w220813.w290242 w038255 this
  have w926297 : U.w767388 sc₂ (sc₂.T ^ 5)⁻¹ := by
    refine w178017.w613840.v392561 w U (w178017.w183439.w131364 (w := w) w080981.2.2.1) ?_ (w563930.trans w137392.symm)
      (w709795.trans h2n.symm) w142746 (w750563.trans w194575.symm) (le_of_eq w952356.symm) ?_ hε he w208410 ?_ hG
      (inv_le_one_of_one_le₀ (one_le_pow₀ w038255)) ho
    · rw [w952356]; exact le_trans w798550 w421401
    · intro α; rw [h2n]; exact w532384 α
    · exact le_trans (le_trans w544534 w421401) (le_trans (by linarith) (Real.add_one_le_exp _))
  have hx1 : 1 < w685664 g sc.T := by
    unfold w685664
    have w715732 := mul_le_mul w195375 hT (by norm_num) g.w751549.le
    have : (1 : ℝ) < g.β * sc.T := by linarith
    exact one_lt_pow₀ this (by norm_num)
  obtain ⟨w933606, w502503, -⟩ := w933451 hP2 hx1
  have w487440 : (w147085 p : ℝ) ≤ g.β * sc.T := le_trans w790002 (le_mul_of_one_le_left w404670.le w195375)
  have w108463 : c₂ ≤ cF := by omega
  have w985724 : sc.T⁻¹ ≤ (w477810 g sc.T).η := h.eta
  have w998374 : (sc₂.n : ℝ) * Real.log sc₂.Y ≤ sc.T := by rw [h2n, w194575]; exact sc.w746105
  have w030479 : ∀ α, (w477810 g sc.T).β * Real.exp (iA α * (w477810 g sc.T).η) ≤
      (w477810 g sc.T).β * sc.T := fun α =>
    mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_trans (h.tiles α).1 (h.tiles α).2) g.w890138.le)) w491383) g.w751549.le
  have w863007 : sc₁.ω = sc₂.ω ∧ sc₁.n = sc₂.n ∧ sc₁.Y = sc₂.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ :=
    ⟨w563930.trans w137392.symm, w709795.trans h2n.symm, w750563.trans w194575.symm, w952356, w142746⟩
  refine ⟨⟨w080981, w108463, w791868, hT, w985724, w881279, w613992, w527216, w513159, w544534, w998374, iA, htop, w030479, sc₁, w863007,
    U, w926297, w263051 (w147085 p) (w685664 g sc.T), ⟨_, rfl⟩, w933606, ?_⟩, rfl, rfl, ?_, ?_⟩
  · refine le_trans w502503.le ?_
    show (w147085 p : ℝ) * (g.β * sc.T) ^ 3 ≤ (g.β * sc.T) ^ 4
    rw [pow_succ' (g.β * sc.T) 3]
    exact mul_le_mul_of_nonneg_right w487440 (pow_nonneg (mul_nonneg g.w751549.le w404670.le) 3)
  · intro i
    have := w220813.w397675 g sc.T σ sc.n sc.w098468 κ Ps iA w563421 S h.depth h.below i
    rw [h2n]; exact this
  · intro γ
    obtain ⟨h0, hY, w463900⟩ := w910240 γ
    refine ⟨h0, ?_, w463900⟩
    show sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ _
    rw [w750563, w709795, w952356, w791868]
    exact hY

end w883580.Field.v690086.w993584
