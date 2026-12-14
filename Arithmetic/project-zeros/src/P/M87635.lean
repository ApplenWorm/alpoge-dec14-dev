module

public import P.M91504
public import P.M49480
public import P.M12783
public import P.M40757
public import P.M42036
public import P.M61650
public import P.M25212
public import P.M36043
public import P.M50030

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w964170
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w711425 (E : w541013 L) (K : ℕ) (hE : E.v364617 (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w337249 : 0 < E.sc.T := lt_of_lt_of_le one_pos hT
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hcR : K + 2 ≤ E.w229224 := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.w229224 = E.sc.T ^ (E.w229224 - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.w229224 - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos w081952) _) (pow_le_pow_left₀ (by linarith) hZT K)


set_option maxHeartbeats 400000 in
theorem w198183 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a s : w354910 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a → w354910.w662836 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.w328791 m r (E.Z ^ k')⁻¹ s → E.v886155 m r E.top →
      ∀ (D D' A : w131897 → w778835 E.w.D E.top) (W : w131897 → w778835 E.w.D (E.w430760 E.υ)),
        w369767 D → w369767 (v908891 W D') → w369767 A → v780494 (fun ω => E.v163401 r D ω ≠ E.v163401 r D' ω) ≤ E.sc.τ / 8 →
        v780494 (fun ω => E.w.w623945 1 A ω ≠ E.w.w623945 1 W ω + 1 * E.w.w623945 1 D' ω) ≤ E.sc.τ / 8 →
        w979548 m a a - (E.Z ^ k)⁻¹ ≤ w530770 (E.v153280 a (E.w430760 E.υ) W ⊞₂ E.v153280 s E.top D) (E.v153280 a E.top A) := by
  intro k
  obtain ⟨cF, hF⟩ := w988617 (L := L)
  obtain ⟨c1, h1⟩ := w920300.w541013.w909278 (L := L) 1 (k + 3)
  obtain ⟨cN, hN⟩ := w920300.w541013.w184827.w798295 (L := L)
  obtain ⟨cG, hG⟩ := w920300.w541013.w184827.w850578 (L := L)
  refine ⟨k + 3, cF + c1 + cN + cG + k + 5, ?_⟩
  intro E hE m r a s hm1 w677183 hmn w099058 w998694 hr hle w561876 w910240 D D' A W hD w285079 hA hres w800729
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) w512847
  have w253622 : 0 < E.Z := by linarith
  have w830740 : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have w299640 : 2 ≤ E.w229224 := le_trans (by omega) hE.1
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := w711425 E (k + 3) (hE.mono (by omega))
  obtain ⟨w404379, w200276⟩ := hF E (hE.mono (by omega)) m r a hm1 w677183 hmn w099058 hr w910240
  obtain ⟨w941848, w599326⟩ := hF E (hE.mono (by omega)) m r s hm1 w677183 hmn w998694 hr w910240
  have htA : w733139 E.w E.sc E.w229224 E.B m a := ⟨hm1, hmn, E.g, E.w654594, E.w989337, w099058⟩
  have htS : w733139 E.w E.sc E.w229224 E.B m s := ⟨hm1, hmn, E.g, E.w654594, E.w989337, w998694⟩
  have w188147 : w668408 E.w E.sc m E.top := w404379.2.2.2.2
  have w301473 : w668408 E.w E.sc m (E.w430760 E.υ) := w200276.2.2.2.2
  have hD' : w369767 D' := w285079.snd
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have w316566 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w081952)
  have w951981 : (E.Z ^ k)⁻¹ = ε * E.Z ^ 3 := by
    rw [hε, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have s1 : dist (E.v153280 s E.top D) (E.v153280 s E.top D') ≤ ε := w561876 E.top E.top D D' w910240 w910240 hD hD' hres
  let w814766 : Bool → ℕ := fun b => cond b E.top (E.w430760 E.υ)
  have hq : ∀ b, NeZero (w814766 b) := fun b => by
    cases b
    · exact E.w883880 _
    · exact E.w278884
  let w946805 : ∀ b, w131897 → w778835 E.w.D (w814766 b) := fun b => Bool.rec (motive := fun b => w131897 → w778835 E.w.D (w814766 b)) W D' b
  let w975834 : Bool → w354910 L := fun b => cond b s a
  have w604799 : ∀ b, E.w323743 m (w975834 b) (w814766 b) := fun b => by
    cases b
    · exact w200276
    · exact w941848
  have w513829 : E.w295295 w946805 := by
    let e : (w778835 E.w.D (E.w430760 E.υ) × w778835 E.w.D E.top) ≃ (∀ b, w778835 E.w.D (w814766 b)) :=
      { toFun := fun p b => Bool.rec (motive := fun b => w778835 E.w.D (w814766 b)) p.1 p.2 b
        invFun := fun f => (f false, f true)
        left_inv := fun p => rfl
        right_inv := fun f => funext fun b => by cases b <;> rfl }
    have := w063112.w523873 w285079 e
    unfold w541013.w295295
    convert this using 1
    funext o b
    cases b <;> rfl
  have hcard : (Fintype.card Bool : ℝ) ≤ E.Z ^ 1 := by simp; linarith
  have s2 := h1 E (hE.mono (by omega)) m w975834 w814766 w946805 hcard w604799 w513829
  have w356147 : ∀ {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (u : Bool → X),
      w381257 Finset.univ u = u false ⊞₂ u true := by
    intro X _ _ _ u
    rw [Fintype.univ_bool, w357961.w080701.w352282.w853008 (by decide) u, w357961.w903466.w661912]
  rw [w541013.w158919, w356147, w356147] at s2
  change dist (E.S.v040221 (E.ℛ.w293067 a (E.w430760 E.υ) W ⊞₂ E.ℛ.w293067 s E.top D'))
    (E.v153280 a (E.w430760 E.υ) W ⊞₂ E.v153280 s E.top D') ≤ ε at s2
  have w624511 := w920300.v476373.w688120 E.ℛ w830740 htA htS hle w301473 w188147 w188147 w285079 hA 1 (Or.inl rfl) w800729
  have w410485 := (w920300.w379801.w704844.w167573 E.S _ _).trans w624511
  set u := E.ℛ.w293067 a E.top A with hu
  set v := E.ℛ.w293067 s E.top D' with w573381
  set x := E.ℛ.w293067 a (E.w430760 E.υ) W with hx
  set w105420 := E.v153280 a (E.w430760 E.υ) W ⊞₂ E.v153280 s E.top D with hV0
  set Y := E.S.v040221 (u ⊞₂ v) with hY
  set U := E.v153280 a E.top A with hU
  have d1 : dist w105420 (E.v153280 a (E.w430760 E.υ) W ⊞₂ E.v153280 s E.top D') ≤ ε := by
    have := w357961.w903466.w933315 (E.v153280 a (E.w430760 E.υ) W) (E.v153280 s E.top D) (E.v153280 a (E.w430760 E.υ) W)
      (E.v153280 s E.top D')
    rw [dist_self, zero_add] at this
    exact this.trans s1
  have d2 : dist (E.v153280 a (E.w430760 E.υ) W ⊞₂ E.v153280 s E.top D') (E.S.v040221 (x ⊞₂ v)) ≤ ε := by
    rw [dist_comm]; exact s2
  have d3 : dist (E.S.v040221 (x ⊞₂ v)) Y ≤ ε := by
    rw [dist_comm]; exact w410485.trans w251178
  have w285140 : dist w105420 Y ≤ 3 * ε := by
    have t1 := dist_triangle w105420 (E.v153280 a (E.w430760 E.υ) W ⊞₂ E.v153280 s E.top D') (E.S.v040221 (x ⊞₂ v))
    have t2 := dist_triangle w105420 (E.S.v040221 (x ⊞₂ v)) Y
    linarith
  have g1 : w225675 u ^ 2 + w530770 u v ≤ w530770 Y U := w049843 E.S u v
  have g2 := w920300.v476373.w169249 E.ℛ w830740 w299640 htA htA w188147 hA
  rw [w357961.w903466.w206583] at g2
  have w731638 := w920300.v476373.w389633 E.ℛ w830740 htA htS w188147 w188147 hA hD'
  have w188252 : w979548 m a a - 3 * ε ≤ w530770 Y U := by
    have := (abs_le.mp g2).1
    linarith
  have hTi : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) E.sc.w487912)
  have w019326 : E.Z ^ 3 + 1 ≤ (E.Z ^ 2) ^ 2 := by nlinarith
  have w535036 : w225675 U ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top a A w404379 hA
    have w570428 := hG E (hE.mono (by omega)) m a w099058 w677183
    have h0 : 0 ≤ w225675 U := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have w733006 : w225675 (E.v153280 s E.top D') ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top s D' w941848 hD'
    have w570428 := hG E (hE.mono (by omega)) m s w998694 w677183
    have h0 : 0 ≤ w225675 (E.v153280 s E.top D') := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have w249270 : w225675 u ≤ E.Z ^ 2 := by rw [← w920300.w379801.w704844.w659298 E.S u]; exact w535036
  have w158687 : w225675 v ≤ E.Z ^ 2 := by rw [← w920300.w379801.w704844.w659298 E.S v]; exact w733006
  have w370372 : w225675 Y ≤ 2 * E.Z ^ 2 := by
    rw [hY, w920300.w379801.w704844.w659298 E.S]
    have := w357961.w903466.w933315 u v 0 0
    rw [w357961.w903466.w305512] at this
    unfold w225675 at w249270 w158687 ⊢
    linarith
  have w352786 : w225675 w105420 ≤ w225675 Y + dist w105420 Y := by
    unfold w225675
    have := dist_triangle w105420 Y 0
    linarith
  have Lp := w736764 w105420 Y U
  have w679712 : w225675 w105420 + w225675 Y + w225675 U ≤ 5 * E.Z ^ 2 + 3 * ε := by linarith
  have w595136 : 0 ≤ w225675 w105420 + w225675 Y + w225675 U :=
    add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have w728137 : dist w105420 Y * (w225675 w105420 + w225675 Y + w225675 U) ≤ 3 * ε * (5 * E.Z ^ 2 + 3 * ε) :=
    mul_le_mul w285140 w679712 w595136 (by positivity)
  have hL := (abs_le.mp Lp).1
  have hz : 3 + 15 * E.Z ^ 2 + 9 ≤ E.Z ^ 3 := by nlinarith
  have w004267 : 3 + 15 * E.Z ^ 2 + 9 * ε ≤ E.Z ^ 3 := by linarith
  have key : 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) ≤ ε * E.Z ^ 3 :=
    calc 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) = ε * (3 + 15 * E.Z ^ 2 + 9 * ε) := by ring
      _ ≤ ε * E.Z ^ 3 := mul_le_mul_of_nonneg_left w004267 hε0
  rw [w951981]
  linarith

end w920300.w541013.w964170

end
