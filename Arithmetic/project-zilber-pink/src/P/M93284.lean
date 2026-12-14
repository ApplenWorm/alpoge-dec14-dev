module
public import P.M04298
public import P.M94598
public import P.M91076
public import P.M73033
public import P.M49789
public import P.M25480
public import P.M06871

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w954366
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem w999350.w291054 {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
    (hF : w999350 E₁ E₂ v L L') : w369767 (v908891 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  refine w369767.w461396 hE fun ω ω' => ?_
  constructor
  · intro h
    simp only [v908891, Prod.mk.injEq] at h ⊢
    simp [v957874, Fin.sum_univ_two, h.1, h.2]
  · intro h
    simp only [v908891, v957874, Fin.sum_univ_two, Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at h ⊢
    have hx : g.mulVec ![E₁ ω, E₂ ω] = g.mulVec ![E₁ ω', E₂ ω'] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1, h.2]
    have h2 := congrArg (fun x => g⁻¹.mulVec x) hx
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg, Matrix.one_mulVec] at h2
    exact ⟨by simpa using congrFun h2 0, by simpa using congrFun h2 1⟩

theorem w807864 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) {v : OnePoint (ZMod p)} (w573381 : v ∉ N) (θ : ℝ≥0) (hθ : θ ≤ 1) :
    θ * w225675 (w045069 S n N U m E₁ E₂) ^ 2 ≤
      w628217.v748064 (v343061 (K := w702044 p) p v)
        (θ • w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (w045069 S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne θ 0 with rfl | w965683
  · simp [w628217.w831344]
  set u := w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with w657862
  set Φ' : OnePoint (w702044 p) → W.M.F := fun w => w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂
    (Function.invFun (v343061 (K := w702044 p) p) w) with w763155
  set H := v090231 p (N.map (v343061 (K := w702044 p) p)) Φ' with w736681
  have hξ : w045069 S n N U m E₁ E₂ = (N.card : ℝ≥0)⁻¹ • H := rfl
  have w532320 : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h2 : 2 ≤ (N.map (v343061 (K := w702044 p) p)).card := by rw [Finset.card_map]; omega
  have hs : v343061 (K := w702044 p) p v ∉ N.map (v343061 (K := w702044 p) p) := by
    rw [Finset.mem_map' ]; exact w573381
  have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div]
    exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hθ)
  have w474137 : ((N.map (v343061 (K := w702044 p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
    rw [Finset.card_map]; linarith
  have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero w532320 w965683
  have hct := w054824 p (N.map (v343061 (K := w702044 p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) w474137 h0
    (w045069 S n N U m E₁ E₂)
  have w423081 : w926984 p (N.map (v343061 (K := w702044 p) p)) Φ' (v343061 (K := w702044 p) p v) =
      (N.card : ℝ≥0) • u := w463505 S hW hU hUI hm hk hE v
  have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
    rw [smul_smul, inv_div, div_mul_cancel₀ _ w532320]
  rw [w423081, e1] at hct
  refine le_trans (le_of_eq ?_) hct
  rw [hξ, w659468, w206583, w889675]
  have w370123 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have w262054 : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr w965683
  push_cast
  field_simp
  ring

theorem w001503 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (w372404 S n (w287704 U m (N.card : ℝ≥0)⁻¹) (w352953 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v)
        (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v) ≤
      2 * (N.card : ℝ)⁻¹ * √(w025060 p (w868153 U) (w868153 U)) := by
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hb := w145082 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := w145082 (n := n) hW hU hUI (j := m) (by omega)
  have w386718 := w913061 hW hU hUI hm (N.card : ℝ≥0)⁻¹
  have w772245 := w280586 hW hU hUI hm hε
  have hl := (w418397 (p := p) hE v).1
  have h1 : w369767 (w339665 E₁ E₂ v) := w369767.v206528 hl
  have h2 : w369767 (w734374 E₁ E₂ v) := w369767.snd hl
  have w336326 : 0 ≤ w025060 p (w868153 U) (w868153 U) := integral_nonneg fun μ => by positivity
  have hε0 : (0 : ℝ) ≤ ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  have key : ∀ {x y : W.M.F}, dist x y ^ 2 = (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 * w025060 p (w868153 U) (w868153 U) →
      dist x y ≤ (N.card : ℝ)⁻¹ * √(w025060 p (w868153 U) (w868153 U)) := by
    intro x y h
    rw [← Real.sqrt_sq dist_nonneg, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε0]
    push_cast
    exact le_rfl
  unfold w372404 w501155
  refine (w903466.w933315 _ _ _ _).trans ?_
  have d1 := key (by rw [w589569 S w386718 hb h1, w192012 hUI hm hε])
  have d2 := key (by rw [w589569 S w772245 he h2, w978057 hUI hm])
  linarith


theorem w876814 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L')
    (ha : w849085 n a) (hc : w849085 n c) (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (w236188 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    w255659 S n a L ⊞₂ w255659 S n c L' =
      θ • w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ v ⊞₂
        (w255659 S n (fun i μ => a i μ - θ * w398937 (m + 1) (w868153 U) i μ) L ⊞₂
          w255659 S n (fun i μ => c i μ - θ * w398937 m (w868153 U) i μ) L') := by
  classical
  have w257914 := w999350.w291054 hE hF
  have hL : w369767 L := w369767.v206528 w257914
  have hL' : w369767 L' := w369767.snd w257914
  have hi : Indep L L' := w369767.v255836 w257914
  have hb := w145082 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := w145082 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ v383305 p, w398937 m (w868153 U) i μ ≤ w398937 (m + 1) (w868153 U) i μ ∧
      w398937 (m + 1) (w868153 U) (i + 1) μ ≤ w398937 m (w868153 U) i μ := by
    intro i μ _
    simp only [w398937]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := w883773 hW hU hUI hm ha hac w236188
  have hc' := w514389 hW hU hUI hm hc hac w236188
  have w387345 : ∀ {j : ℕ}, w849085 n (w398937 j (w868153 U)) → w849085 n (θ • w398937 j (w868153 U)) := by
    intro j h
    obtain ⟨B, hB⟩ := h.2.1
    refine ⟨fun i => (h.1 i).const_smul θ, ⟨θ * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2.2.1 i μ) zero_le
    · rw [Pi.smul_apply, h.2.2.2 i hi, _root_.smul_zero]
  have w900736 := w387345 hb
  have w087413 := w387345 he
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have hA : w255659 S n a L = w255659 S n (θ • w398937 (m + 1) (w868153 U)) L ⊞₂
      w255659 S n (fun i μ => a i μ - θ * w398937 (m + 1) (w868153 U) i μ) L := by
    rw [← w890105 S w900736 ha' hL]
    refine congrFun (w530472 S fun i μ hμ => ?_) L
    show a i μ = θ * w398937 (m + 1) (w868153 U) i μ + (a i μ - θ * w398937 (m + 1) (w868153 U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [w398937]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show w868153 U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (w236188 μ hμU).trans (tsub_le_self.trans (hanti μ (by omega : i ≤ m)))
      · rw [show w868153 U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have hC : w255659 S n c L' = w255659 S n (θ • w398937 m (w868153 U)) L' ⊞₂
      w255659 S n (fun i μ => c i μ - θ * w398937 m (w868153 U) i μ) L' := by
    rw [← w890105 S w087413 hc' hL']
    refine congrFun (w530472 S fun i μ hμ => ?_) L'
    show c i μ = θ * w398937 m (w868153 U) i μ + (c i μ - θ * w398937 m (w868153 U) i μ)
    rw [add_tsub_cancel_of_le]
    simp only [w398937]
    split_ifs with h
    · by_cases hμU : μ ∈ U
      · rw [show w868153 U μ = μ.toNNReal from Set.indicator_of_mem hμU _]
        exact (w236188 μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
      · rw [show w868153 U μ = 0 from Set.indicator_of_notMem hμU _, mul_zero]; exact zero_le
    · rw [Pi.zero_apply, mul_zero]; exact zero_le
  have fx := (S.w152097 hL).2 _ (w616143 S w900736 (E := L))
  have fx' := (S.w152097 hL).2 _ (w616143 S ha' (E := L))
  have w035759 := (S.w152097 hL).2 _ (w616143 S ha (E := L))
  have w971534 := (S.w152097 hL').2 _ (w616143 S w087413 (E := L'))
  have w197121 := (S.w152097 hL').2 _ (w616143 S hc' (E := L'))
  rw [w685585 S hb he hint hE hF, w658576, ← w524991 S hb θ hL, ← w524991 S he θ hL', hA, hC]
  rw [hA] at w035759
  exact (w986775 hi fx.1 fx'.1 w035759.1 fx.2 fx'.2 w971534.2 w197121.2).2.2.symm

theorem w197030 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : w369767 (v908891 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)} (hF : w999350 E₁ E₂ v L L')
    (ha : w849085 n a) (hc : w849085 n c) (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hθ : θ ≤ 1) (w236188 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    v376252 p n a (w398937 m (w868153 U)) + v376252 p n c (w398937 (m + 1) (w868153 U)) - 2 * θ * m * w025060 p (w868153 U) (w868153 U) ≤
      w530770 (w255659 S n (fun i μ => a i μ - θ * w398937 (m + 1) (w868153 U) i μ) L ⊞₂
               w255659 S n (fun i μ => c i μ - θ * w398937 m (w868153 U) i μ) L')
        (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) := by
  classical
  have hb := w145082 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := w145082 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ v383305 p, w398937 m (w868153 U) i μ ≤ w398937 (m + 1) (w868153 U) i μ ∧
      w398937 (m + 1) (w868153 U) (i + 1) μ ≤ w398937 m (w868153 U) i μ := by
    intro i μ _
    simp only [w398937]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have ha' := w883773 hW hU hUI hm ha hac w236188
  have hc' := w514389 hW hU hUI hm hc hac w236188
  refine le_trans (le_of_eq ?_) (w566930 S ha' hc' hb he hint hE hF w)
  have w430034 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => w922256 hW hU hUI hm ha hc hac w236188 i
  have hs : ∑ i ∈ Finset.range n, (if i < m then 2 * (θ : ℝ) * w025060 p (w868153 U) (w868153 U) else 0) =
      2 * θ * m * w025060 p (w868153 U) (w868153 U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs] at w430034
  unfold v376252
  exact w430034.symm

end w883580.Cone.w954366
