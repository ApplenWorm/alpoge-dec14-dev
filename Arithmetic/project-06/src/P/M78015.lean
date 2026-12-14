module
public import P.M51616
public import P.M57728
import all P.M20311
import all P.M22490
import all P.M97143
import all P.M58271

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p} {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p}
  {m : v167553 p → Fin r → Fin r → w012249 p} {R : v167553 p → ℍ → ℍ → ℂ}

variable {ι : Type} [Fintype ι] {V : ι → v167553 p}

def w038703 (V : ι → v167553 p) (t : ℕ × ℕ) : Prop :=
  (∀ z, (V z).w231743 t) ∧ ∀ g h : SL(2, ZMod p), ∃ e : ι ≃ ι, ∀ z, V (e z) = g.1 * V z * h.1
def w380442 (V : ι → v167553 p) (c : w708722 p) (a : ℕ) (b : ZMod p) (d : ℕ) : ℕ := ∑ ψ, 24 * (w205162 c (V ψ) a b d).toNat
noncomputable def w566972 (c : w708722 p) (V : ι → v167553 p) (Y : w935529) : ℤ := ∑ ψ, w335448 c (V ψ) Y.adjugate
noncomputable def w186346 (c : w708722 p) (N₀ : ℕ) (ψ : v167553 p) (τ : ℍ) : ℂ := (p : ℂ) ^ (12 * w220534 0 c ψ none) * w200429 1 c ψ N₀ τ
def w915736 (t : ℕ × ℕ) (c : w708722 p) (N₀ : ℕ) : Prop := ∀ ψ : v167553 p, ψ.w231743 t → ∀ (g : SL(2, ℤ)) τ,
  w186346 c N₀ (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g • τ) = w186346 c N₀ ψ τ

theorem w532172 (O : w038703 V t) {L₁ : ι → ℂ} (hu₁ : ∀ ψ, w021741 p (w186346 c N₀ (V ψ)) (L₁ ψ)) (hU : w915736 t c N₀) {σ : ℍ}
    (hσ : 1 / 3 < σ.im) : ∏ ψ, w186346 c N₀ (V ψ) σ = ∏ ψ, L₁ ψ := by
  refine (w021741.v227210 fun ψ _ => hu₁ ψ).w544771 (M := 1) (fun g τ => ?_) (fun _ _ => rfl) mdifferentiable_const
    one_ne_zero (fun τ _ => (mul_one _).symm) hσ
  obtain ⟨e, he⟩ := O.2 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1
  refine (Fintype.prod_equiv e _ _ fun ψ => ?_).symm
  rw [he, Matrix.SpecialLinearGroup.coe_one, v167553.v642313]
  exact (hU _ (O.1 ψ) g τ).symm

theorem w718827 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) {X : w935529} (hX : 0 < X.det) :
    0 ≤ w335448 c ψ X ∧ w335448 c ψ X ≤ 2 * N₀ * wt t.1 t.2 ψ (v040221 p X) X.det := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hX.le
  have := H.w953137 hψ (k := k) (by omega) (v040221 p X)
  rw [w335448, hk]
  split_ifs
  exacts [⟨le_rfl, (Int.cast_le.2 this.1).trans this.2⟩, this]

private theorem w156841 (H : w778826 t N₀ m₀ c F) (O : w038703 V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : (w380442 V c a b d : ℤ) = 24 *
      ∑ ψ, w205162 c (V ψ) a b d := by
  rw [w380442, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [Nat.cast_mul, Int.toNat_of_nonneg (w910302 H (O.1 ψ) ha hd b).1,
    Nat.cast_ofNat]

private theorem w020900 (H : w778826 t N₀ m₀ c F) (O : w038703 V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : 2 * p ∣ w380442 V c a b d ∧ (m₀ < a * d → w380442 V c a b d = 0) ∧
      (¬ p ∣ a → w380442 V c a b d = w380442 V c a 0 d) := by
  refine ⟨Int.natCast_dvd_natCast.1 ?_, fun h => Finset.sum_eq_zero fun ψ hψ => ?_, fun h => ?_⟩
  · rw [w156841 H O ha hd]
    exact (Finset.dvd_sum fun ψ hψ =>
      (H.2.2 _ (O.1 ψ)).2.2.1 _ _).mul_left _
  · rw [w205162, (H.2.2 _ (O.1 ψ)).2.2.2.1 _ _
      (neg_lt_neg (by exact_mod_cast h))]
    rfl
  · have ha' : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    let u : SL(2, ZMod p) := ⟨!![1, (a : ZMod p)⁻¹ * b; 0, 1], by simp⟩
    obtain ⟨e, he⟩ := O.2 1 u
    have hu : w805648 (p := p) a 0 d * u.1 = w805648 a b d := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, w805648, Matrix.mul_apply, Fin.sum_univ_two, ha']
    refine (Fintype.sum_equiv e _ _ fun ψ => ?_).symm
    rw [w205162, w205162, he,
      ← (H.2.2 _ (O.1 ψ)).2.2.2.2.2.2.2.1 1 u _ (w805648 a 0 d), ← hu]
    simp

private theorem w467335 (H : w778826 t N₀ m₀ c F) (O : w038703 V t) {a b d : ℕ} (ha : 0 < a)
    (hb : b < d) : (24 * w566972 c V !![(a : ℤ), b; 0, d]).toNat =
      if b = 0 ∧ a = d ∧ p ∣ d then 0 else w380442 V c d (-(b : ZMod p)) a := by
  have hd : 0 < d := Nat.zero_lt_of_lt hb
  have hiff : (∃ (k : ℤ) (g : SL(2, ℤ)), (!![(a : ℤ), b; 0, d]).adjugate = (p * k) • g.1) ↔
      b = 0 ∧ a = d ∧ p ∣ d := by
    constructor
    · rintro ⟨k, g, hg⟩
      have e := fun i j => congrFun (congrFun hg i) j
      have w783849 : (d : ℤ) = p * k * g 0 0 := by simpa using e 0 0
      have w254759 : -(b : ℤ) = p * k * g 0 1 := by simpa using e 0 1
      have w206190 : (a : ℤ) = p * k * g 1 1 := by simpa using e 1 1
      have hk : (p : ℤ) * k ≠ 0 := fun h => by rw [h] at w783849; omega
      have w754179 : g 1 0 = 0 := (mul_eq_zero.1 (show (p * k : ℤ) * g 1 0 = 0 by
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          (e 1 0).symm.trans (by simp))).resolve_left hk
      have w557112 : g 0 0 * g 1 1 = 1 := by
        have := g.det_coe
        rwa [Matrix.det_fin_two, w754179, mul_zero, sub_zero] at this
      have hdb : (d : ℤ) ∣ b := ⟨-(g 1 1 * g 0 1), by
        rw [w783849]; linear_combination -w254759 + (p * k * g 0 1) * w557112⟩
      refine ⟨Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 hdb) hb, ?_,
        Int.natCast_dvd_natCast.1 ⟨k * g 0 0, by rw [w783849]; ring⟩⟩
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' w557112 with h | h <;> simp only [h] at w783849 w206190 <;>
        omega
    · rintro ⟨rfl, rfl, k, rfl⟩
      refine ⟨k, 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  simp only [w566972, w335448, hiff]
  split_ifs
  · simp
  · rw [← Int.toNat_natCast (w380442 _ _ _ _ _), w156841 H O hd ha]
    congr 4
    funext ψ
    rw [w205162]
    congr 1
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [w805648]

theorem w714085 (H : w778826 t N₀ m₀ c F) (O : w038703 V t) :
    ∑ ψ, w520912 c (V ψ) m₀ =
      (∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then w380442 V c a 0 a else 0 : ℕ) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ∑ k ∈ Finset.Icc 1 m₀, w380442 V c (p * k) 0 (p * k) =
      ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then w380442 V c a 0 a else 0 := by
    refine Finset.sum_bij_ne_zero (fun k _ _ => p * k) (fun k hk h => ?_)
      (fun _ _ _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h) (fun a ha h => ?_) fun _ _ _ => by simp
    · have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
      exact Finset.mem_Icc.2 ⟨hk', (Nat.le_mul_self _).trans
        (not_lt.1 fun h' => h ((w020900 H O hk' hk' 0).2.1 h'))⟩
    · obtain ⟨⟨k, rfl⟩, h⟩ := ite_ne_right_iff.1 h
      rw [Finset.mem_Icc] at ha
      exact ⟨k, Finset.mem_Icc.2 ⟨Nat.pos_of_mul_pos_left ha.1,
        (Nat.le_mul_of_pos_left k hp0).trans ha.2⟩, h, rfl⟩
  rw [← h1, Nat.cast_sum]
  simp only [w520912, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
  have h0 : w805648 (p := p) (p * k : ℕ) 0 (p * k : ℕ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w805648]
  simp only [w156841 H O hk' hk', Finset.mul_sum, w205162, h0, sq]

theorem w403235 (H : w778826 t N₀ m₀ c F) (O : w038703 V t) (T σ : ℂ) :
    ∏ ψ,
      (∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * T ^ a) ^ w205162 c (V ψ) a b d) ^ 24 =
      (∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ w927908 k,
        (T ^ p - qParam 1 ((x.1 * σ + x.2.1) / x.2.2)) ^
          (24 * w566972 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat) *
        (T ^ p - qParam 1 σ) ^
          ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then w380442 V c a 0 a else 0 := by
  rw [w798668, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  · simp only [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha0 : 0 < a := (Finset.mem_Icc.1 ha).1
    have h1 : (T ^ p - qParam 1 σ) ^ (if p ∣ a then w380442 V c a 0 a else 0) =
        ∏ d ∈ Finset.Icc 1 m₀, ∏ b ∈ Finset.range a, if b = 0 ∧ d = a ∧ p ∣ a then
          (T ^ p - qParam 1 σ) ^ w380442 V c a 0 a else 1 := by
      simp [ite_and, ha0, ha]
    rw [h1, ← Finset.prod_mul_distrib, Finset.prod_comm]
    refine Finset.prod_congr rfl fun d hd => ?_
    have w579870 : 0 < d := (Finset.mem_Icc.1 hd).1
    rw [← Finset.prod_mul_distrib, Finset.prod_comm]
    refine (Finset.prod_congr rfl fun b _ => ?_).trans ((w488394 ha0 d (w380442 V c a · d)
      (fun b => (w020900 H O ha0 w579870 b).1)
      (fun h b => (w020900 H O ha0 w579870 b).2.2 h) T σ).trans
      (Finset.prod_congr rfl fun b hb => ?_))
    · rw [w380442, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun ψ hψ => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (w910302 H (O.1 ψ) ha0 w579870 b).1
      rw [hn, zpow_natCast, Int.toNat_natCast, ← pow_mul, mul_comm n]
    · rw [w467335 H O w579870 (Finset.mem_range.1 hb)]
      split_ifs with h
      · obtain ⟨rfl, rfl, -⟩ := h
        simp [ha0.ne']
      · rw [mul_one]
  · intro a b d ha hb h
    rw [w467335 H O ha hb, (w020900 H O (Nat.zero_lt_of_lt hb) ha _).2.1
      (by rwa [mul_comm]), ite_self, pow_zero]

private theorem w547691 (H : w778826 t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : v167553 p, ψ.w231743 t → ∀ (m : ℤ) (X : w892617 p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.w138489
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

theorem w582644 (H : w778826 t N₀ m₀ c F) :
    ∃ Y : ℝ, ∀ σ : ℍ, Y < σ.im → ∀ ψ : v167553 p, ψ.w231743 t →
      w021741 p (fun τ => Complex.exp (w687274 c ψ τ σ)) 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨C, K, hC, hK, hc⟩ := w547691 H
  have hw : ((1 / 3 : ℝ) * Complex.I : ℂ).im = 1 / 3 := by simp
  obtain ⟨r, hr, hr1⟩ := w416412 (p := p) hK (w := (1 / 3 : ℝ) * Complex.I)
    (by rw [hw]; norm_num)
  obtain ⟨Y, w597482, hY⟩ := w526951 (p := p) (K * (1 / (4 * r)))
  refine ⟨Y, fun σ hσ ψ hψ => ?_⟩
  set ρ := exp (K * r) * ‖qParam p ((1 / 3 : ℝ) * Complex.I)‖ with hρ
  have hU : IsOpen {z : ℂ | 1 / 3 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hb : ∀ x, ∀ z ∈ {z : ℂ | 1 / 3 < z.im}, ‖v339629 x z σ‖ ≤ 1 / 2 ∧ ‖w764095 (fun _ => c ψ) 0 x z σ‖ ≤
      3 / 2 * C * (ρ ^ (x.1 + 1) * (1 * (1 / 2) ^ (x.2.2 + 1))) := fun x z hz => by
    refine w889901 hC hK (hc ψ hψ) hr.le (by positivity) (by field_simp; rfl) ?_
      (hY σ hσ) hr1.le (by norm_num) (mul_le_of_le_one_left (by norm_num) hr1.le) x
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [norm_qParam, norm_qParam, hw, Real.exp_le_exp, div_le_div_iff_of_pos_right hp]
    nlinarith [Real.pi_pos, show 1 / 3 < z.im from hz]
  have hs := w536467 (p := p) (by positivity) hr1 (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1) C
  have w800715 : DifferentiableOn ℂ (fun z => ∑' x, w764095 (fun _ => c ψ) 0 x z σ) {z | 1 / 3 < z.im} :=
    Complex.differentiableOn_tsum_of_summable_norm hs (fun x z hz =>
      (w732232 x (((hb x z hz).1).trans_lt
        (by norm_num))).differentiableWithinAt) hU fun x z hz => (hb x z hz).2
  have hlim : Tendsto (fun τ : ℍ => ∑' x, w764095 (fun _ => c ψ) 0 x τ σ) atImInfty
      (𝓝 (∑' _ : ℕ × ZMod p × ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun x => ?_)
      ((atImInfty_mem _).2 ⟨1, fun z hz x => (hb x z (show 1 / 3 < z.im by linarith)).2⟩)
    have h1 : Tendsto (fun τ : ℍ => 1 - v339629 x τ σ) atImInfty (𝓝 1) := by
      simpa [v339629] using ((((qParam_tendsto_atImInfty hp).pow (x.1 + 1)).const_mul
        (ZMod.stdAddChar x.2.1)).mul_const (qParam p σ ^ (x.2.2 + 1))).const_sub 1
    simpa [w764095] using (h1.clog Complex.one_mem_slitPlane).const_mul _
  refine ⟨fun τ hτ => (w800715.cexp.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (mdifferentiable_coe τ), fun _ _ => Complex.exp_ne_zero _, one_ne_zero, 0, ?_⟩
  simpa [show ∀ τ, w687274 c ψ τ σ = _ from fun τ => w045729 (c := fun _ => c ψ) (ψ := 0) τ σ] using hlim.cexp

theorem w778843 (h : w699184 c m₀ N₀ t A r b β n m R) (hψ : ψ.w231743 t)
    (σ : ℍ) : MDiff (R ψ · σ) ∧ MDiff (R ψ σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : R ψ = fun τ₁ τ₂ => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    funext τ₁ τ₂
    rw [← h.tensor ψ τ₁ τ₂ hψ, inv_mul_cancel_left₀ hn]
  have hb : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z : ℂ | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  simp only [e, mdifferentiable_iff, Function.comp_def]
  exact ⟨.const_mul (.fun_sum fun i _ => .fun_sum fun _ _ => ((hb i).const_mul _).mul_const _) _,
    .const_mul (.fun_sum fun _ _ => .fun_sum fun i _ => (hb i).const_mul _) _⟩

private theorem w417468 (w513829 : w871048) (H : w778826 t N₀ m₀ c F) (O : w038703 V t) {L₀ L₁ : ι → ℂ} (w407711 : ∀ ψ, w021741 p (w200429 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, w021741 p (w186346 c N₀ (V ψ)) (L₁ ψ)) (hU : w915736 t c N₀)
    (h : w699184 c m₀ N₀ t A r b β n m R) : ∀ᶠ σ in atImInfty, ∀ τ : ℍ,
    ∏ ψ, R (V ψ) τ σ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ w927908 k,
          (w949631 τ - w949631 (ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * w566972 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨Y₁, w019538⟩ := w582644 H
  obtain ⟨Y₂, w049951⟩ := w891439 (p := p) w513829
  choose! u hu using w049951
  choose! C hC using h.agree
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine (atImInfty_mem _).2 ⟨(m₀ + 1) * |Y₂| + |Y₁| + 3 * |B| + 1, fun σ hσ => ?_⟩
  have hpos : 0 ≤ m₀ * |Y₂| ∧ 0 ≤ |Y₂| ∧ 0 ≤ |Y₁| ∧ 0 ≤ |B| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have w645331 : 1 / 3 < σ.im := by linarith
  have w873795 : Y₂ < σ.im := by linarith [le_abs_self Y₂]
  set ρ : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2)
  set e : ℕ × ℕ × ℕ → ℕ := fun x => (24 * w566972 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat
  set E := ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then w380442 V c a 0 a else 0
  have hρ : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ w927908 k,
      (ρ x : ℂ) = (x.1 * (σ : ℂ) + x.2.1) / x.2.2 ∧ Y₂ < (ρ x).im := fun k hk x hx => by
    simp only [w927908, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hk hx
    have ha : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)
    have hd : 0 < x.2.2 := Nat.zero_lt_of_lt hx.2.2
    refine ⟨(w021865 _ ha hd σ).1, ?_⟩
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hd' : (x.2.2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : x.2.2 ≤ m₀)
    rw [(w021865 _ ha hd σ).2, lt_div_iff₀ (by exact_mod_cast hd)]
    nlinarith [le_abs_self Y₂, σ.im_pos, (Nat.cast_nonneg x.2.2 : (0 : ℝ) ≤ _)]
  have hg := (w021741.v227210 (s := Finset.univ) fun ψ hψ =>
    (((((w989758 (-w070543 0 c (V ψ) m₀)).mul (w021741.const (zpow_ne_zero
      (-w070543 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)))).mul (w019538 σ
      (by linarith [le_abs_self Y₁]) _ (O.1 ψ))).pow 24).mul
      (w407711 ψ)).mul (w021741.const ((hu₁ ψ).ne_zero σ w645331))).mul
    ((w021741.v227210 (s := Finset.Icc 1 m₀) fun k hk => w021741.v227210 (s := w927908 k)
      fun x hx => (hu _ (hρ k hk x hx).2).1.pow (e x)).mul ((hu σ w873795).1.pow E))
  obtain ⟨g, w799495, hg⟩ := (⟨_, rfl, hg⟩ : ∃ g, g = _ ∧ w021741 p g _)
  set M : ℍ → ℂ := fun τ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ w927908 k,
    (w949631 τ - w949631 (ρ x)) ^ e x with hM
  have w588167 : MDiff M := w392829 fun _ _ => w392829 fun _ _ =>
    (w435115.sub mdifferentiable_const).pow _
  have w528665 : MDiff fun τ => ∏ ψ, R (V ψ) τ σ :=
    w392829 fun ψ hψ => (w778843 h (O.1 ψ) σ).1
  have hrel : ∀ τ : ℍ, 1 / 3 < τ.im → w949631 τ ≠ w949631 σ → ∏ ψ, R (V ψ) τ σ = g τ * M τ := by
    intro τ hτ hj
    have hj' := sub_ne_zero.2 hj
    have h1 : ∏ ψ, w603106 c (V ψ) m₀ τ σ ^ 24 = (∏ k ∈ Finset.Icc 1 m₀,
        ∏ x ∈ w927908 k, u (ρ x) τ ^ e x) * M τ * (u σ τ * (w949631 τ - w949631 σ)) ^ E := by
      rw [← (hu σ w873795).2 τ hτ, hM, ← Finset.prod_mul_distrib]
      refine (w403235 H O _ _).trans (congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_))
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← mul_pow, ← (hu _ (hρ k hk x hx).2).2 τ hτ, (hρ k hk x hx).1]
    have h2 : ∏ ψ, (w949631 τ - w949631 σ) ^ w520912 c (V ψ) m₀ = (w949631 τ - w949631 σ) ^ E := by
      rw [w671479 _ _ hj', w714085 H O, zpow_natCast]
    rw [mul_pow, ← mul_assoc, mul_right_comm _ (M τ), ← h2,
      ← div_eq_iff (h2 ▸ pow_ne_zero _ hj'), ← Finset.prod_div_distrib] at h1
    simp only [w799495]
    rw [mul_assoc, ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ => ?_
    rw [hC _ (O.1 ψ) τ σ
      ((hB ⟨_, rfl⟩).trans_lt (by nlinarith [le_abs_self B])) hj, w189312, w177813,
      w186346]
    ring
  have w646646 : ∀ᶠ τ in atImInfty, M τ * (w949631 τ - w949631 σ) ≠ 0 := by
    filter_upwards [w813958 (w949631 σ), (eventually_all_finset (Finset.Icc 1 m₀)).2
      fun k _ => (eventually_all_finset (w927908 k)).2 fun x _ =>
        w813958 (w949631 (ρ x))] with τ h₁ h₂
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => Finset.prod_ne_zero_iff.2 fun x hx =>
      pow_ne_zero _ (sub_ne_zero.2 (h₂ k hk x hx))) (sub_ne_zero.2 h₁)
  have w977443 := fun τ => hg.w544771 (τ := τ)
    (N := fun τ => (∏ ψ, R (V ψ) τ σ) * (w949631 τ - w949631 σ)) (M := fun τ => M τ * (w949631 τ - w949631 σ))
    (fun γ τ => ?_) (fun γ τ => by simp only [hM, w340991])
    (w588167.mul (w435115.sub mdifferentiable_const))
    (fun h0 => by simpa [congrFun h0] using w646646.exists) fun τ hτ => ?_
  · refine v674023 w528665 (mdifferentiable_const.mul w588167) ?_
    filter_upwards [w813958 (w949631 σ),
      (tendsto_comap (f := im)).eventually (eventually_gt_atTop (1 / 3))] with τ h₁ h₂
    rw [hrel τ h₂ h₁, w977443 τ h₂, ← w532172 O hu₁ hU w645331, ← Finset.prod_mul_distrib (f := L₀)]
    congr 1
    have h1 := w403235 H O 0 σ
    have h2 : ∀ ψ : ι, ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * 0 ^ a) ^ w205162 c (V ψ) a b d =
          qParam p σ ^ w070543 1 c (V ψ) m₀ := fun ψ => by
      simp only [w070543, ← w671479 _ _ (qParam_ne_zero (h := p) σ)]
      refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d _ =>
        Finset.prod_congr rfl fun b _ => ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 ha).1), mul_zero, sub_zero,
        ite_eq_right one_ne_zero, _root_.zpow_mul, zpow_natCast]
    simp only [h2, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    rw [Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun x hx => by
      rw [(hρ k hk x hx).1], ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    have := zpow_ne_zero (w070543 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)
    rw [_root_.zpow_neg]
    field_simp
  · obtain ⟨e, he⟩ := O.2 1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
    rw [w340991, Fintype.prod_equiv e _ _ fun ψ => ?_]
    rw [he, Matrix.SpecialLinearGroup.coe_one, v167553.v403630]
    exact (h.w163620 _ γ 1 τ σ (O.1 ψ)).2
  · by_cases hj : w949631 τ = w949631 σ
    · simp [hj]
    · rw [hrel τ hτ hj, mul_assoc]

theorem w699184.prod_eq (w513829 : w871048) (H : w778826 t N₀ m₀ c F) (O : w038703 V t) {L₀ L₁ : ι → ℂ} (w407711 : ∀ ψ, w021741 p (w200429 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, w021741 p (w186346 c N₀ (V ψ)) (L₁ ψ)) (hU : w915736 t c N₀)
    (h : w699184 c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ) :
    ∏ ψ, R (V ψ) τ₁ τ₂ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ w927908 k,
          (w949631 τ₁ - w949631 (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * w566972 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  refine v674023 (w392829 fun ψ hψ =>
    (w778843 h (O.1 ψ) τ₁).2) (mdifferentiable_const.mul
      (w392829 fun k hk => w392829 fun x hx => ?_))
    ((w417468 w513829 H O w407711 hu₁ hU h).mono fun σ hσ => hσ τ₁) τ₂
  simp only [w927908, Finset.mem_Icc, Finset.mem_filter] at hk hx
  exact (mdifferentiable_const.sub (w435115.comp (w799447 _
    (Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)) (Nat.zero_lt_of_lt hx.2.2)))).pow _

private theorem w049613 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    w335448 c (ψ * g.1.map ((↑) : ℤ → ZMod p)) (X * g.1) = w335448 c ψ X := by
  classical
  have hiff : (∃ (k : ℤ) (u : SL(2, ℤ)), X * g.1 = (p * k) • u.1) ↔
      ∃ (k : ℤ) (u : SL(2, ℤ)), X = (p * k) • u.1 := by
    constructor
    · rintro ⟨k, u, hu⟩
      refine ⟨k, u * g⁻¹, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.smul_mul, ← hu, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, u * g, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]⟩
  obtain ⟨-, -, -, -, -, -, -, hinv, -⟩ := H.2.2 ψ hψ
  have h1 := hinv 1 (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) (-X.det)
    (X.map ((↑) : ℤ → ZMod p))
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, v167553.v403630] at h1
  have w428092 : (X * g.1).map ((↑) : ℤ → ZMod p) =
      X.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  unfold w335448
  rw [Matrix.det_mul, g.2, mul_one, w428092]
  exact if_congr hiff rfl h1

private theorem w660610 (H : w778826 t N₀ m₀ c F) (O : w038703 V t) (x : ℕ × ℕ × ℕ)
    (g : SL(2, ℤ)) :
    ∑ ψ, w335448 c (V ψ) (w052876 x * g.1) =
      w566972 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
  have hadj : (!![(x.1 : ℤ), x.2.1; 0, x.2.2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      w052876 x := by
    simp [w052876, Matrix.adjugate_fin_two_of]
  let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
  unfold w566972
  rw [hadj]
  symm
  obtain ⟨e, he⟩ := O.2 1 u
  refine Fintype.sum_equiv e _ _ fun ψ => ?_
  rw [he, Matrix.SpecialLinearGroup.coe_one, v167553.v403630]
  exact (w049613 H (O.1 ψ) _ g).symm

private theorem w586201 (w513829 : w871048) (hS : w579688) (H : w778826 t N₀ m₀ c F) (O : w038703 V t)
    (τ₁ τ₂ : ℍ) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, w891620 X τ₁ τ₂ ∧ -X ∉ s) ∧
      ∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ w927908 k,
        (24 * w566972 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat *
          (if w949631 (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = w949631 τ₁ then w210149 τ₁ else 0) =
      ∑ ψ,
        (24 * ∑ X ∈ s, w335448 c (V ψ) X).toNat := by
  classical
  choose G hG hcard using fun x : ℕ × ℕ × ℕ =>
    w535394 w513829 hS τ₁ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))
  let I : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) :=
    (Finset.Icc 1 m₀).sigma fun k => (w927908 k).sigma G
  let f : (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => w052876 i.2.1 * i.2.2.1
  have hI : ∀ i ∈ I, 0 < i.2.1.1 ∧ i.2.1.2.1 < i.2.1.2.2 ∧ i.2.1.1 * i.2.1.2.2 = i.1 ∧
      i.2.2 ∈ G i.2.1 := by
    intro i hi
    simp only [I, Finset.mem_sigma, w927908, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hk, -⟩, ⟨-, hx, hb⟩, hg⟩ := hi
    exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx; omega, hb, hx, hg⟩
  have w120650 : ∀ i ∈ I, w891620 (f i) τ₁ τ₂ := fun i hi =>
    w980779 (hI i hi).1 (Nat.zero_lt_of_lt (hI i hi).2.1) (hG _ _ (hI i hi).2.2.2).1
  have hinj : Set.InjOn f I := by
    rintro ⟨k, x, g⟩ hi ⟨k', x', g'⟩ hi' h
    obtain ⟨ha, hb, hk, -⟩ := hI _ hi
    obtain ⟨-, hb', hk', -⟩ := hI _ hi'
    obtain ⟨rfl, rfl⟩ := w558355 ha hb hb' h
    obtain rfl : k = k' := hk.symm.trans hk'
    rfl
  refine ⟨I.image f, fun X hX => ?_, ?_⟩
  · obtain ⟨⟨k, x, g⟩, hi, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨w120650 _ hi, fun hc => ?_⟩
    obtain ⟨⟨k', x', g'⟩, hi', h⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hb, -, hg⟩ := hI _ hi
    obtain ⟨ha', hb', -, hg'⟩ := hI _ hi'
    have h' : w052876 x' * g'.1 = w052876 x * (-g).1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg]
      exact h
    obtain ⟨rfl, rfl⟩ := w558355 ha' hb' hb h'
    exact (hG _ _ hg).2 hg'
  have hpos : ∀ ψ : ι, (V ψ).w231743 t → ∀ i ∈ I, 0 ≤ w335448 c (V ψ) (f i) := fun ψ hψ i hi =>
    (w718827 H hψ (w120650 i hi).1).1
  apply Nat.cast_injective (R := ℤ)
  have hR : ∀ ψ ∈ Finset.univ,
      ((24 * ∑ X ∈ I.image f, w335448 c (V ψ) X).toNat : ℤ) =
        ∑ i ∈ I, 24 * w335448 c (V ψ) (f i) := by
    intro ψ hψ
    rw [Finset.sum_image hinj, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (hpos ψ (O.1 ψ)))), Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hR, Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  have w220495 : ∀ g ∈ G x, ∑ ψ,
      24 * w335448 c (V ψ) (f ⟨k, x, g⟩) =
        ((24 * w566972 c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℤ) := by
    intro g hg
    have hi : (⟨k, x, g⟩ : Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) ∈ I := by
      simp only [I, Finset.mem_sigma]
      exact ⟨hk, hx, hg⟩
    rw [← w660610 H O x g, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun ψ hψ => hpos ψ (O.1 ψ) _ hi)), Finset.mul_sum]
  rw [Finset.sum_congr rfl w220495, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem w868919 (H : w778826 t N₀ m₀ c F) (hy : t.2 ≤ p ^ (4 - t.1)) (hψ : ψ.w231743 t) :
    ∃ L, ‖L‖ ≤ p ^ (12 * (2 * N₀) + 12 * (10 ^ 6 * N₀)) ∧ w021741 p (w186346 c N₀ ψ) L := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨L, a, e⟩ := w385006 1 c N₀ ψ
  refine ⟨_, ?_, (w021741.const (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne'))).mul e⟩
  rw [norm_mul, norm_pow, Complex.norm_natCast, pow_add]
  gcongr
  · exact Nat.one_le_cast.2 hp
  have := (H.2.2 ψ hψ).2.2.2.2.2.1 (w939442 0 none ![1, 0]) (w120917 (by simp) _).1.2 (w120917 (by simp) _).1.1
  have y : (t.2 : ℝ) / p ^ (4 - t.1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity)
  rw [w220534, Int.toNat_le, ← Int.cast_le (R := ℝ), this]
  unfold wt
  push_cast
  rw [mul_comm (2 : ℝ) N₀]
  gcongr
  split_ifs <;> simp <;> linarith

def w059429 (ψ : v167553 p) (z : SL(2, ZMod p) × SL(2, ZMod p)) : v167553 p := (z.1⁻¹).1 * ψ * z.2.1

theorem w573963 (hψ : ψ.w231743 t) : w038703 (w059429 ψ) t :=
  ⟨fun z => (hψ.left (by rw [(z.1⁻¹).2]; simp)).right (by rw [z.2.2]; simp), fun g h =>
    ⟨(Equiv.mulRight g⁻¹).prodCongr (Equiv.mulRight h), fun z => by
      rw [v167553.w422388 g.1, w059429, w059429, v167553.w422388, v167553.w422388]; exact (congrArg₂ (v481252 · · ψ) (by simp) rfl).trans (v167553.w064418 _ _ _ _ _).symm⟩⟩

theorem w699184.w702687 (h : w699184 c m₀ N₀ t A r b β n m R) (H : w778826 t N₀ m₀ c F)
    (hy : t.2 ≤ p ^ (4 - t.1)) (hU : w915736 t c N₀) (hψ : ψ.w231743 t) (τ₁ τ₂ : ℍ) : ∃ s : Finset w935529,
      (∀ X ∈ s, w891620 X τ₁ τ₂) ∧ v121985 (R ψ τ₁) τ₂ ≤ (24 * ∑ X ∈ s, w335448 c ψ X).toNat := by
  have O := w573963 hψ
  obtain ⟨s, hs, hsum⟩ := w586201 w793698.1 w793698.2.2.2.2.2 H O τ₁ τ₂
  choose L₀ _ w407711 using fun z => w385006 0 c N₀ (w059429 ψ z)
  choose L₁ _ hu₁ using fun z => w868919 H hy (O.1 z)
  have w728137 := w191909 Finset.univ (fun z (w : ℂ) => R (w059429 ψ z) τ₁ (ofComplex w)) τ₂
    fun z _ => h.w623620 (O.1 z) τ₁ _ τ₂.im_pos
  simp only [h.prod_eq w793698.1 H O w407711 hu₁ hU τ₁] at w728137
  rw [w179029 w793698.2.1 τ₁ τ₂ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun z _ => (w407711 z).w313990)
    (Finset.prod_ne_zero_iff.2 fun z _ => (hu₁ z).w313990)), hsum] at w728137
  have := w271622 _ _ (fun z => (24 * ∑ X ∈ s, w335448 c (w059429 ψ z) X).toNat) (Finset.mem_univ 1)
    (fun z _ => h.w491430 w998910 H (O.1 z) τ₁ τ₂ s hs) w728137.ge
  exact ⟨s, fun X a => (hs X a).1, by simpa [w059429, v121985] using this⟩

end w461327.E
