module

public import P.M09698
public import P.M37812
public import P.M17259
public import P.M70893

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

def w019855 (g : w566519) (i₀ kl w202795 : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp (((i₀ + w202795 : ℕ) : ℝ) * g.η))

variable {w : w883580.w178017} in
def w453656 {sc' : w816080} {κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)] {a : ℕ → ℝ → ℝ≥0}
    (ϖ : ℝ≥0) (R' : ℕ) (K : ∀ i, w.w514595 sc' (Q' i) a) : w889322 w (w231710 (κ := κ) Q') :=
  v477383.w145985 (5 * m) (w966174 ϖ R' fun v => w117314 (κ := κ) K v)

private theorem w361143 {ω : v052466} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.v820467 Y ζ) (hζ : ζ ≤ ζ') : ω.v820467 Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem w622654 {c k j : ℕ} {sc : w816080} {g : w566519} {T : ℝ} (hW : w386538 c sc g T) (w857782 : 1 ≤ T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : w386538 j sc g (T ^ k) := by
  obtain ⟨hK, w491383, w874779, hlo, hΛ, w178579, w223238, w594193⟩ := hW
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w320978 : 1 ≤ g.β * T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w414016 : T ≤ T ^ k := le_self_pow₀ w857782 (by omega)
  have w462571 : (T ^ k) ^ j ≤ T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ w857782 hkj
  have hb : (g.β * T ^ k) ^ j ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ^ k ≤ (g.β * T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by omega)) (by positivity)
    calc (g.β * T ^ k) ^ j ≤ ((g.β * T) ^ k) ^ j := pow_le_pow_left₀ (by positivity) h1 j
      _ = (g.β * T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ (g.β * T) ^ c := pow_le_pow_right₀ w320978 hkj
  refine ⟨hK.trans w414016, w491383.trans w414016, w462571.trans w874779, hb.trans hlo, hb.trans hΛ, w178579,
    w361143 w223238 (inv_anti₀ (by positivity) w462571), w594193⟩

private theorem w023393 {n m : ℕ} {Y X : ℝ} (hm : m ≤ n) (hX : 0 ≤ X) (h : n * Real.log Y ≤ X) :
    m * Real.log Y ≤ X := by
  rcases le_or_gt 0 (Real.log Y) with hY | hY
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY).trans h
  · have h0 : (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
    linarith

private def w387122 (sc : w816080) (m k : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k)
    (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4) (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : w816080 :=
  { sc with
    n := m
    w098468 := h1
    w746105 := w023393 hm (by linarith [sc.w487912]) sc.w746105
    e := (sc.T ^ k)⁻¹
    w126749 := inv_pos.2 (pow_pos (by linarith [sc.w487912]) k)
    w174030 := by
      rw [one_div]
      exact inv_anti₀ (by linarith [sc.w487912]) (le_self_pow₀ (by linarith [sc.w487912]) (by omega))
    w840497 := hτ
    w659948 := hΛ }

private theorem w760999 {c j k m : ℕ} {sc : w816080} {g : w566519} (h : w579524 c sc g) (hj : j ≤ c) (hjk : j ≤ k)
    (w290856 : 20 ≤ k) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k) (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4)
    (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : w579524 j (w387122 sc m k h1 hm hk hτ hΛ) g := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨w957931, w981415, -⟩ := h.w350050
  obtain ⟨⟨⟨-, w665466⟩, hW⟩, w619423, w927028, -⟩ := h
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans sc.w935568
  have he : (sc.T ^ k)⁻¹ ≤ (sc.T ^ j)⁻¹ := inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 hjk)
  have w453462 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := w023393 hm (Real.rpow_nonneg w404670.le _) w981415
  have w904120 : (sc.T ^ k)⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg w404670.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 w290856)
  exact ⟨⟨⟨he, w665466⟩, w386538.w635123 hW w857782 hj⟩, (pow_le_pow_right₀ w813904 hj).trans w619423,
    (pow_le_pow_right₀ w417284 hj).trans w927028, ⟨w957931, w453462, w904120⟩⟩

private theorem w156793 (g : w566519) (i₀ kl w202795 : ℕ) : w820556.w019855 g i₀ kl w202795 = w019855 g i₀ kl w202795 := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.w890138.le)) g.w751549.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + w202795)
  unfold w820556.w019855 w019855
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, w566519.w158275, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

theorem w746180 (hH : w416668) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519),
    w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    (∀ (α : w536022 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.w514595 sc Q₀ (w437361 g i₀ kl w202795 α))) →
    ∀ w223642 : ℝ, Real.log w223642 ≤ Θ ^ 2 →
    ∃ (R' : ℕ) (sc' : w816080) (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 ∧
      w579524 c' sc' g ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.n = m ∧
      w518834 ((g.β * sc.T) ^ c') Q' ∧ (∀ i, w223642 * (g.β * sc.T) ^ c' ≤ Q' i) ∧
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧ (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      Nonempty (∀ α : w536022 κ m, w.w514595 sc (Q' α.2) (w437361 g i₀ kl w202795 α)) ∧
      Nonempty (∀ i, w.w514595 sc' (Q' i)
        (Cone.w398937 sc'.n ((w019855 g i₀ kl w202795).indicator fun _ => (1 : ℝ≥0)))) ∧
      ∃ B : w131897 → w231710 (κ := κ) Q', w369767 B := by
  obtain ⟨w563263, w175595, w513829⟩ := w820556.w188763 hH c'
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 3000 * (w175595 + c' + 21) * (w175595 + 1) := ⟨_, rfl⟩
  have hD : 3000 * (w175595 + c' + 21) ≤ c := by
    rw [hc]
    exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have w860707 : (w175595 + c' + 20) * w175595 ≤ c := by
    have hA : (w175595 + c' + 21) * (w175595 + 1) ≤ c := by
      rw [hc, mul_assoc]
      exact le_mul_of_one_le_left (Nat.zero_le _) (by norm_num)
    exact (Nat.mul_le_mul (by omega) (by omega)).trans hA
  clear hc
  have w504513 : (w175595 + c' + 20 + 1) * 20 ≤ c := by linarith
  refine ⟨w563263 + 1, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS w131380 w223642 w279686
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hW := hE.w654594.2
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w320978 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans sc.w935568
  have w736210 : (0 : ℝ) < sc.G := by linarith
  have hm1 : 1 ≤ m := hS.w562341
  have hmn : m ≤ sc.n := hS.w340158.trans hS.r_le_n
  have w578897 : 1 ≤ w175595 + c' + 20 := by omega
  have w630199 : sc.T ^ (w175595 + c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w682459 : sc.e ≤ (sc.T ^ (w175595 + c' + 20))⁻¹ := hE.w654594.1.1.trans (inv_anti₀ (pow_pos w404670 _) w630199)
  have hτ' : sc.τ ≤ ((sc.T ^ (w175595 + c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.w840497.trans (pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le)
      (div_le_div_of_nonneg_right w682459 w404670.le) 4)
  have w827815 : (sc.G / (sc.T ^ (w175595 + c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have h1 : sc.G * sc.T ^ (w175595 + c' + 20) ≤ sc.G ^ (w175595 + c' + 20 + 1) := by
      rw [show sc.G ^ (w175595 + c' + 20 + 1) = sc.G * sc.G ^ (w175595 + c' + 20) from pow_succ' _ _]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w404670.le sc.w935568 _) w736210.le
    calc (sc.G / (sc.T ^ (w175595 + c' + 20))⁻¹) ^ 20 = (sc.G * sc.T ^ (w175595 + c' + 20)) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G ^ (w175595 + c' + 20 + 1)) ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
      _ = sc.G ^ ((w175595 + c' + 20 + 1) * 20) := (pow_mul _ _ _).symm
      _ ≤ sc.G ^ c := pow_le_pow_right₀ w417284 w504513
      _ ≤ sc.ω.Λ := hE.w659948
  have w771924 : w579524 w175595 (w387122 sc m (w175595 + c' + 20) hm1 hmn w578897 hτ' w827815) g :=
    w760999 hE (by omega) (by omega) (by omega) hm1 hmn w578897 hτ' w827815
  have w131366 : w579524 c' (w387122 sc m (w175595 + c' + 20) hm1 hmn w578897 hτ' w827815) g :=
    w760999 hE (by omega) (by omega) (by omega) hm1 hmn w578897 hτ' w827815
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have hε0 := hS.ε_pos
  have w186227 : (1 : ℝ) ≤ ((w563263 + 1 : ℕ) : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    push_cast
    linarith [(Nat.cast_nonneg w563263 : (0 : ℝ) ≤ w563263), hS.w421817]
  have hS' : w991617 w563263 w175595 (w387122 sc m (w175595 + c' + 20) hm1 hmn w578897 hτ' w827815) g ε Θ m κ m N ϖ i₀ kl w202795 := by
    refine ⟨hS.ε_pos, hS.w421817, hS.w551512, hS.w219194, le_rfl, hm1, le_rfl, ?_, hS.w823281, hS.w649033, hS.w767261,
      hS.w076532, ?_, ?_, hS.w585913, hS.w242219, hS.w631386, hS.w510850, hS.w875444, ?_, hS.w701021⟩
    · exact (Nat.cast_le.mpr hS.w340158).trans hS.r_le
    · have h := hS.w655083
      push_cast at h
      linarith
    · exact (pow_le_pow_right₀ w650868 (by omega)).trans hS.w241964
    · refine le_trans ?_ hS.w265841
      have w819175 : 0 ≤ (w563263 : ℝ) / ε := div_nonneg (Nat.cast_nonneg _) hε0.le
      have w491196 : (w563263 : ℝ) / ε ≤ ((w563263 + 1 : ℕ) : ℝ) / ε :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hε0.le
      have h1 : ((w563263 : ℝ) / ε) ^ m ≤ (((w563263 + 1 : ℕ) : ℝ) / ε) ^ r :=
        (pow_le_pow_left₀ w819175 w491196 m).trans (pow_le_pow_right₀ w186227 hS.w340158)
      exact mul_le_mul h1 (pow_le_pow_right₀ w857782 (by omega)) (by positivity) (by positivity)
  have w134156 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have w423507 : (0 : ℝ) < Θ := by linarith
    have hl : (c : ℝ) * Real.log Θ ≤ Real.log sc.T := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos w423507 _) hS.w241964
    have w691835 : 0 ≤ Real.log Θ := Real.log_nonneg w650868
    have hc3 : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by linarith)
    have w078760 := mul_le_mul_of_nonneg_right hc3 w691835
    rw [Real.rpow_def_of_pos w404670, ← Real.exp_log (pow_pos w423507 3), Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have w091327 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 := by
    have h4 : 4 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ, hS.w076532]
    rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
    · have w394628 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.w340158).trans hS.r_le
      have h2 : (m : ℝ) * Real.log sc.Y ≤ Θ ^ 2 := by
        rw [sq]
        exact mul_le_mul w394628 hS.w767261 hY (by linarith)
      linarith
    · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
      have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
      linarith
  have w284395 : w386538 w175595 sc g (sc.T ^ (w175595 + c' + 20)) := w622654 hW w857782 w578897 w860707
  have hb : (g.β * sc.T ^ (w175595 + c' + 20)) ^ w175595 ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (w175595 + c' + 20) ≤ (g.β * sc.T) ^ (w175595 + c' + 20) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by omega)) (by positivity)
    calc (g.β * sc.T ^ (w175595 + c' + 20)) ^ w175595 ≤ ((g.β * sc.T) ^ (w175595 + c' + 20)) ^ w175595 :=
          pow_le_pow_left₀ (by positivity) h1 w175595
      _ = (g.β * sc.T) ^ ((w175595 + c' + 20) * w175595) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ w320978 w860707
  have w242877 : sc.τ ≤ ((sc.T ^ (w175595 + c' + 20)) ^ w175595)⁻¹ := by
    have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [one_div]; exact inv_le_one_of_one_le₀ w857782)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.w126749.le w857782
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.w126749.le w404670.le) (h1.trans he1) (by norm_num)
    have h3 : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (w175595 + c' + 20)) ^ w175595)⁻¹ := by
      rw [← pow_mul]
      exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 w860707)
    exact sc.w840497.trans (h2.trans (h1.trans (hE.w654594.1.1.trans h3)))
  obtain ⟨Q', w307765, hQR, w328297, w109546, w430553, ⟨w961230⟩, R', hR1, w043364⟩ :=
    w513829 w (w387122 sc m (w175595 + c' + 20) hm1 hmn w578897 hτ' w827815) g w771924 ε Θ m κ m N ϖ i₀ kl w202795 hS' w091327
      (by show w386538 w175595 sc g ((sc.T ^ (w175595 + c' + 20))⁻¹)⁻¹; rw [inv_inv]; exact w284395)
      (by show (g.β * ((sc.T ^ (w175595 + c' + 20))⁻¹)⁻¹) ^ w175595 ≤ sc.G; rw [inv_inv]; exact hb.trans hE.w641148)
      (by show sc.τ ≤ ((((sc.T ^ (w175595 + c' + 20))⁻¹)⁻¹) ^ w175595)⁻¹; rw [inv_inv]; exact w242877)
      w223642 w279686
  have w404398 : ∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (w109546 i).trans (half_le_self (Real.rpow_nonneg w404670.le _))
  obtain ⟨B, -, -, hB, -⟩ := w945056 (w231710 (κ := κ) Q') ∅
  refine ⟨R', w387122 sc m (w175595 + c' + 20) hm1 hmn w578897 hτ' w827815, Q', w307765, hR1, w043364, w131366, rfl, rfl, rfl, rfl, w430553, ?_,
    w328297, w109546, ?_, ?_, B, hB⟩
  · intro i
    have w300150 : (0 : ℝ) ≤ (g.β * sc.T) ^ c' := pow_nonneg (by positivity) c'
    calc w223642 * (g.β * sc.T) ^ c' ≤ max 1 w223642 * (g.β * sc.T) ^ c' :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) w300150
      _ ≤ Q' i := hQR i
  · exact ⟨fun α => (w131380 α (Q' α.2) (w328297 _) (w404398 _)).some⟩
  · rw [← w156793 g i₀ kl w202795]
    exact ⟨w961230⟩

end w920300.Filter
