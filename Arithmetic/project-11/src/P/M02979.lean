import P.M56624
import P.M75062
import P.M91861

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w466854

open w357961 w357961.w075803 w903466 w403962.w982958

def w102547 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w954849 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ}
        (S : w361980 d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    w222001 S b J t → w799988 n b C S.w888671 J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ))
        → A.w152852 y →
        w660772 S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.v732368 s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.w247197 S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.v368323 s) ≤ J ^ 2 ∧
        ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      w660772 S (w626543 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.v368323 s) (e + 1 + S.lam *
          √(n / k))
          (p - π') (m + J ^ 5)

private lemma w309428 {J : ℝ} (w513829 : 0 ≤ J) (j : ℕ) :
    J ^ ((j : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul w513829]
  ring_nf

private lemma w754256 {k D c P L u : ℝ} (hu : 20 ≤ u) (w532320 : 0 ≤ k) (hk : k ≤ u)
    (hD : D ≤ u ^ 25) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 2) (w262360 : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 2) : k * D + c * P ^ 2 * L ≤ u ^ 30 := by
  have h1 : k * D ≤ u ^ 26 := calc
    k * D ≤ k * u ^ 25 := by gcongr
    _ ≤ u * u ^ 25 := by gcongr
    _ = u ^ 26 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 8 := calc
    c * P ^ 2 * L ≤ u * (u ^ 2) ^ 2 * (2 * u * u ^ 2) := by gcongr
    _ = 2 * u ^ 8 := by ring
  have h3 : 3 * u ^ 29 ≤ u ^ 30 := by rw [pow_succ' u 29]; gcongr; linarith
  have h4 : u ^ 26 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 8 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma w326524 {T P h u : ℝ} (hu : 20 ≤ u) (hT : T ≤ u ^ 30) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hh : h ≤ u ^ 30) : T + P ^ 2 * h ≤ u ^ 40 := by
  have h1 : P ^ 2 * h ≤ u ^ 34 := calc
    P ^ 2 * h ≤ P ^ 2 * u ^ 30 := by gcongr
    _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    _ = u ^ 34 := by ring
  have h2 : 2 * u ^ 39 ≤ u ^ 40 := by rw [pow_succ' u 39]; gcongr; linarith
  have h3 : u ^ 30 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : u ^ 34 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma w865472 {k P T η u : ℝ} (hu : 20 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hT : T ≤ u ^ 30) (hη : η = (u ^ 40)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 30) ≤ u ^ 100 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * P * T / η ≤ 4 * u ^ 72 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 40 ≤ 4 * P * u ^ 30 * u ^ 40 := by gcongr
      _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
      _ = 4 * u ^ 72 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 30) ≤ 8 * u ^ 31 := calc
    2 * (k + 1) * (2 * u ^ 30) ≤ (4 * u) * (2 * u ^ 30) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 31 := by ring
  have h3 : 12 * u ^ 99 ≤ u ^ 100 := by rw [pow_succ' u 99]; gcongr; linarith
  have h4 : u ^ 72 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 31 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma w266498 {k e r μ lam n : ℝ} (hk : 1 ≤ k) (hr : r ≤ 1) (w605702 : 0 ≤ lam)
    (hμ : 2 * μ ≤ lam ^ 2 * n) : (k * e + √r) / k + √(2 * μ / k) ≤ e + 1 + lam * √(n / k) := by
  have w532320 : 0 < k := by linarith
  have h1 : (k * e + √r) / k ≤ e + 1 := by
    rw [div_le_iff₀ w532320]
    nlinarith [Real.sqrt_le_one.mpr hr]
  have h2 : √(2 * μ / k) ≤ lam * √(n / k) := calc
    √(2 * μ / k) ≤ √(lam ^ 2 * (n / k)) := by rw [← mul_div_assoc]; gcongr
    _ = lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq w605702]
  linarith

theorem w295402 : w102547 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
    hD hs w082701
  obtain ⟨w532320, w666504⟩ := hk
  have w632629 : (0 : ℝ) ≤ J := by linarith [hB.w310904]
  have w579674 : (20 : ℝ) ≤ t := by linarith [hB.w959163.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have w038255 : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg w632629 _
  have w462571 (j : ℕ) : J ^ ((j : ℝ) / 20) = u ^ j := w309428 w632629 j
  have w149917 : J = u ^ 20 := by rw [← w462571]; norm_num
  have w619423 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
    rw [← pow_mul, ← pow_mul, mul_comm, ← w149917]; exact hB.w845750
  have w802162 : t ^ (b + 30) ≤ u ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp w619423
  have htu : t ^ 25 ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num : (20 : ℕ) ≠ 0)).mp ?_
    calc (t ^ 25) ^ 20 ≤ (t ^ (b + 30)) ^ 10 := by
          rw [← pow_mul, ←
              pow_mul]; exact pow_le_pow_right₀ w038255 (by linarith [hB.w376248])
      _ ≤ (u ^ 2) ^ 10 := w619423
      _ = u ^ 20 := by ring
  have w654578 (j : ℕ) (hj : j ≤ 25) : t ^ j ≤ u := (pow_le_pow_right₀ w038255 hj).trans htu
  have w814052 : (20 : ℝ) ≤ u := by linarith [w654578 1 le_add_self, pow_one t]
  have w513829 : u ≤ J := by rw [w149917]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := w666504.trans (w654578 9 (by norm_num))
  have w774246 : (H : ℝ) ≤ u := hH.trans (w654578 10 (by norm_num))
  have w615223 : (k : ℝ) * ρ ≤ u ^ 2 := calc
    (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) := by gcongr
    _ ≤ t ^ (b + 30) := by rw [← pow_add]; exact pow_le_pow_right₀ w038255 (by omega)
    _ ≤ u ^ 2 := w802162
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← w462571]; norm_num
  have hts' : ht s ≤ u ^ 30 := h32 ▸ w082701
  have w446516 : F.w247197 S ≤ u ^ 30 := by
    refine w754256 w814052 (by positivity) hku ?_ (hN.w888671.trans (w654578 2 (by norm_num)))
      (by positivity) w615223 (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    · exact hD.trans (by rw [← w462571]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h32 ▸ w446516, ?_, ?_, ?_⟩
  ·
    rw [show J ^ 2 = u ^ 40 by rw [w149917]; ring]
    exact (w080960 F S s hy hs).2.2.2.trans (w326524 w814052 w446516 (by positivity) w615223 hts')
  · rw [show J ^ (1 / 10 : ℝ) = u ^ 2 by rw [← w462571]; norm_num]
    exact_mod_cast w615223
  have w269587 : u ^ 200 ≤ S.w475238 :=
      by rw [show u ^ 200 = J ^ 10 by rw [w149917]; ring]; exact hN.w475238
  have w551070 : 20 * u ≤ u ^ 200 := calc
    20 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.w475238 ∧ 2 * H < S.w475238 := by
    constructor
    · exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.w475238 by push_cast; linarith)
    · exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.w475238 by push_cast; linarith)
  have hT : ht s + Real.log (H + 1) ≤ 2 * u ^ 30 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, w149917, inv_pow, ← pow_mul]
  refine w260491 S _ _ _ _ _ _ _ _ _
    (w692270 F S s a e p m _ hn hαγ hL hy hR hI w532320 hp hs hT).1 ?_ le_rfl ?_
  ·
    refine w266498 (Nat.one_le_cast.mpr w532320) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 2 ≤ u ^ 3 := by rw [pow_succ' u 2]; gcongr; linarith
      have : u ^ 3 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (hN.w249695 k _ (hku.trans w513829) (by positivity)
        (ha.trans ((w654578 3 (by norm_num)).trans w513829))).2
      have w749115 := (w892518 n S.κ _ _ S.w963999 hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := hN.w001460
      have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
        gcongr; nlinarith
      have : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := by gcongr; linarith
      linarith [mul_nonneg w143865 (sq_nonneg (S.lam : ℝ))]
  ·
    rw [show J ^ 5 = u ^ 100 by rw [w149917]; ring]
    linarith [w865472 w814052 hku (by positivity) w615223 w446516 hη]

end w403962.w466854
