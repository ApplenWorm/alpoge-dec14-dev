module

public import P.M07498
public import P.M10330
public import P.M93668
public import P.M54430
public import P.M87313
public import P.M64312
public import P.M21169
public import P.M42563

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492
variable (w : w178017) {ω : v052466} {n : ℕ} {T w139207 lo hi w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (c : Fin k → ℤ) (D : w904492.v999155 w.A.M k)

private theorem w501326 {T w139207 lo : ℝ} (hT : 100 ≤ T) (w342570 : 100 ≤ w139207) (hlo : 1 ≤ lo)
    (w580945 : lo ≤ w139207) {Γ : Type} {Y : w131897 → Γ} (hY : Loc Y) (hH : w357961.w080701.H Y ≤ 2 * T) :
    ∃ x' : w.A.M.F, w.A.w152852 x' ∧ w327685 x' (w280600 w139207 T) ∧
      dist x' (lo.toNNReal • w851296 w.A.tow058570 Y) ≤ 3 ∧ w.d.D x' ≤ 2000 * w139207 * (2 * T + 1) ∧
      w225675 x' ≤ w139207 * √(2 * T) + 3 ∧ ∀ P, dist (w.A.w420401 P x') (lo.toNNReal • w851296 (w.A.res P) Y) ≤ 3 := by
  have w404670 : (0 : ℝ) < T := by linarith
  have w344415 : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith
  have w837062 : w357961.w080701.H Y ≤ √(2 * T) ^ 2 := by rw [w344415]; exact hH
  have w473607 : 0 < √(2 * T) * lo := by positivity
  have w463900 : Real.log (√(2 * T) * lo) ≤ √(2 * T) * lo - 1 := Real.log_le_sub_one_of_pos w473607
  have hceil : w139207 ^ 2 * T ^ 2 ≤ (w280600 w139207 T : ℝ) := Nat.le_ceil _
  have hR₀ : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) + 3 ≤ (w280600 w139207 T : ℝ) := by
    have h1 : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) ≤ lo * 20 * √(2 * T) * (√(2 * T) * lo) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    have h2 : lo * 20 * √(2 * T) * (√(2 * T) * lo) = 40 * lo ^ 2 * T := by nlinarith
    have h3 : lo ^ 2 ≤ w139207 ^ 2 := by nlinarith
    have h4 : 40 * w139207 ^ 2 * T + 3 ≤ w139207 ^ 2 * T ^ 2 := by
      have w414016 : 40 * T + 1 ≤ T ^ 2 := by nlinarith
      have w347809 : 3 ≤ w139207 ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left w414016 (sq_nonneg w139207)
      nlinarith
    nlinarith
  obtain ⟨y, hyf, hyI, w492350, w590547, w883883⟩ :=
    w729544 (A := w.A) (d := w.d) w.w727006 hY hσ w837062 hlo hR₀
  have w971163 : (lo.toNNReal : ℝ) = lo := Real.coe_toNNReal _ (by linarith)
  refine ⟨y, hyf, hyI, w590547, ?_, ?_, w883883⟩
  · have w941848 : √(2 * T) + 1 ≤ 2 * T := by nlinarith
    have : lo * √(2 * T) + lo + 1 ≤ w139207 * (2 * T + 1) := by nlinarith
    nlinarith
  · have hn : w225675 (lo.toNNReal • w851296 w.A.tow058570 Y) ≤ w139207 * √(2 * T) := by
      rw [w903466.w889675, w971163]
      have hF : w225675 (w851296 w.A.tow058570 Y) ^ 2 = w357961.w080701.H Y := w761826 hY
      have hF0 : 0 ≤ w225675 (w851296 w.A.tow058570 Y) := w903466.w603083 _
      have hFs : w225675 (w851296 w.A.tow058570 Y) ≤ √(2 * T) := by
        rw [← Real.sqrt_sq hF0]
        exact Real.sqrt_le_sqrt (by rw [hF]; exact hH)
      exact mul_le_mul w580945 hFs hF0 (by linarith)
    have w631905 := dist_triangle y (lo.toNNReal • w851296 w.A.tow058570 Y) 0
    simp only [w225675] at w631905 hn ⊢
    linarith

private theorem w954468 {m : ℕ} (w806956 : w904492.v999155 w.A.M m) (cs : Fin m → ℤ) (hg : ∀ v, w806956.g v = w320320 (cs v))
    (hfin : ∀ v, w.A.w152852 (w806956.z v)) {T : ℝ} (w463900 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : v746865.w494126 w.A m, E.tov999155 = w806956 ∧ (∀ v, E.w858857 v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let w858857 : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let w448691 : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨v746865.w494126.mk w806956 w858857 ?_ ?_ hfin w448691 ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [w858857, w320320, w837720]
  · intro v
    simp [w858857, Matrix.det_fin_two]
  · intro v
    unfold v232916
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have w573381 : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [w858857] <;> omega
  · simp [w448691]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | w713276
    · rw [h0, Finset.sup_empty]
      simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
      positivity
    · obtain ⟨v, -, w573381⟩ := Finset.exists_mem_eq_sup _ w713276 (fun v => (cs v).natAbs)
      rw [w573381]
      have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [h1]
      exact w463900 v

private theorem w371602 {m k : ℕ} (E : v746865.w494126 w.A m) (hm : m ≤ k + 1) {R B T : ℝ} {ω : v052466}
    (hT : 100 ≤ T) (hR1 : 1 ≤ R) (w666257 : ∀ v, (E.R v : ℝ) ≤ R) (w675665 : ∀ v, w.d.D (E.z v) ≤ B + 2000 * R * (2 * T + 1))
    (hB : 0 ≤ B) (hH : 1 ≤ E.H) (w700731 : Real.log E.H ≤ T ^ 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) : 2 * w250505 w.d E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = R + B + T + 100 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * Y := ⟨_, rfl⟩
  rw [← hY, ← hX] at hΛ
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w053764 : 100 ≤ Y := by linarith
  have hYX : Y ≤ X := by rw [hX]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have w377340 : 100 ≤ X := by linarith
  have w437185 : 0 < X := by linarith
  have hm' : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hm
  have w012985 : (k : ℝ) + 1 ≤ X := by
    calc (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      _ ≤ ((k : ℝ) + 2) * Y := le_mul_of_one_le_right (by linarith) (by linarith)
      _ = X := hX.symm
  have w835017 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have w766740 : (E.w492462 : ℝ) = ∑ v, (E.R v : ℝ) := by
    simp [w904492.v999155.w492462]
  have w181890 : (E.w492462 : ℝ) ≤ X := by
    calc (E.w492462 : ℝ) = ∑ v, (E.R v : ℝ) := w766740
      _ ≤ ∑ _v : Fin m, R := Finset.sum_le_sum fun v _ => w666257 v
      _ = m * R := by simp
      _ ≤ ((k : ℝ) + 1) * Y := mul_le_mul hm' (by linarith) (by linarith) (by linarith)
      _ ≤ ((k : ℝ) + 2) * Y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = X := hX.symm
  have hc0 : 0 ≤ B + 2000 * R * (2 * T + 1) := by positivity
  have w797787 : B + 2000 * R * (2 * T + 1) ≤ Y ^ 4 := by
    have hTY : 2 * T + 1 ≤ 3 * Y := by linarith
    have h1 : 2000 * R * (2 * T + 1) ≤ 2000 * Y * (3 * Y) :=
      mul_le_mul (by linarith) hTY (by linarith) (by positivity)
    have h3 : (10000 : ℝ) ≤ Y ^ 2 := by
      calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ Y ^ 2 := pow_le_pow_left₀ (by norm_num) w053764 2
    have w294601 : Y ≤ Y ^ 2 := by rw [_root_.sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    have h5 : 10000 * Y ^ 2 ≤ Y ^ 4 := by
      have h2 : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have w911673 : 2000 * Y * (3 * Y) = 6000 * Y ^ 2 := by ring
    linarith
  have w088767 : ∑ v, w.d.D (E.z v) ≤ X ^ 5 := by
    calc ∑ v, w.d.D (E.z v) ≤ ∑ _v : Fin m, (B + 2000 * R * (2 * T + 1)) :=
          Finset.sum_le_sum fun v _ => w675665 v
      _ = m * (B + 2000 * R * (2 * T + 1)) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ X * Y ^ 4 := mul_le_mul (hm'.trans w012985) w797787 hc0 (by linarith)
      _ ≤ X * X ^ 4 := by gcongr
      _ = X ^ 5 := by ring
  have w477127 : 100 * X ≤ X ^ 2 := by rw [_root_.sq]; exact mul_le_mul_of_nonneg_right w377340 w437185.le
  have w657298 : 2000 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤ 2000 * (E.w492462 : ℝ) ^ 2 * (2 * X ^ 2) := by
    rcases Nat.eq_zero_or_pos E.w492462 with h0 | hpos
    · simp [h0]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : (1 : ℝ) ≤ E.w492462 := by exact_mod_cast hpos
      have w837062 : (1 : ℝ) ≤ E.H := by exact_mod_cast hH
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by linarith)),
        Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
      have w079641 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have lR := Real.log_le_sub_one_of_pos (show (0 : ℝ) < E.w492462 by linarith)
      have w944431 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hinner : ∑ v, w.d.D (E.z v) + 2000 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤ X ^ 6 := by
    have w040538 : (E.w492462 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ w835017 w181890 2
    have h4 : 2000 * (E.w492462 : ℝ) ^ 2 * (2 * X ^ 2) ≤ 4000 * X ^ 4 := by
      calc 2000 * (E.w492462 : ℝ) ^ 2 * (2 * X ^ 2) = 4000 * ((E.w492462 : ℝ) ^ 2 * X ^ 2) := by ring
        _ ≤ 4000 * (X ^ 2 * X ^ 2) := by gcongr
        _ = 4000 * X ^ 4 := by ring
    have w911673 : X ^ 5 + 4000 * X ^ 4 ≤ X ^ 6 := by
      have h7 : X + 4000 ≤ X ^ 2 := by linarith
      calc X ^ 5 + 4000 * X ^ 4 = X ^ 4 * (X + 4000) := by ring
        _ ≤ X ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = X ^ 6 := by ring
    linarith
  have w647923 : w250505 w.d E ≤ 2 * X ^ 7 := by
    unfold w250505
    calc 2 * (E.w492462 : ℝ) * (∑ v, w.d.D (E.z v) + 2000 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462))
        ≤ 2 * (E.w492462 : ℝ) * X ^ 6 := by gcongr
      _ ≤ 2 * X * X ^ 6 := by gcongr
      _ = 2 * X ^ 7 := by ring
  have w293806 : 0 < X ^ 80 := by positivity
  have w951818 : 0 < ω.Λ := lt_of_lt_of_le w293806 hΛ
  rw [div_le_iff₀ w951818]
  have w153027 : 16 ≤ X ^ 73 := by
    calc (16 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 73 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w394813 : 0 ≤ X ^ 7 := by positivity
  have w306891 : X ^ 7 * 16 ≤ X ^ 80 := by
    calc X ^ 7 * 16 ≤ X ^ 7 * X ^ 73 := mul_le_mul_of_nonneg_left w153027 w394813
      _ = X ^ 80 := by ring
  linarith

attribute [-instance] w357961.w075803.instFactPrimeValNat_p w357961.w075803.instNeZeroNatHPowValPrime_p

theorem w282327 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, w849085 n (b α))
    (w342570 : 100 ≤ w139207) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207) (he₁ : e₁ ≤ w139207)
    (w065041 : w139207 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < w838590)
    (w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) (hV : ∀ α, Loc (V α))
    (w058702 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V)
    (hτ : 0 ≤ τ) (w727537 : τ ≤ w453407) (w052836 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * w453407 ≤ 1 / 2)
    (hc : Function.Injective c) (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (w968356 : ω.w953472 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = w320320 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.w152852 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {w743383 w700772 : Type} [Fintype w743383] [Fintype w700772] (X : w131897 → ZMod N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772)
    (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp T) (w882960 : (Fintype.card w700772 : ℝ) ≤ Real.exp T) (w693917 : V none = w136914 X)
    (w846249 : ∀ a, w704569 (V (some (.inl a))) T₀) (hV₁ : ∀ b', w704569 (V (some (.inr b'))) T₁) (v' : ℤ) (w523785 : Real.log (1 + |(v' : ℝ)|) ≤ T ^ 2)
    (hv' : ω.w953472 ε fun P => ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (w069565 : v780494 (fun ω => w136914 (v156606 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ w136914 X ω + v' * V (some (.inr j)) ω) ≤ w453407) :
    ∃ x' : w.A.M.F, w.A.w152852 x' ∧ w327685 x' (w280600 w139207 T) ∧
      dist x' (lo.toNNReal • w851296 w.A.tow058570
        (fun ω => (v156606 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3 ∧
      w225675 x' ^ 2 ≤ w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ w385141 : w904492.v999155 w.A.M (k + 1), (∀ v : Fin k, w385141.g v.castSucc = D.g v) →
        (∀ v : Fin k, w385141.z v.castSucc = D.z v) → (∀ v : Fin k, w385141.R v.castSucc = D.R v) →
        w385141.g (Fin.last k) = w320320 v' → w385141.z (Fin.last k) = x' → w385141.R (Fin.last k) = w280600 w139207 T →
        2 * k * lo * (w604244 n (b none) + w501510 n (fun a : σ₀ => b (some (.inl a)))) -
            w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          w225675 (w385141.v565840.v892529 (0, 1)) ^ 2 - w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
  classical
  generalize w123109 : ((k : ℝ) + 2) * (R + B + T + 100) = w975236 at hΛ
  set Y : w131897 → ZMod N × w743383 := fun ω => (v156606 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with w850221
  obtain ⟨w653709, w110671⟩ := w789459.w288369 (by linarith only [hT]) X T₀ T₁ w029736
    (fun ω => v' * V (some (.inr j)) ω) ((hV _).comp fun t => v' * t) hN w796717
  obtain ⟨x', w435616, w612015, w149067, w368726, w986852, w317415⟩ :=
    w501326 w hT w342570 hlo (hlh.trans hhi) w653709 w110671
  have w810295 : (5 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have w316566 : ε < 1 := by
    by_contra h
    rw [not_lt] at h
    have := mul_le_mul w810295 h (by norm_num) (by linarith only [w810295])
    linarith only [this, hε]
  have he₀ : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists ω (w833458 ⟨0, by omega⟩) w316566
    obtain ⟨E, hE⟩ := w058702 P hP
    exact dist_nonneg.trans (hQ E hE)
  have w254702 : w225675 x' ^ 2 ≤ w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have w941848 : √(2 * T) ≤ T := by
      rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
    have hA1 : 1 ≤ w139207 * T := by nlinarith only [hT, w342570]
    have h1 : w225675 x' ≤ w139207 * T + 3 := by
      have := mul_le_mul_of_nonneg_left w941848 (by linarith only [w342570] : (0 : ℝ) ≤ w139207)
      linarith only [w986852, this]
    have h2 : w225675 x' ^ 2 ≤ (w139207 * T + 3) ^ 2 := pow_le_pow_left₀ (w603083 x') h1 2
    have hf : 0 ≤ w176568 (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * w453407) (3 * T ^ 2) := Real.sqrt_nonneg _
    have w077346 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [this]
    have e1 : (w139207 * T) ^ 2 ≤ w400455 w139207 T w453407 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
      unfold w400455
      have w944431 : (1 : ℝ) ≤ 10 ^ 4 * T ^ 2 := by nlinarith only [hT]
      have hkf : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 * w176568 (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * w453407) (3 * T ^ 2) := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2) hf
        linarith only [this]
      have h3 := one_le_mul_of_one_le_of_one_le w944431 hkf
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ w139207 ^ 2 * T ^ 2)
      have e : (w139207 * T) ^ 2 = w139207 ^ 2 * T ^ 2 * 1 := by ring
      rw [e]
      refine h4.trans (le_of_eq ?_)
      ring
    have e2 : 6 * (w139207 * T) + 9 ≤ 100 * k ^ 2 * (e₁ + 3) * w139207 * T := by
      have h5 := mul_le_mul w077346 (by linarith only [he₀] : (3 : ℝ) ≤ e₁ + 3) (by norm_num) (by positivity)
      have w911673 := mul_le_mul_of_nonneg_right h5 (by linarith only [hA1] : (0 : ℝ) ≤ w139207 * T)
      have e : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * T = 100 * ((k : ℝ) ^ 2 * (e₁ + 3) * (w139207 * T)) := by ring
      rw [e]
      linarith only [w911673, hA1]
    have h7 : 0 ≤ 10 * w139207 ^ 2 * T := by positivity
    have w694113 : (w139207 * T + 3) ^ 2 = (w139207 * T) ^ 2 + 6 * (w139207 * T) + 9 := by ring
    unfold w522369
    linarith only [h2, e1, e2, w694113, h7]
  refine ⟨x', w435616, w612015, w149067, w254702, ?_⟩
  intro w385141 w247319 w525928 w666257 hgl w147078 w428503
  set w533624 : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) c v' with hcs'
  have w484620 : ∀ v, w385141.g v = w320320 (w533624 v) := fun v =>
    Fin.lastCases (by simp [hcs', hgl]) (fun v => by simp [hcs', w247319, hg]) v
  have w494443 : ∀ v, w.A.w152852 (w385141.z v) := fun v =>
    Fin.lastCases (by simpa [w147078] using w435616) (fun v => by simpa [w525928] using hfin v) v
  have w165435 : ∀ v, Real.log (1 + |(w533624 v : ℝ)|) ≤ T ^ 2 := fun v =>
    Fin.lastCases (by simpa [hcs'] using w523785) (fun v => by simpa [hcs'] using w463900 v) v
  have hB0 : 0 ≤ B := (v622112.w285291 w.d (hfin ⟨0, by omega⟩)).trans (hD _)
  have w618193 : w139207 ^ 2 ≤ w139207 ^ 2 * T ^ 2 :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  have w200665 : w139207 ≤ R := by nlinarith
  have hR1 : 1 ≤ R := by have : 0 ≤ w139207 ^ 2 * T ^ 2 := by positivity
                         linarith
  have w384938 : ∀ v, (w385141.R v : ℝ) ≤ R := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [w428503]
      have := Nat.ceil_lt_add_one (show 0 ≤ w139207 ^ 2 * T ^ 2 by positivity)
      unfold w280600; linarith
    | cast v => rw [w666257]; exact hR v
  have w297402 : ∀ v, w.d.D (w385141.z v) ≤ B + 2000 * R * (2 * T + 1) := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [w147078]
      have : 2000 * w139207 * (2 * T + 1) ≤ 2000 * R * (2 * T + 1) := by gcongr
      linarith
    | cast v =>
      rw [w525928]
      have : 0 ≤ 2000 * R * (2 * T + 1) := by positivity
      linarith [hD v]
  obtain ⟨w820043, w960514, w805229, w607933, w675693⟩ := w954468 w w385141 w533624 w484620 w494443 w165435
  obtain ⟨w465394, w076856, w786626, -, -⟩ := w954468 w D c hg hfin w463900
  have w647923 := w371602 w w820043 le_rfl hT hR1 (fun v => by rw [← w960514] at w384938; exact w384938 v)
    (fun v => by rw [← w960514] at w297402; exact w297402 v) hB0 w607933 w675693 (w123109 ▸ hΛ)
  have hct := w232938 w.w727006 ω w820043
  have w299119 := (w232938 w.w727006 ω w465394).1
  have M2 := v052466.w600634 ω Finset.univ (fun _ => ε) (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => w833458 v)
  have w414174 := v052466.w953472.v873474 ω (v052466.w953472.v873474 ω (v052466.w953472.v873474 ω w968356 M2) hv') hct.2
  obtain ⟨P, hP, ⟨⟨hPc, w468597⟩, w561988⟩, w880336⟩ := v052466.w953472.exists ω w414174 (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : ε + (k : ℝ) * ε + ε = ((k : ℝ) + 2) * ε := by ring
    linarith only [w647923, hε, hs])
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have w522477 : ∀ u : ℤ, ((u : w637941 P) : OnePoint (w637941 P)) = w357961.w080701.v343061 (P : ℕ) ((u : ZMod P) : OnePoint (ZMod P)) :=
    fun u => (w642899.w020703 P u).symm
  have w900280 : Function.Injective (w642899.w332670 P c) := fun a a' h => by
    simp only [w642899.w332670, w522477] at h
    exact hPc (OnePoint.coe_injective ((w357961.w080701.v343061 (P : ℕ)).injective h))
  have w078723 : ∀ u, w642899.w332670 P c u ≠ ((v' : w637941 P) : OnePoint (w637941 P)) := fun u h => by
    simp only [w642899.w332670, w522477] at h
    exact w561988 u (OnePoint.coe_injective ((w357961.w080701.v343061 (P : ℕ)).injective h))
  have w962246 : Function.Injective (w789459.w019985 P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' =>
        simp only [w789459.w019985, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (w078723 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last =>
        simp only [w789459.w019985, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (w078723 u)
      | cast u' => simp only [w789459.w019985, Fin.lastCases_castSucc] at h; rw [w900280 h]
  have w146039 : ∀ v, w789459.w019985 P c v' v = ((w533624 v : w637941 P) : OnePoint (w637941 P)) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [w789459.w019985, hcs']
    | cast u => simp [w789459.w019985, hcs', w642899.w332670]
  have w586819 : ∀ v, w377981 (w820043.w858857 v) (w904492.v749107 (w789459.w019985 P c v' v)) = 0 := by
    intro v
    rw [w146039, w805229]
    simp [w377981, w904492.v749107]
  have w738560 : ∀ v, w377981 (w465394.w858857 v) (w904492.v749107 (w642899.w332670 P c v)) = 0 := by
    intro v
    rw [w786626]
    simp [w377981, w904492.v749107, w642899.w332670]
  obtain ⟨E, hE⟩ := w058702 P hP
  refine w789459.w774447 w j b V c D P hP v' hT (hn P hP) hcard hb w342570 w536209 he₁ hsupp w884369 hint hk
    w328243 hlo hlh hhi hV ⟨E, hE⟩ hτ w727537 w052836 he₀ hPc w561988 (fun v => w468597 v (Finset.mem_univ v)) X T₀ T₁ w029736 hN
    w796717 w882960 w693917 w846249 hV₁ w069565 x' (w317415 P) w385141 w525928 w147078 ?_ ?_
  · intro z hz
    have h := w880336 (w789459.w019985 P c v') w962246 w586819 z (fun v => by rw [hz v, ← w960514]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [w904492.v999155.h, w960514] using h
  · intro z hz
    have h := w299119 P (w642899.w332670 P c) w900280 w738560 z (fun v => by rw [hz v, ← w076856]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [w904492.v999155.h, w076856] using h

end w883580
