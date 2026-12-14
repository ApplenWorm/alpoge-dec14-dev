module

public import P.M07945
public import P.M34049
public import P.M48199
public import P.M96174

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w789901

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem w852047 (L : ℝ) : ∃ ω : v052466, L ≤ ω.Λ := by
  set Λ : ℝ := max L 1 with hΛ
  have w437587 : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (⌈Real.exp Λ⌉₊ + 7)
  have w122007 : 7 ≤ p := by omega
  have hpe : Real.exp Λ ≤ p := by
    have h1 : Real.exp Λ ≤ (⌈Real.exp Λ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp Λ⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈Real.exp Λ⌉₊ ≤ p)
    linarith
  have w463900 : Λ ≤ Real.log p := by
    rw [← Real.log_exp Λ]; exact Real.log_le_log (Real.exp_pos _) hpe
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨v052466.mk {P} (fun Q => if Q = P then 1 else 0) Λ w437587 ?_ ?_ ?_ ?_ ?_, le_max_left _ _⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact w122007
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    simp only [↓reduceIte]
    rw [le_div_iff₀ w437587, one_mul]
    exact w463900

private theorem w268345 (ω : v052466) {S R₀ B₀ : ℝ} {N : ℕ} (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ ω.Λ)
    (hR₀ : 0 ≤ R₀) (hB₀ : 0 ≤ B₀) (hRS : R₀ ≤ S) (hBS : B₀ ≤ S) (w751008 : (N : ℝ) * (R₀ + 1 / S) ≤ S)
    (w055025 : (N : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤ S)
    {σ : Type} (u : σ → w.A.M.F) :
    ∀ l : List σ, l.length ≤ N → (∀ i ∈ l, IsRat w.d (u i) R₀ B₀) →
      ∃ z, IsRat w.d z (l.length * (R₀ + 1 / S))
          (l.length * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S)) ∧
        dist z ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (1 / S) := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 ≤ 1 / S := by positivity
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have w463900 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w272845 : 0 ≤ R₀ + 1 / S := by linarith
  have w152520 : 0 ≤ B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by positivity
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨0, by simpa using IsRat.v665726 w.w727006, by simp⟩
  | cons a l ih =>
    intro hlen hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons] at hlen ⊢
    have hl' : ∀ i ∈ l, IsRat w.d (u i) R₀ B₀ := fun i hi => hl i (List.mem_cons_of_mem a hi)
    obtain ⟨z, hz, hd⟩ := ih (by omega) hl'
    have w365939 : (l.length : ℝ) + 1 ≤ N := by exact_mod_cast hlen
    have w646408 : (l.length : ℝ) * (R₀ + 1 / S) ≤ N * (R₀ + 1 / S) :=
      mul_le_mul_of_nonneg_right (by linarith) w272845
    have w226872 : (l.length : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤
        N * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) :=
      mul_le_mul_of_nonneg_right (by linarith) w152520
    obtain ⟨z', hz', hd', -⟩ := w429240 w.w727006 ω hS le_rfl hδ1 hRS (w646408.trans w751008) hBS
      (w226872.trans w055025) hΛ (hl a List.mem_cons_self) hz
    refine ⟨z', hz'.mono ?_ ?_, ?_⟩
    · push_cast; linarith
    · have key : 10 ^ 4 * (R₀ + l.length * (R₀ + 1 / S) + 1) * Real.log S ≤
          10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by
        apply mul_le_mul_of_nonneg_right _ w463900; linarith
      push_cast; linarith
    · calc dist z' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist z' (u a ⊞₂ z) + dist (u a ⊞₂ z) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ 1 / S + (dist (u a) (u a) + dist z ((l.map u).foldr (· ⊞₂ ·) 0)) :=
          add_le_add hd' (w933315 _ _ _ _)
        _ ≤ ((l.length + 1 : ℕ) : ℝ) * (1 / S) := by push_cast; simp only [dist_self]; linarith

private theorem w719674 {σ : Type} (u v : σ → w.A.M.F) {e : ℝ} :
    ∀ l : List σ, (∀ i ∈ l, dist (u i) (v i) ≤ e) →
      dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * e := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons]
    have h1 := hl a List.mem_cons_self
    have h2 := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    calc _ ≤ dist (u a) (v a) + dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) :=
          w933315 _ _ _ _
      _ ≤ ((l.length + 1 : ℕ) : ℝ) * e := by push_cast; linarith

private theorem w226534 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    w381257 s u = (s.toList.map u).foldr (· ⊞₂ ·) 0 := rfl

theorem w394866 {sc : w816080} (w890153 : w648824.w841544 sc) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (g α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    v477383.v542217 (w920300.v173046.w782227 ρ₀ J) (sc.T ^ (1 / 100 : ℝ) * sc.G) (sc.T ^ (1 / 100 : ℝ) * sc.G ^ 2) (2 / sc.T ^ 2) := by
  intro X hX
  obtain ⟨w017283, -, w251178⟩ := w890153
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with w281082
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with w902749
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have w532320 : 0 ≤ k := Real.rpow_nonneg w404670.le _
  have w630199 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w879478 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w810295 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) w017283 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear w017283
  have w578897 : 1 ≤ k := le_trans (by norm_num) w810295
  have w602379 : k ≤ sc.T := by rw [w630199]; exact le_self_pow₀ w578897 (by norm_num)
  have w743664 : sc.T ≤ G := sc.w935568
  have w009056 : k ≤ G := w602379.trans w743664
  have w417284 : 1 ≤ G := w578897.trans w009056
  have w736210 : 0 < G := by linarith
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have w111153 : ∀ α, w369767 fun o => X o α := fun α => w883580.w644756 (X := fun α o => X o α) hX α
  choose y hy w590547 using fun α => (J α).approx _ (w111153 α)
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) with hc
  have w960916 : ∀ α, (c α : ℝ) ≤ k := fun α => by
    have : (((r - (α.2 : ℕ) : ℕ) : ℝ)) ≤ r := by exact_mod_cast Nat.sub_le _ _
    simp only [hc, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have hu : ∀ α, IsRat w.d (c α • y α) (k * G) (k * G) := fun α =>
    (IsRat.w687812 (hy α) (c α)).mono (mul_le_mul_of_nonneg_right (w960916 α) w736210.le)
      (mul_le_mul_of_nonneg_right (w960916 α) w736210.le)
  have huv : ∀ α, dist (c α • y α) (c α • (J α).Y (fun o => X o α)) ≤ k * sc.e := fun α => by
    rw [w357961.w903466.w889043]
    exact mul_le_mul (w960916 α) (w590547 α) dist_nonneg w532320
  set S : ℝ := k ^ 10 * G ^ 2 with hS
  have w409520 : (10 : ℝ) ^ 50 ≤ k ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) w810295 10
    rw [← pow_mul] at this; exact this
  have w688451 : G ≤ G ^ 2 := le_self_pow₀ w417284 two_ne_zero
  have hS1 : k ^ 10 ≤ S := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ w417284 : (1 : ℝ) ≤ G ^ 2) (pow_nonneg w532320 10)
    rw [hS]; linarith
  have w088852 : 100 ≤ S := le_trans (by norm_num) (w409520.trans hS1)
  have hS0 : 0 < S := by linarith
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have w522544 : 0 ≤ 1 / S := by positivity
  have he0 := sc.w126749
  have w462221 : sc.e * sc.T ≤ 1 := (le_div_iff₀ w404670).1 sc.w174030
  have w053627 : k ^ 2 ≤ k ^ 10 := pow_le_pow_right₀ w578897 (by norm_num)
  have w560937 : (10 : ℝ) ^ 40 ≤ k ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) w810295 8
    rw [← pow_mul] at this; exact this
  have w181692 : 2 * k ^ 2 ≤ k ^ 10 := by
    have e1 : k ^ 10 = k ^ 8 * k ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right w560937 (pow_nonneg w532320 2)
    rw [e1]; linarith [pow_nonneg w532320 2]
  have w100004 : 5 * 10 ^ 5 * k ^ 3 ≤ k ^ 10 := by
    have w329684 : (10 : ℝ) ^ 35 ≤ k ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num) w810295 7
      rw [← pow_mul] at this; exact this
    have e1 : k ^ 10 = k ^ 7 * k ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right w329684 (pow_nonneg w532320 3)
    rw [e1]; linarith [pow_nonneg w532320 3]
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have w287933 : k ^ 5 ≤ sc.T := by rw [w630199]; exact pow_le_pow_right₀ w578897 (by norm_num)
    have w759457 : k ^ 5 * sc.e ≤ 1 := by
      have := mul_le_mul_of_nonneg_right w287933 he0.le
      rw [mul_comm sc.T] at this; linarith
    have w415612 : G * k ^ 5 ≤ G / sc.e := by
      rw [le_div_iff₀ he0]
      calc G * k ^ 5 * sc.e = G * (k ^ 5 * sc.e) := by ring
        _ ≤ G * 1 := mul_le_mul_of_nonneg_left w759457 w736210.le
        _ = G := mul_one G
    calc S ^ 10 = (G * k ^ 5) ^ 20 := by rw [hS]; ring
      _ ≤ (G / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) w415612 20
      _ ≤ sc.ω.Λ := sc.w659948
  have w639133 : 0 ≤ k * G := by positivity
  have hRS : k * G ≤ S := by
    rw [hS]; exact mul_le_mul (le_self_pow₀ w578897 (by norm_num)) w688451 w736210.le (pow_nonneg w532320 10)
  have hinner : (N : ℝ) * (k * G + 1 / S) ≤ 2 * k ^ 2 * G := by
    have h1 : k * G + 1 / S ≤ 2 * (k * G) := by
      have := one_le_mul_of_one_le_of_one_le w578897 w417284
      linarith
    calc (N : ℝ) * (k * G + 1 / S) ≤ k * (2 * (k * G)) := mul_le_mul hnm h1 (by positivity) w532320
      _ = 2 * k ^ 2 * G := by ring
  have w371892 : (N : ℝ) * (k * G + 1 / S) ≤ k ^ 10 * G :=
    hinner.trans (mul_le_mul_of_nonneg_right w181692 w736210.le)
  have w751008 : (N : ℝ) * (k * G + 1 / S) ≤ S :=
    w371892.trans (by rw [hS]; exact mul_le_mul_of_nonneg_left w688451 (pow_nonneg w532320 10))
  have w702144 : Real.log S ≤ 12 * G := by
    have w903318 : S ≤ G ^ 12 := by
      have := pow_le_pow_left₀ w532320 w009056 10
      calc S = k ^ 10 * G ^ 2 := hS
        _ ≤ G ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 12 := by ring
    calc Real.log S ≤ Real.log (G ^ 12) := Real.log_le_log hS0 w903318
      _ = 12 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * G := by linarith [Real.log_le_sub_one_of_pos w736210]
  have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w196670 : (N : ℝ) * (k * G + 1 / S) + k * G + 1 ≤ 4 * k ^ 2 * G := by
    have h1 : k * G ≤ k ^ 2 * G := mul_le_mul_of_nonneg_right (le_self_pow₀ w578897 two_ne_zero) w736210.le
    have h2 : 1 ≤ k ^ 2 * G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w578897) w417284
    linarith
  have w954584 : k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
      5 * 10 ^ 5 * k ^ 2 * G ^ 2 := by
    have h1 : 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
        10 ^ 4 * (4 * k ^ 2 * G) * (12 * G) :=
      mul_le_mul (by linarith) w702144 w823810 (by positivity)
    have h2 : k * G ≤ k ^ 2 * G ^ 2 :=
      mul_le_mul (le_self_pow₀ w578897 two_ne_zero) w688451 w736210.le (pow_nonneg w532320 2)
    have e1 : (10 : ℝ) ^ 4 * (4 * k ^ 2 * G) * (12 * G) = 480000 * (k ^ 2 * G ^ 2) := by ring
    have e2 : (5 : ℝ) * 10 ^ 5 * k ^ 2 * G ^ 2 = 500000 * (k ^ 2 * G ^ 2) := by ring
    rw [e2]; linarith
  have w055025 : (N : ℝ) * (k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S) ≤
      k ^ 10 * G ^ 2 := by
    calc _ ≤ k * (5 * 10 ^ 5 * k ^ 2 * G ^ 2) := mul_le_mul hnm w954584 (by positivity) w532320
      _ = 5 * 10 ^ 5 * k ^ 3 * G ^ 2 := by ring
      _ ≤ k ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right w100004 (by positivity)
  have hlen : (Finset.univ : Finset (Φ × Fin (r + 1))).toList.length = N := by
    rw [Finset.length_toList, Finset.card_univ]
  obtain ⟨z, hz, w775185⟩ := w268345 sc.ω w088852 hΛ w639133 w639133 hRS hRS w751008 w055025 (fun α => c α • y α)
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList hlen.le (fun i _ => hu i)
  have w672845 := w719674 (fun α => c α • y α) (fun α => c α • (J α).Y (fun o => X o α))
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList (fun i _ => huv i)
  rw [hlen] at hz w775185 w672845
  have hY : (w920300.v173046.w782227 ρ₀ J).Y X =
      ((Finset.univ : Finset (Φ × Fin (r + 1))).toList.map
        (fun α => c α • (J α).Y (fun o => X o α))).foldr (· ⊞₂ ·) 0 := rfl
  refine ⟨z, hz.mono ?_ ?_, ?_⟩
  · rw [w879478]; exact w371892
  · rw [w879478]; exact w055025
  · rw [hY]
    refine (dist_triangle _ _ _).trans ((add_le_add w775185 w672845).trans ?_)
    have w863162 : sc.e * sc.T ^ 20 ≤ 1 := by
      have h := w251178
      rw [Real.rpow_neg w404670.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      have w787238 : 0 < sc.T ^ 20 := by positivity
      calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h w787238.le
        _ = 1 := inv_mul_cancel₀ w787238.ne'
    have w857782 : 1 ≤ sc.T := le_trans (by norm_num) sc.w487912
    have hA : (N : ℝ) * (1 / S) * sc.T ^ 2 ≤ 1 := by
      have w914280 : sc.T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ w404670.le w743664 2
      have w690640 : (N : ℝ) * sc.T ^ 2 ≤ k * G ^ 2 := mul_le_mul hnm w914280 (by positivity) w532320
      have w302204 : k * G ^ 2 ≤ S := by
        rw [hS]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ w578897 (by norm_num)) (by positivity)
      calc (N : ℝ) * (1 / S) * sc.T ^ 2 = (N * sc.T ^ 2) / S := by ring
        _ ≤ S / S := div_le_div_of_nonneg_right (w690640.trans w302204) hS0.le
        _ = 1 := div_self hS0.ne'
    have hB : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ 1 := by
      have w640870 : k ^ 2 ≤ sc.T := by rw [w630199]; exact pow_le_pow_right₀ w578897 (by norm_num)
      have h1 : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ k ^ 2 * sc.e * sc.T ^ 2 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnm (by positivity : (0 : ℝ) ≤ k * sc.e))
          (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        calc _ ≤ k * (k * sc.e) * sc.T ^ 2 := this
          _ = _ := by ring
      have h2 : k ^ 2 * sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by
        have := mul_le_mul_of_nonneg_right w640870 (by positivity : (0 : ℝ) ≤ sc.e * sc.T ^ 2)
        calc k ^ 2 * sc.e * sc.T ^ 2 = k ^ 2 * (sc.e * sc.T ^ 2) := by ring
          _ ≤ sc.T * (sc.e * sc.T ^ 2) := this
          _ = _ := by ring
      have h3 : sc.e * sc.T ^ 3 ≤ sc.e * sc.T ^ 20 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) he0.le
      linarith
    rw [le_div_iff₀ (by positivity), add_mul]
    linarith

end w920300.w789901

