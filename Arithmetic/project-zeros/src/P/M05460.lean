module
public import P.M26065
public import P.M86618
public import P.M52190
public import P.M73375
public import P.M43851
public import P.M05241
public import P.M27143
public import P.M00765
public import P.M64957
public import P.M13136
public import P.M70384
public import P.M04738
public import P.M99730
public import P.M81915
public import P.M62004
public import P.M63565
public import P.M17259

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w701144
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

set_option maxHeartbeats 800000 in
theorem order (hTS : v193216.w103517) (w158879 : w883580.w416668) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ A' c : ℕ,
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      (sc.ω.w953472 (Θ ^ (-(A' : ℝ))) fun P =>
        w838105 (Θ ^ (-(A' : ℝ))) (w142633 (w := w) sc.n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f))) P)
          (fun E => w967363 sc.n ϖ (r - k) k g f P (w751062 k (r - k) E))) →
      sc.ω.w953472 (Θ ^ (-(A : ℝ))) fun P =>
        w838105 (Θ ^ (-(A : ℝ))) (w142633 (w := w) sc.n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f))) P)
          (w967363 sc.n ϖ r 0 g f P) := by
  obtain ⟨cS, w962639⟩ := w104795
  obtain ⟨w010438, hSB⟩ := w055612
  obtain ⟨cH, w756497⟩ := w806247
  refine ⟨cS + w010438 + cH, fun ce _ A => ?_⟩
  obtain ⟨w175595, K, -, w513829⟩ := w871447.w188763 w158879 ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + w010438 + cH + w175595 + 729 * (A + 5) + 1000000 * (K + 2) + 20 * ce + 10000 :=
    ⟨_, rfl⟩
  refine ⟨A + 5, c, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn w156941 w715732 w731313 w981415 hβ hη ϖ i₀ hK hϖ f hf ht w048444
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans hW.2.2.1
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w417284 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ w813904).trans hG
  have w487940 : ∀ c' : ℕ, c' ≤ c → w386538 c' sc g sc.T := fun c' h => w386538.w635123 hW w857782 h
  have mG : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' h => (pow_le_pow_right₀ w813904 h).trans hG
  have w416511 : ∀ c' : ℕ, c' ≤ c → sc.G ^ c' ≤ sc.ω.Λ := fun c' h => (pow_le_pow_right₀ w417284 h).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ c → Θ ^ c' ≤ sc.T := fun c' h => (pow_le_pow_right₀ w650868 h).trans w731313
  have hRS : w111917 cS sc g := w111917.mono (by omega) hR
  have w544230 : w111917 w010438 sc g := w111917.mono (by omega) hR
  have w051453 : w111917 cH sc g := w111917.mono (by omega) hR
  have w062960 : r - k + k = r := Nat.sub_add_cancel hk
  have w671688 : Θ ≤ sc.T := by simpa using mΘ 1 (by omega)
  obtain ⟨q', q, Q', Q, q₀, _, _, _, _, _, w222804, w724704, w939098, hQq, hQQ', hq₀, w969268, lq, w636411, w082622, w228643, ⟨J⟩, ⟨J₁⟩,
      ⟨w119405⟩, ⟨J'⟩⟩ := w513829 w sc g hR.1.2 (w487940 w175595 (by omega)) (mG w175595 (by omega)) hT he Θ r k h1 hk hrn w156941 w715732
    (mΘ w175595 (by omega)) w981415 hβ f hf
  have w574062 : (K : ℝ) ≤ Θ ^ K := by
    calc (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ Θ ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
  have hK0 : (0 : ℝ) ≤ K * Θ := mul_nonneg (Nat.cast_nonneg K) w423507.le
  obtain ⟨Z, w508491⟩ : ∃ Z : ℝ, Z = Θ ^ (K + 2) := ⟨_, rfl⟩
  have w718768 : 2 * K * Θ ≤ Z := by
    have h2 : (2 : ℝ) * K ≤ Θ * Θ ^ K := mul_le_mul (by linarith) w574062 (Nat.cast_nonneg K) w423507.le
    calc 2 * K * Θ ≤ Θ * Θ ^ K * Θ := mul_le_mul_of_nonneg_right h2 w423507.le
      _ = Z := by rw [w508491]; ring
  have w270664 : Θ ^ 2 ≤ Z := w508491 ▸ pow_le_pow_right₀ w650868 (by omega)
  have w155282 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right w715732 w423507.le
  have w610489 : 100 ≤ Z := by linarith
  have w810743 : Z ^ 1000000 ≤ sc.T := by rw [w508491, ← pow_mul]; exact mΘ _ (by omega)
  have w272961 : Z ≤ sc.T ^ (1 / 1000 : ℝ) :=
    w524132.w668909 (N := 1000) (by norm_num) (by linarith) w857782
      (by rw [w508491, ← pow_mul]; exact mΘ _ (by omega)) (by norm_num)
  have w672429 : ∀ x : ℝ, x ≤ K * Θ → x ≤ Z := fun x hx => by linarith
  have w142431 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w119461 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w574146 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w449104 : (r : ℝ) ≤ Z := by linarith
  have w807921 : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hσ : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hσ]; linarith
  have w504167 : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ Z := by rw [hσ]; linarith
  have hc' : ((10 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have w650669 : sc.n * Real.log sc.Y ≤ Z := by linarith
  have w946175 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := w416511 _ (by omega)
  have w730544 : sc.G ^ 100 ≤ sc.ω.Λ := w416511 _ (by omega)
  obtain ⟨w070453, w482701, R, hR1, w043364⟩ := w525564.w341220 hW (by omega) hG hK hϖ
  have w518737 := w525564.w204187 hW (by omega) (w156941.trans w671688)
  let w597710 : ∀ P : Nat.Primes, (w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F :=
    fun P E => if r < (P : ℕ) then w967363 sc.n ϖ (r - k) k g f P (w751062 k (r - k) E) else 0
  have hyS : ∀ P ∈ sc.ω.S, w597710 P = fun E => w967363 sc.n ϖ (r - k) k g f P (w751062 k (r - k) E) := by
    intro P hP
    funext E
    simp only [w597710, if_pos (w518737 P hP)]
  have w346327 : ∀ P, Eqv (w597710 P) := by
    intro P
    by_cases hP : r < (P : ℕ)
    · have hy : w597710 P = fun E => w967363 sc.n ϖ (r - k) k g f P (w751062 k (r - k) E) := by
        funext E
        simp only [w597710, if_pos hP]
      rw [hy]
      exact w127841.w175788 sc.n ϖ w062960 g hf P hP
    · have hy : w597710 P = fun _ => 0 := by
        funext E
        simp only [w597710, if_neg hP]
      rw [hy]
      intro γ E _
      exact w834850 γ
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]
      have := sc.w174030
      have : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; exact w857782
      linarith
    exact sc.w840497.trans (pow_le_one₀ (div_nonneg sc.w126749.le w404670.le) he1)
  have w551961 := sc.w282656
  have w926830 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)) w939098
  have w855136 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := w222804.trans (mul_le_mul_of_nonneg_left w926830 w551961.le)
  have w394874 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀ := by
    have w869645 : (Q' : ℝ) ≤ Q' * sc.T := le_mul_of_one_le_right (by positivity) w857782
    have w979665 : sc.τ * Q' ≤ Q' := mul_le_of_le_one_left (by positivity) hτ1
    linarith
  have w951511 : 0 < sc.τ / sc.T := div_pos w551961 w404670
  have w925897 : sc.τ / sc.T ≤ sc.τ := div_le_self w551961.le w857782
  have w157548 : ∀ x y : ℝ, x * sc.T ≤ sc.τ * y → x ≤ sc.τ / sc.T * y := fun x y h => by
    rw [div_mul_eq_mul_div, le_div_iff₀ w404670]
    exact h
  have w076856 : 0 ≤ w648824.v670591 sc 6 := by unfold w648824.v670591; positivity
  obtain ⟨w237842, w423520⟩ := v173046.w658928.w045134 (Φ := Unit) (r := r) hT q₀ (10 * r) hc'
    (w984647.w851866 k g hf) (w984647.w323547 h1 hk g f) J' hnm w394874
    (fun _ => w574146)
  have w874929 : v922859 sc (sc.τ / sc.T) (w889322.smul (10 * r : ℝ≥0) (w889322.v361912 fun α => (J' α).tow223076.tow889322))
      (w142633 (w := w) sc.n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f)))) (20 * w648824.v670591 sc 6) :=
    w525564.w770950 (w525564.w757821 w237842 fun P E hE =>
      w984647.w069567 h1 hk g hf P hE) (by linarith)
  have sY := w962639 w sc g hRS (mG cS (by omega)) hT (w416511 cS (by omega)) Θ r (r - k) k h1 w062960 hrn w156941 w715732
    (mΘ cS (by omega)) w981415 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 w043364 Q Q' hQQ' w119461 w855136 J₁ w119405
  have w025072 := w525564.w384241 sY hyS
  have w352859 := w756497 w sc g w051453 (mG cH (by omega)) hT (w416511 cH (by omega)) Θ r r 0 h1 (by omega) hrn w156941 w715732
    (mΘ cH (by omega)) w981415 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 w043364 q q' w724704 w142431 w222804 J
  obtain ⟨w939206, w521152, w141386⟩ := w525564.w558721 hT
  have w194743 := v477383.w975957 w423520 (pow_le_pow_right₀ w417284 (by norm_num : 4 ≤ 5))
    (pow_le_pow_right₀ w417284 (by norm_num : 30 ≤ 31)) w141386
  have w962793 := (w905653 hT hf w807921 J₁ w119405 (by linarith [hQQ']) w119461 w855136 w730544 w070453 w482701 hR1 w043364).1
  have w582906 := (w935643 hT (m := r) (k := 0) (by rw [Nat.cast_zero, add_zero]; exact w807921)
    (w984647.w295095 g hf) (w984647.w334869 g f) J (by linarith [w724704]) w142431
    w222804 w730544 w070453 w482701 hR1 w043364).1
  have w960514 : w648824.v670591 sc 6 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := w525564.w480742 w650868 (mΘ _ (by omega))
  obtain ⟨hvu, hu1⟩ := w525564.w427676 w715732 A
  have w961853 : 0 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := by positivity
  have hD : sc.ω.w953472 (1 / 4) fun P => w838105 (Θ ^ (-((A + 5 : ℕ) : ℝ)))
      (w142633 (w := w) sc.n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f))) P) (w597710 P) :=
    v052466.w953472.mono sc.ω w048444 (by linarith) fun P hP h => by
      rw [hyS P hP]
      exact h
  have hUp := w524132.up (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => Q') hT he w946175 w610489 w810743 w650669
    w951511 w925897 w504167 (fun _ => w157548 _ _ (by linarith)) (fun _ => w672429 _ w636411) (fun _ => w157548 _ _ hq₀)
    (fun _ => w672429 _ w228643) (by linarith) w939206 w194743 w962793
    (fun P => w984647.w338885 g hf P) w346327 w874929 w025072 hD
  have hSub := hSB w sc g w544230 (mG w010438 (by omega)) hT (w416511 w010438 (by omega)) Θ r (r - k) k h1 w062960 hrn w156941 w715732
    (mΘ w010438 (by omega)) w981415 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 w043364 Q Q' q q' w939098 hQq hQQ' w724704 w119461 w142431 w222804
    J₁ w119405 J
  have w436837 := w286693.w372667 hT hnm w939098 w574146 J' (10 * r) hUp hSub
  have hsq : √((Fintype.card (Unit × Fin (r + 1)) : ℝ)) ≤ Z := by
    rw [hσ]
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hle : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
      have w254759 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
      calc (r : ℝ) + 1 = ((r : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left w254759 (by linarith)
        _ = ((r : ℝ) + 1) ^ 2 := (sq _).symm
    have hs : √((r : ℝ) + 1) ≤ (r : ℝ) + 1 := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have hchain := w525564.w780518 hT w272961 w449104 (Real.sqrt_nonneg _) hsq
  have w862800 := v477383.w879698 w436837 (show _ ≤ 2 * Θ ^ (-((A + 5 : ℕ) : ℝ)) + 300 * w648824.v670591 sc 6 by linarith)
  have w547519 := w524132.v105279 (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => q') hT he w946175 w610489 w810743
    w650669 w951511 w925897 w504167 (fun _ => w157548 _ _ (by linarith)) (fun _ => w672429 _ w969268)
    (fun _ => w157548 _ _ ((mul_le_mul_of_nonneg_right w926830 w404670.le).trans hq₀)) (fun _ => w672429 _ w228643) w862800 w939206 w194743 w582906
    (fun P => w984647.w338885 g hf P) (fun P => w664613.w456076 sc.n ϖ r 0 g hf P) w874929 w352859
  refine v052466.w953472.mono sc.ω w547519 (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

end w920300.v359527.w701144
