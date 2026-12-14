module
public import P.M06398

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580

set_option maxHeartbeats 800000 in
theorem w214310 (κ : ℕ) (hκ : 10 ≤ κ) :
    ∃ c c' : ℕ, 3 * κ ≤ c ∧ ∀ (m : ℕ) (ℓ : ℝ) (sc : w816080) (g : w566519) (L : ℕ),
      c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc.Y ≤ 4 * sc.lo → w111917 c' sc g →
      Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
      (m : ℝ) ^ c' ≤ Real.exp (L * g.η) →
      4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η) →
      (m : ℝ) ^ c' ≤ sc.T →
      ∃ (h k : ℕ) (S G : ℝ),
        w264242 κ sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) ∧
        S ^ 3 ≤ (m : ℝ) ^ c' ∧ sc.τ ≤ v918804 S ∧ sc.e ≤ ((m : ℝ) ^ 30)⁻¹ ∧
        (∀ w875734 : ℕ, sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ w875734 → Real.log w875734 ≤ m * ℓ ^ 2 →
          w755899 κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) (2 * m) w875734) ∧
        (∀ q : ℕ, sc.Y * (g.β * sc.T) ^ c' ≤ q → Real.log q ≤ m * ℓ ^ 2 →
          w755899 κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) 1 q) := by
  refine ⟨40 * κ + 2, 10 ^ 7 * κ ^ 3, by omega, ?_⟩
  intro m ℓ sc g L w672386 w788689 hn w972640 hR w146394 w364097 w033673 hη w218792 htop hT
  obtain ⟨⟨he, w665466⟩, hK, w491383, w874779, hlo, hΛ, hfl, w223238, w594193⟩ := hR
  set c' := 10 ^ 7 * κ ^ 3 with hc'
  set a := 40 * κ * κ + 40 * κ + 4 with ha
  have w053627 : 100 ≤ κ * κ := by nlinarith
  have w809222 : 1000 ≤ κ * κ * κ := by nlinarith
  have w780622 : c' = 10 ^ 7 * (κ * κ * κ) := by rw [hc']; ring
  have w094685 : (40 * κ + 1) * κ ≤ c' := by rw [w780622]; nlinarith
  have w423175 : a + (a + 40 * κ) * κ ≤ c' := by rw [w780622, ha]; nlinarith
  have hq3 : 2000 * κ * 1000 ≤ c' := by rw [w780622]; nlinarith
  have hq4 : 40 * κ * 20 ≤ c' := by rw [w780622]; nlinarith
  have w055263 : a + 3 ≤ c' := by nlinarith
  have w029467 : 40 * κ * 3 ≤ c' := by nlinarith
  have w150807 : 40 * κ + 2 + 3 ≤ c' := by nlinarith
  have w720522 : 10 ^ 6 ≤ c' := by rw [w780622]; nlinarith
  have w420262 : 40 * κ * κ ≤ c' := by rw [w780622]; nlinarith
  have w067539 : 40 * κ + 4 ≤ a := by rw [ha]; nlinarith
  have w452405 : 40 * κ * κ ≤ a := by rw [ha]; nlinarith
  have hmN : 10 ^ 6 ≤ m := le_trans w720522 w672386
  have hm : (10 : ℝ) ^ 6 ≤ m := by exact_mod_cast hmN
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w762171 : (m : ℝ) ≤ (m : ℝ) ^ c' := le_self_pow₀ hm1 (by omega)
  have w459353 : (m : ℝ) ≤ sc.T := w762171.trans hT
  have w104794 : ∀ p q : ℕ, p ≤ q → (m : ℝ) ^ p ≤ sc.T ^ q := fun p q hpq =>
    (pow_le_pow_left₀ hm0.le w459353 p).trans (pow_le_pow_right₀ w857782 hpq)
  have w337249 : ∀ p : ℕ, p ≤ c' → sc.T ^ p ≤ g.β := fun p hp => (pow_le_pow_right₀ w857782 hp).trans w874779
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w814361 : (0 : ℝ) < g.β := g.w751549
  set B := g.β * sc.T with hB
  have hB1 : (1 : ℝ) ≤ B := one_le_mul_of_one_le_of_one_le w195375 w857782
  have hB0 : (0 : ℝ) < B := by linarith
  have w703352 : sc.T ≤ B := le_mul_of_one_le_left w404670.le w195375
  have w172686 : (m : ℝ) ≤ B := w459353.trans w703352
  have w790301 : ∀ p : ℕ, p ≤ c' → B ^ p ≤ B ^ c' := fun p hp => pow_le_pow_right₀ hB1 hp
  have w713276 : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.w654244
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := w713276
  have w726002 : sc.lo ≤ sc.Y := ((sc.w694196 P₀ hP₀).1).trans (sc.w694196 P₀ hP₀).2
  have w971163 : 0 < sc.lo := lt_of_lt_of_le (by positivity) hlo
  have w837082 : (c' : ℝ) * Real.log B ≤ ℓ := by
    rw [← Real.log_pow]
    calc Real.log (B ^ c') ≤ Real.log sc.Y := Real.log_le_log (by positivity) (hlo.trans w726002)
      _ ≤ ℓ := w146394
  have w987004 : 1 ≤ Real.log B := by
    have h1 : Real.exp 1 ≤ B := by linarith [Real.exp_one_lt_d9, sc.w487912]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log B := Real.log_le_log (Real.exp_pos 1) h1
  have w732008 : (10 : ℝ) ^ 6 ≤ (c' : ℝ) := by exact_mod_cast w720522
  have w231581 : 200 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_left w987004 (by positivity : (0 : ℝ) ≤ c')
    linarith
  have w701380 : ∀ p : ℕ, p ≤ c' → (p : ℝ) * Real.log B ≤ ℓ := fun p hp =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by linarith)).trans w837082
  set ev := Real.exp ((L : ℝ) * g.η) with w000881
  have w215382 : 0 < ev := Real.exp_pos _
  have w915726 : (m : ℝ) ^ c' ≤ ev := w218792
  set wd := g.β * ev * (m : ℝ) ^ (40 * κ + 2) with w721472
  have w807260 : 0 < wd := mul_pos (mul_pos w814361 w215382) (pow_pos hm0 _)
  have w389342 : ev ≤ Real.exp (g.K * g.η) := by
    have h1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hm1)
        (one_le_pow₀ (n := 40 * κ + 2) hm1)
      linarith
    have h2 : g.β * ev ≤ g.β * Real.exp (g.K * g.η) :=
      calc g.β * ev = g.β * ev * 1 := by ring
        _ ≤ g.β * ev * (4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * ((m : ℝ) ^ 2 * wd) := by rw [w721472]; ring
        _ ≤ _ := htop
    exact le_of_mul_le_mul_left h2 w814361
  have w407946 : ev ≤ sc.T := w389342.trans w491383
  have w205082 : 4 * ((m : ℝ) ^ 2 * wd) ≤ B := htop.trans (mul_le_mul_of_nonneg_left w491383 w814361.le)
  set S := (m : ℝ) ^ (40 * κ) with hS
  have hS0 : 0 < S := pow_pos hm0 _
  have w351207 : (m : ℝ) ≤ S := le_self_pow₀ hm1 (by omega)
  have hSB : S ≤ B ^ (40 * κ) := pow_le_pow_left₀ hm0.le w172686 _
  have hX : 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B ^ (40 * κ + 1) :=
    calc 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B * B ^ (40 * κ) :=
          mul_le_mul w205082 hSB hS0.le hB0.le
      _ = B ^ (40 * κ + 1) := by ring
  have hXκ : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ B ^ c' := by
    refine (pow_le_pow_left₀ (by positivity) hX κ).trans ?_
    rw [← pow_mul]
    exact w790301 _ w094685
  have w702144 : Real.log S ≤ ℓ := by
    rw [hS, Real.log_pow]
    refine le_trans ?_ (w701380 (40 * κ) (by omega))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hm0 w172686) (by positivity)
  set G := B ^ (2000 * κ) with hG
  have w817782 : Real.log G ≤ ℓ := by
    rw [hG, Real.log_pow]
    exact w701380 _ (by omega)
  set k := m ^ a with hk
  have w942730 : (k : ℝ) = (m : ℝ) ^ a := by rw [hk]; push_cast; ring
  have hA1 : m ^ 6 < 2 ^ (Nat.log 2 (m ^ 6) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hA2 : 2 ^ Nat.log 2 (m ^ 6) ≤ m ^ 6 := Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega))
  have w427030 : 2 ^ (Nat.log 2 (m ^ 6) + 1) ≤ 2 * m ^ 6 := by rw [pow_succ]; linarith
  refine ⟨Nat.log 2 (m ^ 6) + 1, k, S, G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have w302204 : S ^ κ ≤ (k : ℝ) := by
      rw [w942730, hS, ← pow_mul]
      exact pow_le_pow_right₀ hm1 w452405
    have w094430 : ∀ P ∈ sc.ω.S, (0 : ℝ) < (P : ℝ) := fun P hP =>
      lt_of_lt_of_le w971163 (sc.w694196 P hP).1
    exact
      { w219248 := ⟨by linarith, by
            rw [hS, hG, ← pow_mul]
            calc (m : ℝ) ^ (40 * κ * 50) ≤ B ^ (40 * κ * 50) := pow_le_pow_left₀ hm0.le w172686 _
              _ = B ^ (2000 * κ) := by ring,
          w817782.trans (w364097.trans w351207), by
            rw [hG, ← pow_mul]
            exact (w790301 _ hq3).trans hΛ⟩
        m_ge := hm
        w378657 := w231581
        w182705 := by
          have h1 : 200 * ℓ ≤ ℓ ^ 2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right w231581 (by linarith)
          calc (200 * ℓ) ^ κ ≤ (ℓ ^ 2) ^ κ := pow_le_pow_left₀ (by linarith) h1 κ
            _ = ℓ ^ (2 * κ) := by rw [← pow_mul]
            _ ≤ ℓ ^ (40 * κ + 2) := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ m := w033673
        w451418 := hκ
        w414919 := le_refl _
        w769409 := w702144
        w911401 := w817782
        w278835 := fun P hP => (Real.log_le_log (w094430 P hP) (sc.w694196 P hP).2).trans w146394
        thin := by
          intro P hP
          obtain ⟨h1, h2⟩ := w223238 P hP
          refine ⟨h1, h2.trans ?_⟩
          have hST : S ^ κ ≤ sc.T ^ c' := by
            rw [hS, ← pow_mul]
            exact w104794 _ _ w420262
          have hinv : (sc.T ^ c')⁻¹ ≤ (S ^ κ)⁻¹ := inv_anti₀ (pow_pos hS0 _) hST
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        w024252 := hXκ.trans (hlo.trans hfl.le)
        w148463 := hXκ.trans hΛ
        w014980 := (pow_le_pow_left₀ (by positivity) w205082 4).trans (pow_le_pow_right₀ hB1 (by omega))
        w911430 := by
          show (S * ev) ^ κ ≤ g.β
          have h1 : S * ev ≤ sc.T ^ (40 * κ + 1) := by
            rw [pow_succ]
            exact mul_le_mul (w104794 _ _ le_rfl) w407946 w215382.le (by positivity)
          refine (pow_le_pow_left₀ (by positivity) h1 κ).trans ?_
          rw [← pow_mul]
          exact w337249 _ w094685
        w354613 := w302204
        w682410 := by
          show 2 * ((m : ℝ) * wd) ≤ (k : ℝ) * (g.β * ev)
          rw [w942730]
          have h1 : 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) ≤ (m : ℝ) ^ a :=
            calc 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 4) := by ring
              _ ≤ (m : ℝ) ^ a := pow_le_pow_right₀ hm1 w067539
          calc 2 * ((m : ℝ) * wd) = 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [w721472]; ring
            _ ≤ (m : ℝ) ^ a * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        w449399 := by
          show 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ ev
          rw [w942730]
          calc 8 * (m : ℝ) ^ a * (m : ℝ) ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ a * (m : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                  (by positivity)
            _ = (m : ℝ) ^ (a + 3) := by ring
            _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 w055263
            _ ≤ ev := w915726
        w384140 := by
          show 6 * ((m : ℝ) ^ 2 * wd) ≤ ev * (g.β * ev)
          have h1 : 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) ≤ ev :=
            calc 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 2 + 3) := by ring
              _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 w150807
              _ ≤ ev := w915726
          calc 6 * ((m : ℝ) ^ 2 * wd) = 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [w721472]; ring
            _ ≤ ev * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        w791892 := by
          show (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
          rw [w942730, hS]
          calc (m : ℝ) ^ a * ((m : ℝ) ^ a * (m : ℝ) ^ (40 * κ)) ^ κ
              = (m : ℝ) ^ (a + (a + 40 * κ) * κ) := by ring
            _ ≤ sc.T ^ (a + (a + 40 * κ) * κ) := w104794 _ _ le_rfl
            _ ≤ g.β := w337249 _ w423175
        w622578 := le_refl _
        top_le := htop
        w551512 := hη.trans (inv_anti₀ (pow_pos hm0 _) (pow_le_pow_right₀ hm1 (by omega)))
        w904357 := by exact_mod_cast hA1.le
        w349825 := by exact_mod_cast w427030
        w848826 := by
          rcases Nat.eq_zero_or_pos L with h0 | h0
          · exfalso
            have h1 : ev = 1 := by rw [w000881, h0]; simp
            have h2 : (m : ℝ) ≤ 1 := w762171.trans (w915726.trans h1.le)
            linarith
          · exact h0 }
  · rw [hS, ← pow_mul]
    exact pow_le_pow_right₀ hm1 w029467
  · show sc.τ ≤ S⁻¹ ^ 20
    have he0 := sc.w126749
    have w251178 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]
      linarith [sc.w174030, (div_le_one w404670).mpr w857782, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) w251178 (by norm_num)
      _ ≤ sc.e := div_le_self he0.le w857782
      _ ≤ (sc.T ^ c')⁻¹ := he
      _ ≤ (S ^ 20)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          rw [hS, ← pow_mul]
          exact w104794 _ _ hq4
      _ = S⁻¹ ^ 20 := by rw [inv_pow]
  · exact he.trans (inv_anti₀ (by positivity) (w104794 _ _ (by omega)))
  · intro w875734 hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have w768970 := (sc.w694196 P hP).2
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    refine le_trans ?_ hq
    exact mul_le_mul (pow_le_pow_left₀ hP0 w768970 _) hXκ (by positivity)
      (pow_nonneg (by linarith [w971163, w726002]) _)
  · intro q hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have w768970 := (sc.w694196 P hP).2
    refine le_trans ?_ hq
    rw [pow_one]
    exact mul_le_mul w768970 hXκ (by positivity) (by linarith [w971163])

end w883580
