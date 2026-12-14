module

public import P.M98043
public import P.M57399
public import P.M34069
public import P.M06661
public import P.M93486
public import P.M88473
public import P.M96223
public import P.M00699
public import P.M01033
public import P.M52460
public import P.M27408
public import P.M29541
public import P.M94006
public import P.M06913
public import P.M92256
public import P.M84674
public import P.M99748
public import P.M49100
public import P.M60501

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v426013

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

set_option maxHeartbeats 800000 in
theorem w096805 (hH : w416668) : ∃ (w269188 : ℕ) (C₃ : ℝ), 0 < C₃ ∧ ∀ ce : ℕ, w269188 ≤ ce →
    ∀ β₀ cr w050332 : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < cr → 0 < w050332 → ∃ C : ℝ, 0 < C ∧
    ∀ (ϑ C' A'' : ℝ) (cg : ℕ), 0 < ϑ → ∃ A₁ h₁ : ℝ, 20 ≤ A₁ ∧ 0 < h₁ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ),
    ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₁) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] (w914655 : Φ × Fin (r + 1) → w189047) (eq eq₁ G' : ℕ),
      cr * n ≤ r → r ≤ n → (Fintype.card Φ : ℝ) ≤ x ^ a → (G' : ℝ) ≤ C' * Real.log x →
      (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq → (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 → eq₁ ≤ eq →
      (eq : ℝ) - eq₁ ≤ w050332 * n →
    ∃ (h₀ M' w052785 : ℕ), 1 ≤ M' ∧ ((w809580 (w558871 β₀) r h₀ * M' : ℕ) : ℝ) ≤ x ^ a' ∧
      10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ ∧ ((w052785 + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 ∧
    ∀ (w : w178017) (sc : w816080) (h : ℝ), w665743.w864537 ce c B x sc h → sc.n = n →
      (r + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((w052785 : ℝ) - 1) * Real.log 2 ∧
      ∀ (E D R o ν U δ δ₁ w658058 : ℝ)
        (S : w737879 w sc h η (w558871 β₀) r Φ (2 ^ eq) (2 ^ eq₁) w914655 ⌊Real.log (x ^ (-A₁)) / η⌋
          D R o ν (3 * n * Real.log sc.Y) U δ δ₁
          (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))))
        (ζ : ∀ α : Φ × Fin (r + 1), w551197 w sc (2 ^ eq) ((w914655 α).w321324 h η)),
        0 ≤ E → E ≤ (n : ℝ) ^ 3 →
        D ≤ h * (∑ α, w189047.wt (w914655 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
          w050332 * h * Fintype.card (Φ × Fin (r + 1)) * (E + n ^ 2) →
        R ≤ x * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) → o ≤ sc.T ^ (-(13 / 20 : ℝ)) →
        ν ≤ Real.sqrt (w050332 * r * Fintype.card (Φ × Fin (r + 1))) →
        sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
        δ ≤ x ^ (-(A₁ / 4)) → δ₁ ≤ x ^ (-(A₁ / 4)) →
        (∀ α, w648824.w464626 (ζ α)) → w658058 ≤ (n : ℝ) ^ (-C₃) + x ^ (-(A₁ / 3)) →
        w623087 S.y (w889322.v361912 fun α => (ζ α).tow889322) (w658058 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        Nonempty (w992209 w sc h η r (Λ := Fin (w809580 (w558871 β₀) r h₀) × Fin M')
          (fun α => w137773 η (w558871 β₀) r h₀ α.1) (fun s => w052785 + (G' + 1) * s)
          (C * (E + n ^ 2 * Real.log n)) n (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-A''))) := by
  obtain ⟨w761722, w371594, hP⟩ := w167928.w958159 hH
  obtain ⟨w463234, w021520, w473844, w686387, hL⟩ := w167928.w153073 hH
  obtain ⟨w308147, hF⟩ := w167928.w707852 (max w371594 w021520 + 10 ^ 8)
  refine ⟨max w761722 (max w463234 w308147), 3, by norm_num, fun ce hce β₀ cr w050332 hβ₀ w183792 w652731 w614353 => ?_⟩
  have w181038 : w761722 ≤ ce := le_trans (le_max_left _ _) hce
  have w361256 : w463234 ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have w366388 : w308147 ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  have hβ : 0 < w558871 β₀ := lt_min (by linarith) (by norm_num)
  obtain ⟨CP, w593578, w095606, hP'⟩ := hP ce w181038 (w558871 β₀) w050332 hβ w614353
  obtain ⟨w809109, hL'⟩ := hL ce w361256
  obtain ⟨cF, hF'⟩ := hF ce w366388
  refine ⟨w473844 * (CP + 1), by positivity, fun ϑ C' A'' cg w370961 => ?_⟩
  set K : ℕ := max w371594 w021520 + 10 ^ 8 with hK
  set A : ℝ := |A''| + 4 with hA
  have w848249 : 4 ≤ A := by have := abs_nonneg A''; linarith
  set A₁ : ℝ := 30 * A + 40 with hA₁
  refine ⟨A₁, K * (A₁ + 2) + 20 * A + 20, by linarith, by positivity, fun a => ?_⟩
  set b : ℝ := |a| + A₁ + 2 * A + 10 with hb
  set cS : ℕ := max w593578 (max (w809109 * 2100) (max cF cg)) + 1 with w234599
  refine ⟨|a| + 10 + b * 10 ^ 7, cS * ⌈b⌉₊, fun B => ?_⟩
  obtain ⟨w335080, w635304, hS⟩ := w167928.w229516 K cS ϑ (100 * (6 * A + 8)) B w370961
    (le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) _)) (Nat.le_add_left 1 _)
  set β : ℝ := w558871 β₀ with w499597
  have w631328 : β ≤ 1 / 500 := min_le_right _ _
  have w122648 : β ≤ β₀ / 3 := min_le_left _ _
  have w860387 : w593578 ≤ cS := Nat.le_succ_of_le (le_max_left _ _)
  have w916902 : w809109 * 2100 ≤ cS := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hcF : cF ≤ cS :=
    Nat.le_succ_of_le (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hcg : cg < cS :=
    Nat.lt_succ_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have w334987 : w371594 ≤ K := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have w307411 : w021520 ≤ K := (le_max_right _ _).trans (Nat.le_add_right _ _)
  set Λ : ℝ := 10 ^ 6 / β₀ + 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + w050332 + CP + |a| + A + 1) with w629838
  obtain ⟨x₁, hx₁, hN⟩ := w880347.w433529 Λ ϑ (10 ^ 4 * (CP + 1)) w370961
  refine ⟨max (max w335080 x₁) 1, le_max_right _ _, fun x hx η hη w018422 n hn hn' r Φ _ _ _ w914655 eq eq₁ G'
    w057126 hrn hΦ hG' heq heq' w221230 w386024 => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxS : w335080 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  obtain ⟨w073032, w336742, w271309, w276036, w072137⟩ :=
    hN x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  have w004160 : 0 < 1 / β := one_div_pos.mpr hβ
  have w780940 := div_pos (by norm_num : (0 : ℝ) < 10 ^ 4) hβ
  have w004968 := div_pos (by norm_num : (0 : ℝ) < 10 ^ 6) hβ₀
  have hB0 := abs_nonneg B
  have w975611 := abs_nonneg C'
  have ha0 := abs_nonneg a
  have w453616 : 10 ^ 6 / β₀ ≤ Λ := by
    rw [w629838]; linarith only [w780940, hB0, w975611, ha0, w614353, w095606, w848249]
  have w099661 : 10 ^ 4 / β ≤ Λ := by
    rw [w629838]; linarith only [w004968, hB0, w975611, ha0, w614353, w095606, w848249]
  have w561839 : 10 ^ 4 * (|B| + |C'| + w050332 + CP + |a| + A + 1) ≤ Λ := by
    rw [w629838]; linarith only [w780940, w004968]
  have w272653 : 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + w050332 + CP + |a| + A + 1) ≤ Λ := by
    rw [w629838]; linarith only [w004968]
  have w998073 : 0 < 300 / β := div_pos (by norm_num) hβ
  have w262360 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have w229907 : 10 ^ 4 ≤ Real.log x := by linarith only [w336742, w561839, hB0, w975611, ha0, w614353, w095606, w848249]
  have w501123 : 10 ^ 4 ≤ x := by linarith only [w073032, w561839, hB0, w975611, ha0, w614353, w095606, w848249]
  have hPL : 3 * |B| + |C'| + w050332 + 300 / β + 30 ≤ Real.log x := by
    have w018363 : 300 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [w336742, w272653, w018363, hB0, w975611, ha0, w614353, w095606, w848249]
  have w332909 : 62 / β ≤ x := by
    have : 62 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, w099661, w073032]
  have hxr : ∀ p : ℝ, 0 ≤ x ^ p := fun p => Real.rpow_nonneg hx0.le p
  have hxn : ∀ m : ℕ, x ^ (m : ℝ) = x ^ m := fun m => Real.rpow_natCast x m
  have hmono : ∀ p q : ℝ, p ≤ q → x ^ p ≤ x ^ q := fun p q h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hpn : ∀ (m : ℕ) (q : ℝ), (m : ℝ) ≤ q → x ^ m ≤ x ^ q := fun m q h => by
    rw [← hxn m]; exact hmono _ _ h
  have w319133 : ∀ (p : ℝ) (m : ℕ), x ^ p * x ^ m = x ^ (p + m) := fun p m => by
    rw [← hxn m, ← Real.rpow_add hx0]
  have w116112 : ∀ q : ℝ, 1 ≤ q → x ≤ x ^ q := fun q h => by
    have := hpn 1 q (by exact_mod_cast h); simpa using this
  have w362824 : Real.log x ^ 6 ≤ x := by
    have h1 := hmono (1 / 2) 1 (by norm_num)
    rw [Real.rpow_one] at h1
    have w911673 := pow_nonneg w262360 6
    nlinarith only [h1, w072137, w911673, w095606]
  have hnx : (n : ℝ) ≤ x := hn'.trans (by simpa using hmono (0.95 : ℝ) 1 (by norm_num))
  have w520164 : 10 ^ 4 ≤ (n : ℝ) := by linarith only [w271309, hn, w561839, hB0, w975611, ha0, w614353, w095606, w848249]
  have w753805 : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have w076686 : (w021946 β r : ℝ) ≤ 60 * n / β + 1 := (w880347.w239069 hβ w631328 w501123 w332909 hnx w753805).1
  have w368622 : (w021946 β r : ℝ) + 1 ≤ x ^ 2 := (w880347.w239069 hβ w631328 w501123 w332909 hnx w753805).2
  have hr1 : (r : ℝ) + 1 ≤ 2 * x := by linarith only [w753805, hnx, w501123]
  have w763155 : (Fintype.card Φ : ℝ) ≤ x ^ |a| := hΦ.trans (hmono _ _ (le_abs_self a))
  have hG'' : (G' : ℝ) ≤ |C'| * Real.log x := hG'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) w262360)
  obtain ⟨k, w578897, w053627⟩ := exists_nat_pow_near (Real.one_le_rpow hx1 (by linarith : (0 : ℝ) ≤ 2 * A + 2))
    (by norm_num : (1 : ℝ) < 2)
  set h₀ : ℕ := k + 1 with hh₀
  set Θ : ℝ := x ^ b with w064149
  have w225564 : 0 ≤ Θ := Real.rpow_nonneg hx0.le _
  set N₂ : ℕ := ⌈Θ ^ 450⌉₊ with hN₂
  set N₃ : ℕ := ⌈(Θ ^ 2100) ^ 300⌉₊ with hN₃
  set N₄ : ℕ := ⌈(Θ ^ 2100) ^ 700⌉₊ with w563458
  have w420811 : x ≤ Θ := w116112 b (by linarith only [ha0, w848249])
  have w763336 : 10 ^ 4 ≤ Θ := le_trans w501123 w420811
  have w511562 : 0 < Θ := Real.rpow_pos_of_pos hx0 _
  have w650868 : 1 ≤ Θ := by linarith only [w763336]
  have h2h : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2) := by rw [hh₀, pow_succ]; linarith only [w578897]
  have w982266 : (N₂ : ℝ) ≤ 2 * Θ ^ 450 := w880347.w801928 (one_le_pow₀ w650868)
  have w167620 : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300 := w880347.w801928 (one_le_pow₀ (one_le_pow₀ w650868))
  have w015241 : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700 := w880347.w801928 (one_le_pow₀ (one_le_pow₀ w650868))
  have w183278 : 1 ≤ Fintype.card Φ * N₂ * N₃ * N₄ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.ceil_pos.mpr (pow_pos w511562 _)))
      (Nat.ceil_pos.mpr (pow_pos (pow_pos w511562 _) _))) (Nat.ceil_pos.mpr (pow_pos (pow_pos w511562 _) _))
  have w918442 : ((w809580 β r h₀ * (Fintype.card Φ * N₂ * N₃ * N₄) : ℕ) : ℝ) ≤ x ^ (|a| + 10 + b * 10 ^ 7) :=
    w880347.w069582 (w := w021946 β r) (c := Fintype.card Φ) w501123 (by linarith only [w848249]) w064149
      (by linarith only [ha0, w848249, hA₁]) w368622 h2h w763155 w982266 w167620 w015241
  have w040996 : 10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ := by
    have := w116112 (2 * A + 2) (by linarith only [w848249]); linarith only [this, w053627, w453616, w073032]
  have w560608 : ((6 * n + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 :=
    w880347.w174030 (by linarith only [hPL, hB0, w614353, w998073]) (by linarith only [w229907]) hrn hG''
  refine ⟨h₀, Fintype.card Φ * N₂ * N₃ * N₄, 6 * n, w183278, w918442, w040996, w560608, fun w sc h w634621 w143865 => ?_⟩
  subst w143865
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith only [w879478])).trans w634621.w712866
  have w767044 : (0 : ℝ) < h := by linarith only [w420040]
  have hb₀ : (2 : ℝ) ≤ A₁ + 2 := by linarith only [w848249, hA₁]
  have w360808 : A₁ + 2 ≤ b := by linarith only [ha0, w848249, hA₁]
  have hab : a ≤ b := by linarith only [le_abs_self a, w848249, hA₁]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) (max w371594 w021520))
  have hKA : A₁ + 2 ≤ (K : ℝ) * (A₁ + 2) := by nlinarith only [hK1, w848249, hA₁]
  have w705177 : η ≤ x ^ (-((K : ℝ) * (A₁ + 2))) :=
    w018422.trans (hmono _ _ (by linarith only [w848249]))
  have hW : (Fintype.card (w386538 Φ β r) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) * ((w021946 β r : ℝ) + 1) := by
    simp only [w386538, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w036113 : (Fintype.card (w386538 Φ β r) : ℝ) ≤ x ^ b := by
    rw [hW]; exact w880347.v728609 w501123 w763155 hr1 w368622 (by linarith only [w848249, hA₁])
  obtain ⟨hSt, w941284⟩ := hS (ce := ce) (b₀ := A₁ + 2) (b := b) (a := a) (M := Fintype.card (w386538 Φ β r))
    hxS w634621 hn hn' hb₀ w360808 hab hη w705177 w036113
  obtain ⟨w889606, heF, w112154, w597920, w726002, w556666, w181890, w695984, w774032, w706518⟩ :=
    hF' hx1 (w167928.w456370.mono hx1 hcF le_rfl le_rfl hSt)
  have hn1 : 1 ≤ sc.n := by exact_mod_cast (show (1 : ℝ) ≤ sc.n by linarith only [w520164])
  set k₀ : ℤ := ⌊Real.log (x ^ (-A₁)) / η⌋ with w079982
  set M₀ : ℕ := Fintype.card (Φ × Fin (r + 1)) with w140021
  set δ' : ℝ := x ^ (-(A₁ / 4)) with w472162
  refine ⟨?_, fun E D R o ν U δ δ₁ w658058 S ζ w076856 hE hD hR ho hν hU hU' hδ hδ₁ hζ w100275 w993545 => ?_⟩
  · exact w880347.w536193 hrn w520164 w879478 (Real.log_le_log (by linarith only [w879478]) w112154) hcg.le hSt.w731378
  set w872107 : ℝ := max w658058 0 with w137612
  obtain ⟨S', hS'⟩ := w920300.Base.w737879.mono S hD hR ho hν le_rfl le_rfl hδ hδ₁ le_rfl le_rfl
  have w174029 : w623087 S'.y (w889322.v361912 fun α => (ζ α).tow889322) (w872107 * Real.sqrt M₀) := by
    rw [hS']
    intro X hX
    exact (w993545 X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have w458178 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη
  have w872672 : η ≤ x⁻¹ := by
    refine w018422.trans ?_
    rw [← Real.rpow_neg_one]
    exact hmono _ _ (by linarith only [hKA, w848249, hA₁])
  have w852013 : x⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith only [w501123])
  have w387727 : η ≤ 1 := by linarith only [w872672, w852013]
  have w333829 : η ≤ β / 100 := by
    have h1 : 100 / β ≤ x := le_trans (div_le_div_of_nonneg_right (by norm_num) hβ.le) (w099661.trans w073032)
    have h2 : x⁻¹ ≤ (100 / β)⁻¹ := inv_anti₀ (div_pos (by norm_num) hβ) h1
    rw [inv_div] at h2; exact w872672.trans h2
  have w701365 : 1 ≤ r := by
    have h1 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos w652731 (by linarith only [w520164])) w057126
    have : 0 < r := by exact_mod_cast h1
    omega
  have w329363 : k₀ ≤ 0 := by
    apply Int.floor_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ w458178.le
    rw [Real.log_rpow hx0]; nlinarith only [w262360, w848249, hA₁]
  have w985632 : v468098.v037641 h η β r k₀ := ⟨w767044, hβ, by linarith only [w631328], w458178, w333829, w701365, w329363⟩
  have hxA : x ≤ x ^ (A₁ + 2) := w116112 _ (by linarith only [w848249, hA₁])
  have w716148 : x ^ 2 ≤ x ^ (A₁ + 2) := hpn 2 _ (by push_cast; linarith only [w848249, hA₁])
  have w054090 : (w021946 β r : ℝ) ≤ x ^ (A₁ + 2) := by linarith only [w368622, w716148]
  have w678490 : 1 / β ≤ x ^ (A₁ + 2) := by
    have : 1 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, w099661, w073032, hxA]
  have w850138 : Real.exp (-(k₀ * η)) ≤ x ^ (A₁ + 2) :=
    w681378.w343505 (by linarith only [w501123]) (by linarith only [w848249, hA₁]) w458178 w387727
  have w190816 : (M₀ : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [w140021]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w022806 : (1 : ℝ) ≤ M₀ := by
    have h1 : (1 : ℝ) ≤ Fintype.card Φ := by exact_mod_cast Fintype.card_pos (α := Φ)
    rw [w190816]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) r]
  have w104325 : (M₀ : ℝ) ≤ x ^ |a| * (2 * x) := by
    rw [w190816]; exact mul_le_mul w763155 hr1 (by positivity) (hxr _)
  have w864937 : x * Real.sqrt M₀ ≤ Θ := w880347.v351515 w501123 w022806 w104325 (by linarith only [w848249, hA₁])
  have w876376 : (eq : ℝ) ≤ x ^ 2 := w880347.w530586 (by linarith only [w229907]) w362824 (Nat.cast_nonneg _) hnx heq'
  have w203211 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have w329053 : (eq : ℝ) * Real.log 2 ≤ x ^ 2 :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) w203211).trans w876376
  have w834589 : (eq : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) := w329053.trans w716148
  have w203719 : δ' ≤ 1 / 100 := w880347.w185282 (by linarith only [w501123]) (by linarith only [w848249, hA₁])
  have w208491 : w872107 ≤ 1 := by
    have hnr : (sc.n : ℝ) ^ (-3 : ℝ) ≤ 1 / 100 := w880347.w185282 (by linarith only [w520164]) (by norm_num)
    have hx3 : x ^ (-(A₁ / 3)) ≤ 1 / 100 := w880347.w185282 (by linarith only [w501123]) (by linarith only [w848249, hA₁])
    exact max_le (by linarith only [w100275, hnr, hx3]) zero_le_one
  have w169137 : ∀ α, 0 ≤ w189047.wt (w914655 α) η r 0 ⌈Real.log 1.9 / η⌉ := fun α => w148757.w716387 _ w458178.le _ _ _
  have w836314 := w880347.w011560 w914655 (fun α j k => (S.w153901 α j k).trans (w318257.w751303 _ _ _ _ _ _))
    (c := 1.9) w458178 w387727 (by norm_num) (by norm_num) (w753805.trans hnx)
  have hS0 : 0 ≤ ∑ α, w189047.wt (w914655 α) η r 0 ⌈Real.log 1.9 / η⌉ := Finset.sum_nonneg fun α _ => w169137 α
  have w660189 : 5 + 2 * w050332 ≤ x := by linarith only [w561839, w073032, hB0, w975611, ha0, w095606, w848249, w614353]
  have w800926 : 5 + 2 * CP ≤ x := by linarith only [w561839, w073032, hB0, w975611, ha0, w095606, w848249, w614353]
  have w435560 : 0 ≤ h * (∑ α, w189047.wt (w914655 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      w050332 * h * M₀ * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg w767044.le hS0) (by positivity))
      (mul_nonneg (mul_nonneg (mul_nonneg w614353.le w767044.le) (Nat.cast_nonneg _)) (by positivity))
  have w956511 : h * (∑ α, w189047.wt (w914655 α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      w050332 * h * M₀ * (E + sc.n ^ 2) ≤ h * Θ := by
    exact w865860.v050269 hx1 w767044.le w614353.le hS0 w836314 w104325 (by positivity) w329053 w076856 hE hnx w660189
      (w880347.w500968 w501123 (by linarith only [w848249, hA₁]))
  obtain ⟨w196966, w252322, w392372⟩ := w143270.w265185 (Y := sc.Y) (w := w021946 β r) hβ w614353 hPL w229907 hn1 hrn w076686
    hG'' heq w221230 w386024 w634621.w771002
  have w404039 : eq₁ - 3 * w021946 β r - 9 * sc.n ≤ eq := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans w221230)
  obtain ⟨w647810, w529339, w571915, w996688⟩ := w087371.w498829 (A₁ := A₁) (h₁ := (K : ℝ) * (A₁ + 2) + 20 * A + 20)
    (CP := CP) (w658058 := w872107) (eq := eq) (eA := eq₁ - 3 * w021946 β r - 9 * sc.n) w848249 hA₁
    (by nlinarith only [hKA, w848249, hA₁]) (by nlinarith only [hKA, w848249, hA₁]) w095606 w501123 w458178 w018422 hn1 hnx w262360 w362824
    (w276036.trans hn) heq' w404039 w053627 h2h (le_max_right _ _)
    (max_le w100275 (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hxr _)))
  obtain ⟨w660203⟩ := hP' (w743383 := x ^ (A₁ + 2)) (Θ := Θ) (k₀ := k₀) hx1
    (w167928.w456370.mono hx1 w860387 w334987 le_rfl hSt) w985632 w054090 w678490 w850138 S' ζ hζ w174029 hU hU'
    (by positivity) w864937 (Real.rpow_nonneg (by linarith only [w879478]) _) le_rfl hrn w834589
    (Real.rpow_nonneg hx0.le _) w203719 (Real.rpow_nonneg hx0.le _) w203719 (le_max_right _ _) w208491 w076856 hE
    w435560 w956511 le_rfl (Real.sqrt_nonneg _) le_rfl w221230 w386024 w196966 w647810
  set eA : ℕ := eq₁ - 3 * w021946 β r - 9 * sc.n with w703266
  have w732572 : (Fintype.card (w386538 Φ β r × Fin N₂) : ℝ) = Fintype.card (w386538 Φ β r) * N₂ := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w617538 : (Fintype.card (w386538 Φ β r × Fin N₂) : ℝ) ≤ 2 * Θ ^ 451 := by
    rw [w732572]
    calc (Fintype.card (w386538 Φ β r) : ℝ) * N₂ ≤ Θ * (2 * Θ ^ 450) :=
          mul_le_mul w036113 w982266 (Nat.cast_nonneg _) w225564
      _ = 2 * Θ ^ 451 := by ring
  have w773304 : 1 ≤ N₂ := Nat.ceil_pos.mpr (pow_pos w511562 _)
  have w127793 : (Θ ^ 2100) ^ 300 ≤ N₃ := Nat.le_ceil _
  have w620574 : (Θ ^ 2100) ^ 700 ≤ N₄ := Nat.le_ceil _
  have w082330 : 2 * Θ ^ 451 ≤ Θ ^ 452 := by
    rw [pow_succ]; nlinarith only [w763336, pow_nonneg w225564 451]
  have w371945 : (Fintype.card (w386538 Φ β r × Fin N₂) : ℝ) ≤ Θ ^ 2100 :=
    w617538.trans (w082330.trans (pow_le_pow_right₀ w650868 (by norm_num)))
  have w730625 : w167928.w456370 ce w809109 w021520 B x (x ^ (A₁ + 2)) (Θ ^ 2100) sc h η
      (Fintype.card (w386538 Φ β r × Fin N₂)) :=
    w167928.w456370.pow hx1 (by norm_num) w371945 (w167928.w456370.mono hx1 w916902 w307411 le_rfl hSt)
  have w801206 : (eA : ℝ) ≤ x ^ 2 := (by exact_mod_cast w404039 : (eA : ℝ) ≤ eq).trans w876376
  obtain ⟨w121185, w915786⟩ := w880347.w407266 (b := b) w501123 (by linarith only [w848249]) (by linarith only [ha0, w848249, hA₁])
    h2h w053627 (w753805.trans hnx) w801206
  have w848464 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (mul_pos w767044 (by linarith only [w879478]))]
    nlinarith only [Real.exp_one_lt_d9, w420040, w879478]
  have w880349 : 100 * ((h₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
    w681378.w587554 w578897 w848249 (by linarith only [w229907]) w848464 w941284
  have w427233 : (N₃ : ℝ) ≤ (Θ ^ 2100) ^ 301 := by
    have hY : 2 ≤ Θ ^ 2100 := le_trans (by linarith only [w763336]) (le_self_pow₀ w650868 (by norm_num))
    rw [pow_succ]; nlinarith only [w167620, hY, pow_nonneg (pow_nonneg w225564 2100) 300]
  obtain ⟨w229432, w613548, w426019⟩ := w095759.w588445 w763336 w879478 (Nat.le_add_left _ _) w774032 w167620 w015241
  have w038749 : (100 * Real.log sc.T) ^ 2 ≤ sc.n :=
    w681378.w943696 w879478 w112154 (by linarith only [w229907]) w848249 w941284
  have w213600 : (eA : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) :=
    (mul_le_mul_of_nonneg_right w801206 (Real.log_nonneg (by norm_num))).trans
      ((mul_le_of_le_one_right (by positivity) w203211).trans w716148)
  have w340309 : ∀ p : w386538 Φ β r × Fin N₂, 0 ≤ w189047.wt (w934859 (β := β) h η p.1) η r 0 (w771498.w355499 η) :=
    fun p => w148757.w716387 _ w458178.le _ _ _
  have w941567 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => w340309 p
  have w265388 := w880347.w011560 (fun p : w386538 Φ β r × Fin N₂ => w934859 (β := β) h η p.1)
    (fun p j k => (w784141.w090261 w767044 w458178 hβ (by linarith only [w631328]) w701365 w329363 p.1).2.1 j k)
    (c := 1.8) w458178 w387727 (by norm_num) (by norm_num) (w753805.trans hnx)
  have w805384 : (0 : ℝ) ≤ (eA : ℝ) * Real.log 2 := by positivity
  have w004919 : (eA : ℝ) * Real.log 2 ≤ x ^ 2 := (mul_le_of_le_one_right (Nat.cast_nonneg _) w203211).trans w801206
  have w626552 : h * (∑ p : w386538 Φ β r × Fin N₂, w189047.wt (w934859 (β := β) h η p.1) η r 0 (w771498.w355499 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (w386538 Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * Θ ^ 2100 := by
    refine w865860.v050269 hx1 w767044.le (by linarith only [w095606]) w941567 w265388 w617538 w805384 w004919 w076856 hE hnx w800926 ?_
    have h4 : x ^ 4 ≤ Θ := hpn 4 _ (by push_cast; linarith only [ha0, w848249, hA₁])
    calc 2 * Θ ^ 451 * x ^ 4 ≤ 2 * Θ ^ 451 * Θ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * Θ ^ 452 := by ring
      _ ≤ Θ ^ 453 := by rw [pow_succ Θ 452]; nlinarith only [w763336, pow_nonneg w225564 452]
      _ ≤ Θ ^ 2100 := pow_le_pow_right₀ w650868 (by norm_num)
  have w367312 : 0 ≤ h * (∑ p : w386538 Φ β r × Fin N₂, w189047.wt (w934859 (β := β) h η p.1) η r 0 (w771498.w355499 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (w386538 Φ β r × Fin N₂) * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg w767044.le w941567) w805384)
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [w095606]) w767044.le) (Nat.cast_nonneg _)) (by positivity))
  have w291669 : 0 ≤ Θ ^ 300 * (sc.T ^ (-(13 / 20 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) :=
    mul_nonneg (pow_nonneg w225564 _) (add_nonneg (Real.rpow_nonneg (by linarith only [w879478]) _)
      (Real.rpow_nonneg (by linarith only [w879478]) _))
  have w836434 : 0 ≤ CP * (E + sc.n ^ 2) := mul_nonneg (by linarith only [w095606]) (by positivity)
  have w944614 : h * (∑ p : w386538 Φ β r × Fin N₂, w189047.wt (w934859 (β := β) h η p.1) η r 0 (w771498.w355499 η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (w386538 Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * (∑ p : w386538 Φ β r × Fin N₂, w189047.wt (w934859 (β := β) h η p.1) η r 0 (w771498.w355499 η)) *
      (eA * Real.log 2) + h * Fintype.card (w386538 Φ β r × Fin N₂) * (CP * (E + sc.n ^ 2)) :=
    le_of_eq (by ring)
  obtain ⟨w421626⟩ := hL' (w743383 := x ^ (A₁ + 2)) (Θ := Θ ^ 2100) (k₀ := k₀) (h₀ := h₀) (N₃ := N₃) (N₄ := N₄)
    (w052785 := 6 * sc.n) (G' := G') (E₁ := CP * (E + sc.n ^ 2)) hx1 w730625 w985632 hrn w773304 w121185 w915786 w880349
    w127793 w427233 w620574 w229432 w038749 w252322 w392372 w213600 (by omega) (pow_nonneg w225564 _) le_rfl w367312 w626552
    w291669 w613548 w836434 w944614 (Real.sqrt_nonneg _) w529339 w571915 w660203
  have w848481 := w880347.w099896 (by linarith only [w686387]) (by linarith only [w095606]) w076856
    (by linarith only [w520164] : (3 : ℝ) ≤ sc.n)
  have w780607 : 2 ^ h₀ * (Real.sqrt (CP * sc.n * (δ' + δ' + Real.sqrt η)) + η) + Real.sqrt (sc.n / 2 ^ h₀) +
      3 * η ≤ x ^ (-A'') := w996688.trans (hmono _ _ (by linarith only [le_abs_self A'', hA]))
  have w760917 : w771498.w330231 h η r
      (fun α : Fin (w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => w137773 η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (w473844 * (CP * (E + sc.n ^ 2) + sc.n ^ 2)) ≤
      w771498.w330231 h η r
      (fun α : Fin (w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => w137773 η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (w473844 * (CP + 1) * (E + sc.n ^ 2 * Real.log sc.n)) := by
    unfold w771498.w330231
    have := mul_le_mul_of_nonneg_left w848481 (mul_nonneg w767044.le (Nat.cast_nonneg (Fintype.card
      ((Fin (w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)))))
    linarith only [this]
  obtain ⟨s', -⟩ := v568754.mono w760917 le_rfl w426019 w780607 w421626
  exact ⟨s'⟩

end w920300.v468098.v426013
