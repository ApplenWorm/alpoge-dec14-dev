module
public import P.M93393

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162
open w439130.w966260.Core NumberField

section w930170
variable {L : Type} [Field L] [NumberField L] {w : w682678 L} {q : ℕ}

theorem w599828 (hR : w566276) (hw : Over w q) : w628036 w q 1 = 0 := by
  have h := (hR L w q hw).1 1 one_ne_zero
  simpa using h

theorem w429781 (hR : w566276) (hw : Over w q) {y : L} (hy : y ≠ 0) :
    w628036 w q y⁻¹ = -w628036 w q y := by
  have h := (hR L w q hw).2.1 y⁻¹ y (inv_ne_zero hy) hy
  rw [inv_mul_cancel₀ hy, w599828 hR hw] at h
  linarith

theorem w895484 (hR : w566276) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℕ) :
    w628036 w q (y ^ n) = n * w628036 w q y := by
  induction n with
  | zero => simp [w599828 hR hw]
  | succ n ih =>
    rw [pow_succ, (hR L w q hw).2.1 _ _ (pow_ne_zero n hy) hy, ih]
    push_cast
    ring

theorem w605933 (hR : w566276) (hw : Over w q) {y : L} (hy : y ≠ 0) (n : ℤ) :
    w628036 w q (y ^ n) = n * w628036 w q y := by
  cases n with
  | ofNat m => simp [w895484 hR hw hy]
  | negSucc m =>
    rw [zpow_negSucc, w429781 hR hw (pow_ne_zero _ hy), w895484 hR hw hy, Int.cast_negSucc]
    push_cast
    ring

theorem w772318 (hR : w566276) (hw : Over w q) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    w628036 w q (y / z) = w628036 w q y - w628036 w q z := by
  rw [div_eq_mul_inv, (hR L w q hw).2.1 _ _ hy (inv_ne_zero hz), w429781 hR hw hz]
  ring

end w930170

open Classical in
theorem w699180 (hFI : w864755) (w699123 : w184548) (w699195 : w566276) (w542852 : w322188)
    {Φ B : Type} {s A l c W D₀ w189078 δ : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {x : Φ → L} {inv : Φ → Φ} (fr : B → Fin s → Φ) (w353116 : B → Φ) {β₀ : B} {w : w682678 L} {q : ℕ} {v E : ℤ}
    (hs : 0 < s) (hW : 0 < W) (hA : W + w189078 ≤ A) (w573381 : v ≠ 0) (hw : Over w q)
    (hx : ∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a))
    (w916552 : ¬ (q : ℤ) ∣ E → ∀ i, w581013 w (x (fr β₀ i))) :
    ∃ (f : w241067 B s A) (k : ℕ), (q : ℤ) ∣ v → f.1 = β₀ ∧ k ≤ 2 * padicValInt q v ∧ f.2.1 ≠ 2 ∧
      (f.2.1 = 0 → δ < q ∧ ¬ (q : ℤ) ∣ E) ∧ (f.2.1 ≠ 0 → A < padicValInt q v ∨ (q : ℤ) ∣ E ∨ q ≤ δ) ∧
      ∀ u : ℚ, u ≠ 0 → padicValRat q u = k →
        ((∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1) ∧ w.valuation L ((v : ℚ) : L) ≤ 1 ∧
          w.valuation L (u : L) ≤ 1 ∧
          ∀ i, w.valuation L ((u : L) ^ (f.w891010 i + f.v874003) * x (inv (fr f.1 i))) ≤ 1 ∧
            w.valuation L (x (fr f.1 i) * (u : L) ^ (-f.w891010 i)) ≤ 1) ∧
        (l : ℝ) * (w628036 w q (x (w353116 β₀)) - if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) -
            (D₀ + s + c + 1) * (padicValInt q v : ℝ) - (if f.2.1 = 0 then 0 else (A : ℝ)) ≤
          w628036 w q (x (w353116 f.1) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ f.w168884 l c W)) - 1 -
            if f.2.1 = 0 then 0 else (w189078 : ℝ) := by
  by_cases hqv : (q : ℤ) ∣ v
  swap
  · exact ⟨(β₀, 0, fun _ => ⟨0, by simp⟩), 0, fun h => absurd h hqv⟩
  obtain ⟨h1, h2, h3⟩ := w699195 L w q hw
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  have hinv : ∀ a, w628036 w q (x (inv a)) = -w628036 w q (x a) := by
    intro a
    have h := h2 _ _ (hx0 a) (hx0 (inv a))
    rw [(hx a).1, w599828 w699195 hw] at h
    linarith
  have w700477 : ∀ a, |w628036 w q (x a)| ≤ padicValInt q v := fun a =>
    w699123 L w q v (x a) (x (inv a)) hw w573381 (hx a).1 (hx a).2 (hx (inv a)).2
  have hn1 : 1 ≤ padicValInt q v := by
    have : Fact q.Prime := ⟨hw.1⟩
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 w573381) (Int.ofNat_dvd_left.1 hqv)
  have hP0 : ((v : ℚ) : L) ≠ 0 := by exact_mod_cast w573381
  have w430147 : w628036 w q ((v : ℚ) : L) = padicValInt q v := by
    rw [h1 _ (by exact_mod_cast w573381), padicValRat.of_int]
    norm_cast
  have w341484 : (1 : ℝ) ≤ padicValInt q v := by exact_mod_cast hn1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hsn : (padicValInt q v : ℝ) ≤ s * padicValInt q v := le_mul_of_one_le_left (by positivity) hsr
  have w621878 : (c : ℝ) ≤ c * padicValInt q v := le_mul_of_one_le_right hc0 w341484
  have w107972 : ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ w628036 w q y) := fun y hy => (h3 y hy).1
  have w940212 : (0 : ℝ) ≤ (l : ℝ) * (if ∀ i, w.valuation L (x (fr β₀ i)) = 1 then 0 else 1) := by
    apply mul_nonneg (Nat.cast_nonneg l)
    split_ifs <;> norm_num
  have hb : ∀ (u : ℚ) (N : ℕ), u ≠ 0 → w628036 w q (x (w353116 β₀) ^ l / (((v : ℚ) : L) ^ D₀ * (u : L) ^ N)) =
      l * w628036 w q (x (w353116 β₀)) - (D₀ * padicValInt q v + N * padicValRat q u) := by
    intro u N hu
    have w416294 : (u : L) ≠ 0 := by exact_mod_cast hu
    rw [w772318 w699195 hw (pow_ne_zero _ (hx0 _)) (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ w416294)),
      h2 _ _ (pow_ne_zero _ hP0) (pow_ne_zero _ w416294), w895484 w699195 hw (hx0 _),
      w895484 w699195 hw hP0, w895484 w699195 hw w416294, w430147, h1 u hu]
  have hPx : ∀ y, w.valuation L (((v : ℚ) : L) * x y) ≤ 1 := by
    intro y
    rw [w107972 _ (mul_ne_zero hP0 (hx0 y)), h2 _ _ hP0 (hx0 y), w430147]
    linarith [(abs_le.1 (w700477 y)).1]
  have w403388 : w.valuation L ((v : ℚ) : L) ≤ 1 := by
    rw [w107972 _ hP0, w430147]
    positivity
  by_cases w365556 : padicValInt q v ≤ A ∧ ¬ (q : ℤ) ∣ E ∧ δ < q
  · have hint : ∀ i, ∃ m : ℤ, w628036 w q (x (fr β₀ i)) = m := fun i => hFI L w q _ hw (w916552 w365556.2.1 i)
    choose e he using hint
    have w841737 : ∀ i, |e i| ≤ (padicValInt q v : ℤ) := by
      intro i
      have hb' := w700477 (fr β₀ i)
      rw [he i] at hb'
      exact_mod_cast hb'
    have w703266 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (w841737 i)
      have hA' := w365556.1
      constructor <;> omega
    obtain ⟨f, hf1, w509041, hfe⟩ : ∃ f : w241067 B s A, f.2.1 = 0 ∧ f.1 = β₀ ∧ ∀ i, f.w891010 i = e i :=
      ⟨(β₀, 0, fun i => ⟨e i, w703266 i⟩), rfl, rfl, fun _ => rfl⟩
    have w835069 : f.v874003 = 0 := by rw [w241067.v874003, ite_eq_left hf1]
    refine ⟨f, 1, fun _ => ⟨w509041, by omega, by rw [hf1]; decide, fun _ => ⟨w365556.2.2, w365556.2.1⟩,
      fun h => absurd hf1 h, ?_⟩⟩
    subst w509041
    intro u hu hku
    have w416294 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : w628036 w q (u : L) = 1 := by
      rw [h1 u hu, hku]
      norm_num
    refine ⟨⟨hPx, w403388, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [w107972 _ w416294, hUo]
      norm_num
    · rw [w835069, hfe i, w107972 _ (mul_ne_zero (zpow_ne_zero _ w416294) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ w416294) (hx0 _), w605933 w699195 hw w416294, hUo, hinv, he i]
      push_cast
      linarith
    · rw [hfe i, w107972 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ w416294)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ w416294), w605933 w699195 hw w416294, hUo, he i]
      push_cast
      linarith
    · rw [ite_eq_left hf1, ite_eq_left hf1, hb u _ hu, hku]
      by_cases hz : f.w891010 = 0
      · have w974735 : f.w168884 l c W = 0 := by rw [w241067.w168884, ite_eq_left hf1, ite_eq_left hz]
        rw [w974735]
        push_cast
        linarith
      · have w713276 : ¬ ∀ i, w.valuation L (x (fr f.1 i)) = 1 := by
          intro w264725
          apply hz
          funext i
          have h0 := (h3 _ (hx0 _)).2.1 (w264725 i)
          rw [he i] at h0
          rw [hfe i, Pi.zero_apply]
          exact_mod_cast h0
        have hsum : ∑ i, (f.w891010 i).natAbs ≤ s * padicValInt q v := by
          have hle : ∀ i ∈ Finset.univ, (f.w891010 i).natAbs ≤ padicValInt q v := fun i _ => by
            have h := w841737 i
            rw [← hfe i, Int.abs_eq_natAbs] at h
            exact_mod_cast h
          simpa using Finset.sum_le_card_nsmul _ _ _ hle
        have w974735 : f.w168884 l c W ≤ l + c + s * padicValInt q v := by
          rw [w241067.w168884, ite_eq_left hf1, ite_eq_right hz]
          exact (min_le_left _ _).trans (by omega)
        have w537303 : (f.w168884 l c W : ℝ) ≤ l + c + s * padicValInt q v := by exact_mod_cast w974735
        rw [ite_eq_right w713276]
        push_cast
        linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = padicValInt q v / W + 1 := ⟨_, rfl⟩
    have w074345 : padicValInt q v < W * k := hk ▸ Nat.lt_mul_div_succ _ hW
    have w394110 : W * k ≤ padicValInt q v + W := by
      rw [hk, mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) W
    have w053627 : k ≤ 2 * padicValInt q v := by
      have := Nat.div_le_self (padicValInt q v) W
      omega
    have w764905 : ∀ i, ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ w628036 w q (x (fr β₀ i)) - e * k ∧
        w628036 w q (x (fr β₀ i)) - e * k < k :=
      fun i => w542852 _ _ _ W hW (w700477 _) (by exact_mod_cast w074345)
    choose e he1 w441559 w166399 using w764905
    have w703266 : ∀ i, e i ∈ Set.Icc (-(A : ℤ)) A := by
      intro i
      have := abs_le.1 (he1 i)
      constructor <;> omega
    obtain ⟨f, hf1, w509041, hfe⟩ : ∃ f : w241067 B s A, f.2.1 = 1 ∧ f.1 = β₀ ∧ ∀ i, f.w891010 i = e i :=
      ⟨(β₀, 1, fun i => ⟨e i, w703266 i⟩), rfl, rfl, fun _ => rfl⟩
    have w029106 : f.2.1 ≠ 0 := by rw [hf1]; decide
    have w835069 : f.v874003 = 1 := by rw [w241067.v874003, ite_eq_right w029106]
    refine ⟨f, k, fun _ => ⟨w509041, w053627, by rw [hf1]; decide, fun h => absurd h w029106, fun _ => ?_, ?_⟩⟩
    · by_contra hc
      push Not at hc
      exact w365556 ⟨hc.1, hc.2.1, hc.2.2⟩
    subst w509041
    intro u hu hku
    have w416294 : (u : L) ≠ 0 := by exact_mod_cast hu
    have hUo : w628036 w q (u : L) = k := by
      rw [h1 u hu, hku]
      norm_cast
    have w284395 : (W : ℝ) * k ≤ padicValInt q v + W := by exact_mod_cast w394110
    have hA' : (W : ℝ) + w189078 ≤ A := by exact_mod_cast hA
    refine ⟨⟨hPx, w403388, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [w107972 _ w416294, hUo]
      positivity
    · rw [w835069, hfe i, w107972 _ (mul_ne_zero (zpow_ne_zero _ w416294) (hx0 _)),
        h2 _ _ (zpow_ne_zero _ w416294) (hx0 _), w605933 w699195 hw w416294, hUo, hinv]
      push_cast
      linarith [w166399 i]
    · rw [hfe i, w107972 _ (mul_ne_zero (hx0 _) (zpow_ne_zero _ w416294)),
        h2 _ _ (hx0 _) (zpow_ne_zero _ w416294), w605933 w699195 hw w416294, hUo]
      push_cast
      linarith [w441559 i]
    · have w974735 : f.w168884 l c W = W := by rw [w241067.w168884, ite_eq_right w029106]
      rw [ite_eq_right w029106, ite_eq_right    w029106, hb u _ hu, w974735, hku]
      push_cast
      linarith

theorem w416769 {ι : Type} (Ps : Finset ι) (X R Y n g : ι → ℝ) (l D₀ c s A W H Λ T T' w732858 : ℝ)
    (w220495 : ∀ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q ≤ R q * g q)
    (hn : ∑ q ∈ Ps, n q * g q = Λ) (hY : ∑ q ∈ Ps, Y q * g q ≤ Λ + A * w732858) (hΛ : Λ ≤ H)
    (hK : 0 ≤ D₀ + s + c + 2) (hinf : -(l * T) - D₀ * (H + 1) - H - W ≤ -T') :
    l * ((∑ q ∈ Ps, X q * g q) - T) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * w732858 ≤
      (∑ q ∈ Ps, R q * g q) - T' := by
  have h := Finset.sum_le_sum w220495
  have e : ∑ q ∈ Ps, (l * X q - (D₀ + s + c + 1) * n q - Y q) * g q =
      l * ∑ q ∈ Ps, X q * g q - (D₀ + s + c + 1) * ∑ q ∈ Ps, n q * g q - ∑ q ∈ Ps, Y q * g q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e, hn] at h
  have hm := mul_le_mul_of_nonneg_left hΛ hK
  linarith

theorem w360409 : w458346 := by
  intro hFI w699123 w699195 w542852 w344452 hCF w140992
  unfold w915604
  intro Φ B _ s A l c W D₀ w189078 δ L _ _ _ x inv fr w353116 w β τ βi v E H hs hW hA w573381 hE w013285 hx hwq
  classical
  have w159769 : 0 ≤ v023688 v := Real.log_nonneg (le_max_left _ _)
  have hH : 0 ≤ H := w159769.trans w013285
  have hx0 : ∀ a, x a ≠ 0 := fun a => left_ne_zero_of_mul_eq_one (hx a).1
  obtain ⟨w455039, w558987, w790517, w560246, w983672, w520817, w703621, heI, w754444, w962667, w593586, w383896, w874610⟩ :=
    w140992 Φ s W D₀ l L x inv (fr βi) (w353116 βi) τ H hW hH fun a => ⟨(hx a).1, (hx a).2.2⟩
  have w085516 : ∀ i, w790517 i ∈ Set.Icc (-(A : ℤ)) A := by
    intro i
    have := abs_le.1 (heI i)
    constructor <;> omega
  obtain ⟨w379032, w419796, w149164, w572694⟩ : ∃ w379032 : w241067 B s A, w379032.1 = βi ∧ w379032.2.1 = 2 ∧ ∀ i, w379032.w891010 i = w790517 i :=
    ⟨(βi, 2, fun i => ⟨w790517 i, w085516 i⟩), rfl, rfl, fun _ => rfl⟩
  have w001124 : w379032.2.1 ≠ 0 := by rw [w149164]; decide
  have key := fun q : Nat.Primes => w699180 hFI w699123 w699195 w542852 (l := l) (c := c) (D₀ := D₀)
    (δ := δ) fr w353116 hs hW hA w573381 (hwq q).1 (fun a => ⟨(hx a).1, (hx a).2.1⟩) (hwq q).2
  choose cls w433707 w394419 using key
  obtain ⟨Ps, w204465, hPs, hsum, hum, w107972⟩ :=
    w344452 (w241067 B s A) v cls w433707 w573381 fun q hq => (w394419 q hq).2.1
  obtain ⟨U, w537016, hUo⟩ : ∃ U : w241067 B s A → ℚ, U w379032 = w455039 ∧ ∀ f, f ≠ w379032 → U f = w204465 f :=
    ⟨fun f => if f = w379032 then w455039 else w204465 f, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  obtain ⟨P, w146262, w430147⟩ : ∃ P : w241067 B s A → ℚ, P w379032 = w558987 ∧ ∀ f, f ≠ w379032 → P f = v :=
    ⟨fun f => if f = w379032 then w558987 else v, ite_eq_left rfl, fun f h => ite_eq_right h⟩
  have w713276 : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → cls q ≠ w379032 := fun q hq h =>
    (w394419 q hq).2.2.1 (by rw [h]; exact w149164)
  have hloc : ∀ q ∈ Ps, _ := fun q hq => ((w394419 q ((hPs q).1 hq)).2.2.2.2.2 (w204465 (cls q))
    (by exact_mod_cast (hum (cls q)).1.ne') (by rw [padicValRat.of_nat, w107972 q hq]))
  refine ⟨fun n => cond n.2 (P n.1) (U n.1), Ps, cls, w379032, ?_⟩
  dsimp only [Bool.cond_true, Bool.cond_false]
  refine ⟨?_, hPs, ?_, ?_, ?_⟩
  · rintro ⟨f, _ | _⟩
    · simp only [Bool.cond_false]
      by_cases hf : f = w379032
      · rw [hf, w537016]
        exact ⟨w560246, w520817⟩
      · rw [hUo f hf]
        have h1 : 1 ≤ w204465 f := (hum f).1
        have w774704 : Height.logHeight₁ ((w204465 f : ℕ) : ℚ) = Real.log (w204465 f) := by
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_eq_left h1]
        refine ⟨by exact_mod_cast (hum f).1.ne', ?_⟩
        rw [w774704]
        linarith [(hum f).2]
    · simp only [Bool.cond_true]
      by_cases hf : f = w379032
      · rw [hf, w146262]
        exact ⟨w983672, w703621⟩
      · rw [w430147 f hf]
        have w774704 : Height.logHeight₁ ((v : ℤ) : ℚ) = v023688 v := by
          show _ = Real.log (max 1 |(v : ℝ)|)
          rw [Rat.logHeight₁_eq_log_max]
          simp [max_comm]
        refine ⟨by exact_mod_cast w573381, ?_⟩
        rw [w774704]
        linarith
  · intro q hq
    have hqv := (hPs q).1 hq
    rw [hUo _ (w713276 q hqv), w430147 _ (w713276 q hqv)]
    exact ⟨(w394419 q hqv).1, (hloc q hq).1, (w394419 q hqv).2.2.2.1⟩
  · rw [w537016, w146262, w419796]
    refine ⟨w754444, w962667, w593586, fun i => ?_⟩
    have w757664 : w379032.v874003 = 1 := by rw [w241067.v874003, ite_eq_right w001124]
    rw [w572694 i, w757664, Nat.cast_one]
    exact w383896 i
  · rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
    swap
    · intro q hq
      by_contra w681560
      apply hq
      have hqv : ¬ ((q : ℕ) : ℤ) ∣ v := fun h => w681560 ((hPs q).2 h)
      have hR := w699195 L (w q) q (hwq q).1
      have h0 : ∀ a, w628036 (w q) q (x a) = 0 := fun a => by
        have hb := w699123 L (w q) q v (x a) (x (inv a)) (hwq q).1 w573381 (hx a).1 (hx a).2.1 (hx (inv a)).2.1
        rw [padicValInt.eq_zero_of_not_dvd hqv] at hb
        simpa using hb
      have h1 : ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 := fun i =>
        ((hR.2.2 _ (hx0 _)).2).2 (h0 _)
      simp [h0, h1]
    have w640911 : w379032.w168884 l c W = W := by rw [w241067.w168884, ite_eq_right w001124]
    rw [w537016, w146262, w419796, w640911]
    refine w416769 Ps _ _ (fun q => if (cls q).2.1 = 0 then 0 else (A : ℝ))
      (fun q => (padicValInt q v : ℝ)) _ _ _ _ _ _ _ _ _ _ _ _ ?_ hsum ?_ w013285 ?_ w874610
    · intro q hq
      have hqv := (hPs q).1 hq
      rw [hUo _ (w713276 q hqv), w430147 _ (w713276 q hqv)]
      exact mul_le_mul_of_nonneg_right (hloc q hq).2
        (Real.log_nonneg (by exact_mod_cast q.2.one_lt.le))
    · have w671926 : 0 < A := by omega
      have w652731 := hCF v E A δ (Ps.filter fun q => (cls q).2.1 ≠ 0) w573381 hE w671926 (by
        intro q hq
        rw [Finset.mem_filter]    at hq
        exact (w394419 q ((hPs q).1 hq.1)).2.2.2.2.1 hq.2)
      have e : ∑ q ∈ Ps, (if (cls q).2.1 = 0 then 0 else (A : ℝ)) * Real.log (q : ℕ) =
          A * ∑ q ∈ Ps.filter fun q => (cls q).2.1 ≠ 0, Real.log (q : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : (cls q).2.1 = 0 <;> simp [h]
      rw [e]
      have w447083 : (0 : ℝ) < A := by exact_mod_cast w671926
      have w850825 : (A : ℝ) ≠ 0 := w447083.ne'
      have w157548 : (A : ℝ) * (v023688 v / A) = v023688 v := by field_simp
      have hm := mul_le_mul_of_nonneg_left w652731 w447083.le
      rw [mul_add, mul_add, w157548] at hm
      linarith
    · positivity

end w439130.w966260.w738162
