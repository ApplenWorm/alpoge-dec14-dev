import P.M78262

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)

private theorem w415417 [K : v080436] {n a : ℕ} {s : Sc} [w181769.w488775 (n : ℝ)] (h : v732368 n a s)
    (w911673 : v594492 s ^ 6 ≤ v874003 n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ v594492 s ∧ 0 < v874003 n a s ∧ v594492 s * v874003 n a s ≤ 1 ∧ v594492 s ^ 6 ≤
        v874003 n a s * s.lam ∧
      v918804 n a s * v594492 s = v874003 n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, w789970, hbe, -⟩ := h.ok
  unfold v080436.T at hT
  have hm : (n : ℝ) ≤ K.m := w181769.w488775.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have w778835 : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ v594492 s := by nlinarith
  have w038255 : 1 ≤ v594492 s := by nlinarith
  have w846707 : 0 < v594492 s := by linarith
  have hinv : (v594492 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w038255
  have he0 : 0 < v874003 n a s := by unfold v874003 w485201; positivity
  have he1 : v874003 n a s ≤ (v594492 s)⁻¹ := by
    unfold v874003 w485201
    simpa using pow_le_pow_of_le_one (by positivity) hinv
        (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : v594492 s * v874003 n a s ≤ 1 := by
    calc v594492 s * v874003 n a s ≤ v594492 s * (v594492 s)⁻¹ := mul_le_mul_of_nonneg_left he1 w846707.le
      _ = 1 := mul_inv_cancel₀ w846707.ne'
  have w399561 : v874003 n a s ≤ 1 := he1.trans hinv
  have w239942 : 1 ≤ s.lam := (one_le_pow₀ w038255).trans w789970
  have w694113 : v874003 n a s ^ 3 ≤ v874003 n a s := by
    calc v874003 n a s ^ 3 = v874003 n a s * v874003 n a s ^ 2 := by ring
      _ ≤ v874003 n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le w399561) he0.le
      _ = v874003 n a s := mul_one _
  refine ⟨ht, he0, hte, w911673.trans (mul_le_mul_of_nonneg_right w694113 (by linarith)), ?_, w239942, ?_⟩
  · unfold v918804; field_simp
  · exact (pow_le_pow_right₀ w239942 (by have := K.w093699; omega)).trans hbe

private theorem w893934 {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N)
    (he : 0 < ε)
    (hte : t * ε ≤ 1) (w911673 : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have w038255 : 1 ≤ t := by nlinarith
  have w846707 : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le w038255) hte
  have w673434 : t ≤ t ^ 6 := le_self_pow₀ w038255 (by norm_num)
  have w308160 : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) w911673)
  have hlt : t ^ 6 ≤ l := w911673.trans (by nlinarith)
  have w239942 : 1 ≤ l := w038255.trans (w673434.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact w673434.trans w911673) w846707
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2
      (by nlinarith [mul_pos w846707 he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq w308160.le
  have w523274 : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w290741 : t * τ ≤ t * (τ * t) := by nlinarith
  have w980315 : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ w038255
  have w682158 : 2 ≤ l * t ^ 2 := by nlinarith
  have w468430 : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) :=
      mul_le_mul_of_nonneg_right hρ (by positivity)
  have w758754 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have w924829 : 0 ≤ l ^ 5 := by positivity
  have w009500 : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ w924829
  have w568345 : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith,
      ?_, w239942⟩
  · nlinarith [pow_le_pow_right₀ w239942 (show 5 ≤ 255 by norm_num),
        pow_le_pow_right₀ w239942 (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ w308160]
    nlinarith

private theorem w611502 [v080436] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ v594492 s) :
    ((s.w900349 / w170394 (v066965 s) s.w900349 : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : v066965 s ≤ 1 := by unfold v066965; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have w458178 : 0 ≤ v066965 s := by unfold v066965; positivity
  have w160814 : (s.w900349 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((w170394 (v066965 s) s.w900349 : ℝ≥0) : ℝ) = s.lam * (1 - v066965 s / 4) := by
    rw [w170394, w160814, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, w160814, div_le_iff₀ (by nlinarith)]
  nlinarith

theorem w631877 (w352537 : w826989) (w549977 : w794693)
    (w827035 : w436789)
    (w493192 : w644144) (w565256 : w340348) (w598498 : w950349)
    (w911904 : w069902)
    (w644980 : w542658) (w223613 : w322018) : w189056 := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [v559251, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, w911673, -, -, -, w240261, w463900⟩ := w549977 hadm
  obtain ⟨ht, he0, hte, w458281, hτ, w239942, w493113⟩ := w415417 hadm w911673
  have w038255 : 1 ≤ v594492 s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ w239942).trans w493113
  have hmono : Monotone fun k => (s.v115716 n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := w240261 k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.v115716 n 10 k) : (0 : ℝ) ≤ _)]
  have w308160 : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(v594492 s * v874003 n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) w308160
    refine ⟨fun _ _ => 0, fun _ g _ _ => w834850 g, w953472.v586705 (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.v665726 hA).mono (by positivity) (by positivity),
          w953472.v586705 (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [w962033, v767560.w999090 ((w070370 (X := (𝒮 p).W.M.F)).1.w014900 w070370.2)
          (fun g => w834850 g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.w420401 p.1 0) ((𝒮 p).v133105 ((fun _ => (0 : (𝒮 p).W.M.F)) (v040221 p.1 0 ∘ E)))
            = w225675 (A.w420401 p.1 (0 : A.M.F)) := by rw [w379801.w272226]; rfl
        _ = w225675 (0 : A.M.F) := (w194888 _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := w827035 T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (w855532.size (k : v642603))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ w886509 (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.w900349 / w170394 (v066965 s) s.w900349
  have hρ : (ρ : ℝ) ≤ 2 := w611502 w239942 w038255
  obtain ⟨hN2, w360284, w880662, w579747, w743545, w393059, hR, hB, hti, -⟩ :=
    w893934 (N := n) ht (Nat.cast_nonneg _) he0 hte w458281 hτ hρ
  replace hti : s.w109547 1 ≤ v874003 n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.v115716 n 10 (2 * n + 50)
  have w423175 : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, v214822 (w886509 (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := w352537 hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨w063112.w977788 _, hx ▸ v724198.w333730 (w423175 i) _,
      (w140289 _).1.smul ρ _ ((hst.fix p).mono (w114564.w945478 (Finset.subset_insert _ _))),
          ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := w240261 (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.v115716 n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) :=
          Real.log_nonneg (by exact_mod_cast (w423175 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := w423175 i; exact_mod_cast (show 0 < size n s i by omega))
                (hmono (Nat.sub_le _ _))
        _ ≤ v594492 s ^ 2 := by nlinarith
        _ ≤ s.J := hnum.w536605.2.2
  choose Y hY using fun p => w565256 s.w900349 (hsrc p)
  have w425939 : ∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := fun k hk => by
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have := w240261 (3 * n + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.v115716 n 10 (3 * n + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.v115716 n 10 (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.v115716 n 10 (3 * n + 51 - k)
    rw [e]
    linarith
  have w125084 : m * s.J ^ 5 ≤ size n s n := by
    have h1 := w240261 (2 * n + 50)
    have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - n by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.v115716 n 10 (2 * n + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith
  have w926297 : w953472 (2 * v874003 n a s) fun p => dist (A.w420401 p.1 (ρ • u)) ((𝒮 p).v133105 (ρ • uo p)) ≤
      ρ * v918804 n a s ∧
      w949109 (w886509 (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * v918804 n a s)) ∧
      w856118 (w886509 (insert (c.name n) I)) x (ρ • uo p) (fun E => s.w900349 • (T.low p).G j E)
               (2 * v918804 n a s) :=
    (hst.good.v873474 hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, w484628, -, -⟩ := w352537 hadm p
      have w273250 : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.w536605
        nlinarith
      obtain ⟨hP, hL⟩ := w493192 (T.low p) c hnum w484628 w425939 w423175 hst.mem hnI
          (hst.fix p) hab hpp w125084 w273250 i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [v746865.w817772, w379801.w460046, w903466.v039638]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨w211003, hlift⟩ := w598498 (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans w493113)
    hsrc hY (w926297.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * v874003 n a s + (2 * v874003 n a s + 3 * s.w109547 1) ≤ 9 * v874003 n a s := by linarith
  have w443466 : 2 * v874003 n a s + 2 * s.w109547 1 ≤ 9 * v874003 n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (w926297.v873474 w211003).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_,
      fun V hV w245832 => ?_⟩
  · obtain ⟨hnum, w484628, -, -⟩ := w352537 hadm p
    have low := w644980 hnum hj (hsrc p) (hY p) (w352282.w238697 ((T.low p).good j).w228972 _)
      ((((T.low p).good j).w963061 w484628).smul _) hlo
    have up := w911904 hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans w880662⟩
    have e := w223613 (T.high p) E' (w063112.w949131 h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans w360284
  · obtain ⟨w, hw, hl⟩ := hlift V hV w245832
    exact ⟨w, hw.mono w743545 w393059, hl.mono w443466 w579747⟩

end w439130.E.w999802

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201)

private theorem w993482 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {D : v873289 W}
    {η l : ℝ}
    (L : w057328 D η l) (j : ℕ) : v645221 L 0 j = L.G j := by
  cases j <;> rfl

private theorem w837667 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ v489123 η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem w391594 (w352537 : w826989) (w549977 : w794693)
    (w752974 : w827872) :
    w625417 := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V w104601 hV
  have hs : w439130.w181769.w885911 s := w439130.w181769.w412563.1 w439130.w181769.w803629 s adm.ok
  obtain ⟨w978317, w576902, -, unit, w637306, w929421, -, -⟩ := w549977 adm
  obtain ⟨y, eqv, w305471, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have w513829 := hs.J
  have w160814 := hs.w900349
  have hbase : 1 ≤ s.v929462 n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V w104601 fun ω => (hV ω).trans (by
    exact_mod_cast v887503.w622667 hbase (by unfold ex; omega))
  have w916621 : (1 : ℝ) ≤ w226739 n a s := by exact_mod_cast w978317
  have hΘ : 1 ≤ w464261 a s := by linarith
  have hε0 : 0 < v874003 n a s := hs.w317451 _
  have hinv : (v594492 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w316566 : v874003 n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : v874003 n a s ≤ √(v594492 s * v874003 n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have w227212 : w464261 a s ^ j ≤ w464261 a s ^ n := pow_le_pow_right₀ hΘ hj
  have w966046 : 0 ≤ w464261 a s ^ j * √(v594492 s * v874003 n a s) := by positivity
  have w433214 : w464261 a s ^ j * √(v594492 s * v874003 n a s) * w464261 a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right w227212 (Real.sqrt_nonneg (v594492 s * v874003 n a s))
    nlinarith
  have w076856 : 0 < w485201 s a := hs.w317451 a
  have w400209 : w485201 s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have w553300 : v594492 s ^ a * w485201 s a = 1 := by
    rw [w439130.w181769.w485201, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : w464261 a s * w485201 s a ^ 2 = v594492 s ^ 2 := by
    calc w464261 a s * w485201 s a ^ 2 = v594492 s ^ 2 * (v594492 s ^ a * w485201 s a) ^ 2 := by rw [w464261]; ring
      _ = v594492 s ^ 2 := by rw [w553300]; ring
  have hXE : w464261 a s ^ j * √(v594492 s * v874003 n a s) * 10000 ≤ w485201 s a ^ 2 := by
    have : w464261 a s ^ j * √(v594492 s * v874003 n a s) * v594492 s ^ 2 ≤ w485201 s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have w512981 : w464261 a s ^ j * v874003 n a s ≤ w464261 a s ^ j * √(v594492 s * v874003 n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have w789970 : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have w076789 : 100 ≤ w485201 s a * s.lam := by
    have := adm.ok.w358736 w789970
    rw [pow_succ] at this
    nlinarith
  have w260820 : w464261 a s ^ j ≤ s.lam := by
    rw [w464261, ← pow_mul]
    refine adm.ok.w358736 ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : w353565 10 s.J, (w838105 (w464261 a s ^ j * √(v594492 s * v874003 n a s) * s.lam)
      (fun E => s.w900349 • (T.low p).G j E) (y p) ∧
      (w838105 (w464261 a s ^ j * √(v594492 s * v874003 n a s) * s.lam) (y p) fun E =>
          s.w900349 • v645221 (T.high p) (j - j) j E) ∧
      ∀ E, w369767 E → w225675 (w962033 (y p E)) ≤ 2 * (w464261 a s ^ j * v874003 n a s * s.lam)) →
      ∀ E, w369767 E → dist (y p E) (s.w900349 • (T.low p).G j E) ≤ 3 / 5 * w485201 s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, w993482] at up
    have w707163 : 0 ≤ v066965 s := by unfold v066965; positivity
    have w727716 : v066965 s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have w497236 : (2 : ℝ) / w226739 n a s ≤ 2 := div_le_self (by norm_num) w916621
    have w974735 : 0 ≤ v489123 (w311880 n a s) :=
      w837667 (add_nonneg w707163 (by positivity)) (show v066965 s + 2 / w226739 n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ v594492 s := (w439130.w181769.w989761 n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have w526400 : (j : ℝ) * v066965 s ≤ 1 :=
      calc (j : ℝ) * v066965 s ≤ v594492 s * (v594492 s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) w707163
        _ = (v594492 s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have w169351 := w752974 (T.high p) (T.low p) (w352537 adm p).2.2.1 (w352537 adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' w974735).trans w929421)
      ((mul_le_mul_of_nonneg_left hs.w433810 (Nat.cast_nonneg j)).trans w526400) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (v489123 (w311880 n a s) - v489123 (v066965 s)) ≤ w485201 s a ^ 2 / 4 := by
      rcases le_total 0 (v489123 (w311880 n a s) - v489123 (v066965 s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans w637306
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.w900349 • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at w169351 ⊢
    rw [w160814] at w169351
    set X := w464261 a s ^ j * √(v594492 s * v874003 n a s)
    have w308160 : 0 ≤ s.lam := by linarith [sq_nonneg (v594492 s)]
    have hν : X * s.lam + 2 * (w464261 a s ^ j * v874003 n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right w512981 w308160]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) w076856.le w400209]
    have h₂ : (X * s.lam + 2 * (w464261 a s ^ j * v874003 n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (w464261 a s ^ j * v874003 n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * w485201 s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left hX1 w966046]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * w485201 s a ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * w485201 s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (w485201 s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * w485201 s a ^ 2) := by linarith
        _ ≤ (3 / 5 * w485201 s a * s.lam) ^ 2 := by linarith [sq_nonneg (w485201 s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have w308160 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < v594492 s)
                                   (by linarith : (0 : ℝ) < v594492 s)]
  have w048902 : s.w900349 ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at w160814; linarith
  have w135209 : w439130.w181769.w076961 𝒮 (9 * w464261 a s ^ j * v874003 n a s + 9 * w464261 a s ^ j * v874003 n a s)
      (w464261 a s ^ j * v874003 n a s + 3 / 5 * w485201 s a) (s.w900349⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine w953472.mono (w953472.v873474 lift w305471) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (w551233.w185481 hj hE.1)
    rw [← (𝒮 p).w739804, w379801.w460046] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := w903466.v039638 s.w900349 (A.w420401 p.1 (s.w900349⁻¹ • u)) ((𝒮 p).v133105 ((𝒮 p).T.G j E))
    rw [v746865.w817772, smul_smul, mul_inv_cancel₀ w048902, one_smul, w160814, ← v746865.w817772,
        T.link p j] at h₃
    show dist _ ((𝒮 p).v133105 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) w308160
  have w238992 : w485201 s a ^ 2 ≤ w485201 s a := pow_le_of_le_one w076856.le w400209 two_ne_zero
  have w873707 : 100 * w485201 s a ≤ 1 := hs.w952470 adm.accuracy
  obtain ⟨G, hG, w073079⟩ := w439130.w181769.w412563.1
      (w439130.w181769.w769984 (n := n) hA (le_refl 10) 1
    (w439130.w181769.v836415 (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.w804817 _ hj E hE).2, w439130.w181769.w412563.1 (w439130.w181769.w003574 n) s adm.ok
          (𝒮 p).T j hj E hE,
        (((𝒮 p).T.w907751 _ hj).w252960 E hE).v463997⟩) w104601 (by linarith) (by linarith)
            (hu.smul hA s.w900349⁻¹) w135209
  have hti : s.w109547 1 * (w485201 s a * s.lam) = w485201 s a := by
    rw [show s.w109547 1 * (w485201 s a * s.lam) = w485201 s a * (s.lam * s.w109547 1) by ring, hs.w424891, mul_one]
  have w829122 := mul_le_mul_of_nonneg_left w076789 (hs.w606793 1).le
  refine ⟨G, hG.mono le_rfl ?_, w073079.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, w160814]
  calc s.lam⁻¹ * (3 * w464261 a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.w641148]
    _ = s.lam ^ 256 := by ring
end w439130.E.w999802

end

end
