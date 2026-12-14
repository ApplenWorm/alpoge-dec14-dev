import P.M78262
import P.M42762
import P.M61418
import P.M11481
import P.M78089

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)

private theorem w415417 [K : v080436] {n a : ℕ} {s : Sc} [w181769.w488775 (n : ℝ)] (h : v732368 n a s)
    (w911673 : v594492 s ^ 6 ≤ v874003 n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ v594492 s ∧ 0 < v874003 n a s ∧ v594492 s * v874003 n a s ≤ 1 ∧ v594492 s ^ 6 ≤ v874003 n a s * s.lam ∧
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
    simpa using pow_le_pow_of_le_one (by positivity) hinv (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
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

private theorem w893934 {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N) (he : 0 < ε)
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
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [mul_pos w846707 he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq w308160.le
  have w523274 : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w290741 : t * τ ≤ t * (τ * t) := by nlinarith
  have w980315 : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ w038255
  have w682158 : 2 ≤ l * t ^ 2 := by nlinarith
  have w468430 : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) := mul_le_mul_of_nonneg_right hρ (by positivity)
  have w758754 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have w924829 : 0 ≤ l ^ 5 := by positivity
  have w009500 : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ w924829
  have w568345 : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith, ?_, w239942⟩
  · nlinarith [pow_le_pow_right₀ w239942 (show 5 ≤ 255 by norm_num), pow_le_pow_right₀ w239942 (show 138 ≤ 255 by norm_num)]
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

theorem w631877 (w352537 : w826989) (w549977 : w794693) (w827035 : w436789)
    (w493192 : w644144) (w565256 : w340348) (w598498 : w950349) (w911904 : w069902)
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
      fun V _ _ => ⟨0, (IsRat.v665726 hA).mono (by positivity) (by positivity), w953472.v586705 (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [w962033, v767560.w999090 ((w070370 (X := (𝒮 p).W.M.F)).1.w014900 w070370.2) (fun g => w834850 g)]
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
      (w140289 _).1.smul ρ _ ((hst.fix p).mono (w114564.w945478 (Finset.subset_insert _ _))), ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := w240261 (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.v115716 n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (w423175 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := w423175 i; exact_mod_cast (show 0 < size n s i by omega)) (hmono (Nat.sub_le _ _))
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
  have w926297 : w953472 (2 * v874003 n a s) fun p => dist (A.w420401 p.1 (ρ • u)) ((𝒮 p).v133105 (ρ • uo p)) ≤ ρ * v918804 n a s ∧
      w949109 (w886509 (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * v918804 n a s)) ∧
      w856118 (w886509 (insert (c.name n) I)) x (ρ • uo p) (fun E => s.w900349 • (T.low p).G j E) (2 * v918804 n a s) :=
    (hst.good.v873474 hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, w484628, -, -⟩ := w352537 hadm p
      have w273250 : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.w536605
        nlinarith
      obtain ⟨hP, hL⟩ := w493192 (T.low p) c hnum w484628 w425939 w423175 hst.mem hnI (hst.fix p) hab hpp w125084 w273250 i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [v746865.w817772, w379801.w460046, w903466.v039638]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨w211003, hlift⟩ := w598498 (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans w493113)
    hsrc hY (w926297.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * v874003 n a s + (2 * v874003 n a s + 3 * s.w109547 1) ≤ 9 * v874003 n a s := by linarith
  have w443466 : 2 * v874003 n a s + 2 * s.w109547 1 ≤ 9 * v874003 n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (w926297.v873474 w211003).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_, fun V hV w245832 => ?_⟩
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
