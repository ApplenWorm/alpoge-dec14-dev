import P.M78262
import P.M14974
import P.M22128

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)

section Order
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem w597359 {δ : ℝ} {x y : (w131897 → Γ) → W.M.F} (h : w838105 δ x y) (c : ℝ≥0) :
    w838105 (c * δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← w658576, ← w658576, w903466.v039638]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2

private theorem w893235 {δ δ' : ℝ} {x y : (w131897 → Γ) → W.M.F} (h : w838105 δ x y) (hδ : δ ≤ δ') :
    w838105 δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ

omit [AddCommGroup Γ] in
private theorem w101969 {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) (c : ℝ≥0) : w762319 fun E => c • x E :=
  ⟨w849039.w315389 hx.eqv c, fun E hE => (hx.w252960 E hE).smul c⟩

variable [NeZero p] [W.IsDense]

private theorem w982939 (hT : w742529) {b : ℝ} {x y z : (w131897 → Γ) → W.M.F} (hx : Eqv x)
    (hy : w762319 y)
    (hz : Eqv z) (h : Le x y) (h' : w838105 b y z) : w838105 (2 * b) x z :=
  w405072.2 fun E' w745764 => by
    simpa using hT hx hy (hz.v062926 w745764) (v171196.1 h) (w405072.1 h' E' w745764)

private theorem w467160 (hT : w742529) {b : ℝ} {x y z : (w131897 → Γ) → W.M.F} (hx : Eqv x)
    (hy : w762319 y)
    (hz : Eqv z) (h : w838105 b x y) (h' : Le y z) : w838105 (2 * b) x z :=
  w405072.2 fun E' w745764 => by
    simpa using hT hx hy (hz.v062926 w745764) h (w405072.1 (v171196.1 h') E' w745764)

omit [NeZero p] in
private theorem w917406 {x : (w131897 → Γ) → W.M.F} {R : ℝ≥0} (hR : 0 < R) (hx : w762319 x)
    (h : Le x fun E => R • w851296 W E) {E : w131897 → Γ} (hE : w369767 E) :
    w225675 (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h' : Le (fun E => R⁻¹ • x E) (w851296 W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := w849039.w823887 (w101969 hx R⁻¹) h' hE
  rw [w889675] at key
  have hR' : (0 : ℝ) < R := hR
  calc w225675 (x E) = R * (((R⁻¹ : ℝ≥0) : ℝ) * w225675 (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order

section w816080
variable [v080436] {n a : ℕ} {s : Sc}

private theorem w415417 (h : v732368 n a s) :
    (10 : ℝ) ^ 6 ≤ v594492 s ∧ (2 : ℝ) ^ n ≤ s.J ∧ v594492 s ^ 2 ≤ s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 530 ≤ s.J ∧
      v594492 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam := by
  obtain ⟨hT, w789970, hbe, -⟩ := h.ok
  have ht : (10 : ℝ) ^ 6 ≤ v594492 s := (w439130.w181769.w056155 le_rfl).trans hT
  have w038255 : 1 ≤ v594492 s := le_trans (by norm_num) ht
  have hE : v594492 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
    (pow_le_pow_right₀ w038255 h.exponent).trans w789970
  have w239942 : 1 ≤ s.lam := (one_le_pow₀ w038255).trans hE
  have w308795 : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ w239942 v080436.w093699).trans hbe
  have hl : s.lam ≤ s.lam ^ 530 := le_self_pow₀ w239942 (by norm_num)
  refine ⟨ht, ?_, (pow_le_pow_right₀ w038255 (by nlinarith)).trans hE, w239942, w308795, hE⟩
  calc (2 : ℝ) ^ n ≤ v594492 s ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ v594492 s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ w038255 (by nlinarith)
    _ ≤ s.J := hE.trans (hl.trans w308795)

private theorem w537974 (h : v732368 n a s) {q : ℕ} [NeZero q] {X : w131897 → ZMod q} (hX : w369767 X)
    (hq : s.v115716 n 10 1 ≤ q) : w323743 s n 10 (w136914 X) := by
  obtain ⟨-, w652714, -, w239942, w308795, -⟩ := w415417 h
  have w513829 : 1 ≤ s.J := w239942.trans ((le_self_pow₀ w239942 (by norm_num)).trans w308795)
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  have : NeZero ((p.1 : ℕ) ^ n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase : s.J ^ (10 * n + 60) ≤ (q : ℝ) := by
    have h1 : (s.v115716 n 10 1 : ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.v115716, Sc.v929462, pow_one]
    push_cast
    have := Nat.le_ceil (s.J ^ ((n + 4) * 10 + 20))
    rw [show (n + 4) * 10 + 20 = 10 * n + 60 by ring] at this ⊢
    linarith
  have hp : ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2.2
  have hpn : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 5 ≤ q := by
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n * s.J ^ 5 ≤ (2 * s.J ^ 10) ^ n * s.J ^ 5 := by gcongr
      _ = 2 ^ n * s.J ^ (10 * n + 5) := by ring
      _ ≤ s.J * s.J ^ (10 * n + 5) := by gcongr
      _ = s.J ^ (10 * n + 6) := by ring
      _ ≤ s.J ^ (10 * n + 60) := pow_le_pow_right₀ w513829 (by omega)
      _ ≤ q := hbase
  have hm : (p.1 : ℕ) ^ n ≤ q := by
    have : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w513829)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := v724198.w242266 hm hX (v724198.w873154 hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs : w398963 ((p.1 : ℕ) ^ n) (w136914 X) = fun ω => ((X ω).val : ZMod ((p.1 : ℕ) ^ n)) :=
    funext fun ω => by simp [w398963, w136914]
  rw [hrs]
  refine hτ.trans ?_
  have w190203 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have w697661 : (0 : ℝ) < s.J ^ 5 := by positivity
  rw [div_le_iff₀ w190203, inv_pow]
  have key : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q / s.J ^ 5 := by rw [le_div_iff₀ w697661]; exact hpn
  have : q / s.J ^ 5 ≤ 2 * (s.J ^ 5)⁻¹ * q := by
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.2 w697661]
  linarith
end w816080

section w626514

private theorem w264680 {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

private theorem w893934 {P Θ ε ρ t l J σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ)
    (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (w911673 : t ^ 6 ≤ ε ^ 3 * l) (w732630 : 0 ≤ σ) (hσ1 : σ ≤ 1) (w042606 : σ ^ 2 = t * ε)
    (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (w513829 : l ^ 530 ≤ J) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧ 3 * (6 * P * l * t ^ 2) ≤ l ^ 2 ∧ 3 * (3 * P * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) + l ^ 138 ≤ 3 * (P * Θ) * l ^ 255 ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) +
        (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have w038255 : 1 ≤ t := le_trans (by norm_num) ht
  have w342257 : 1 ≤ t ^ 2 := one_le_pow₀ w038255
  have hP0 : 0 ≤ P := by linarith
  have w401770 : 0 ≤ ρ := by linarith
  have w423507 : 0 ≤ Θ := by linarith
  have w276637 : t * ε ≤ 1 := by rw [← w042606]; nlinarith
  have w316566 : ε ≤ 1 := by nlinarith
  have w901946 : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le w732630 two_ne_zero).1 (by rw [w042606]; nlinarith)
  have w462405 : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have w026508 : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) w342257
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have w239942 : 1 ≤ l := by linarith
  have w308160 : 0 ≤ l := by linarith
  have w208376 : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have w007199 : t ^ 6 ≤ ε * l := w911673.trans (mul_le_mul_of_nonneg_right w208376 w308160)
  have w046116 : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ w038255 (by norm_num))
  have w602220 : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have w471135 : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have w924107 : 30 ≤ P * σ * l := w471135.trans hed
  have w977049 : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have w717890 : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [w042606]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right w717890 (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left w471135 (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    w264680 (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have w344415 : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine w264680 (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left w977049 (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt w401770
    have w207706 : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have w457600 : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have w194284 : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed w401770
  have w342064 : 30 ≤ ρ * (P * ε * l) := w471135.trans (le_mul_of_one_le_left (by positivity) hρ)
  have w183049 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have w275417 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have w905907 := mul_le_mul_of_nonneg_left hs1 w401770
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have w515597 : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * (l * t ^ 2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * l ^ 255)
  have w501449 : 1 ≤ l * t ^ 2 := one_le_mul_of_one_le_of_one_le w239942 w342257
  have w730498 : 1 ≤ l ^ 255 := one_le_pow₀ w239942
  have w436306 : l ^ 138 ≤ l ^ 255 := pow_le_pow_right₀ w239942 (by norm_num)
  have w456139 : l * l ^ 255 ≤ J := by
    calc l * l ^ 255 = l ^ 256 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ w239942 (by norm_num)
      _ ≤ J := w513829
  have w561093 : 0 ≤ ρ * P * t ^ 2 := by positivity
  have w495216 : P ≤ P * t ^ 2 := le_mul_of_one_le_right hP0 w342257
  have w643135 : 18 * P * t ^ 2 ≤ l := by linarith
  have w739633 : 20 * (ρ * P) ≤ l := by linarith
  have w004267 : 9 * P ≤ l := by linarith
  have w244657 := mul_le_mul_of_nonneg_right w643135 w308160
  have w560937 := mul_le_mul_of_nonneg_right hl w308160
  have w522716 := mul_le_mul_of_nonneg_right w739633 (by positivity : 0 ≤ l ^ 255)
  have w276994 := mul_le_mul_of_nonneg_right w004267 (by positivity : 0 ≤ l ^ 255)
  have w611673 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l * t ^ 2)
  have w797287 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l ^ 255)
  have w699294 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * (l * t ^ 2))
  have w156005 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * l ^ 255)
  have w631421 := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨w471135, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by
      linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end w626514

private theorem w144679 {q : ℕ} [NeZero q] (X : w131897 → ZMod q)
    (ω : w131897) : |(w136914 X ω : ℝ)| ≤ q := by
  simp only [w136914]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

theorem w274627 (w352537 : w826989) (w549977 : w794693)
    (w073129 : w971726)
    (w598498 : w950349) (w520156 : w227708) (w807693 : w579417)
    (w765590 : w040190)
    (w100089 : w578497) (w450110 : w742529) (w499320 : w570073)
    (w565256 : w340348) (w644980 : w542658) (w104071 : w863848) :
        w893764 := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, w716559, w167360, hyL⟩ := h1
  obtain ⟨y', w229982, w510323, w842990⟩ := h0
  have w006770 := w352537 hadm
  obtain ⟨w653026, w989468, w911673, hsq, -, -, w451782, w463900⟩ := w549977 hadm
  obtain ⟨ht, -, w317992, w239942, w308795, w354342⟩ := w415417 hadm
  have w038255 : 1 ≤ v594492 s := le_trans (by norm_num) ht
  have w846707 : 0 ≤ v594492 s := by linarith
  have w168213 : (1 : ℝ) ≤ w226739 n a s := by exact_mod_cast w653026
  have hε : 0 < v874003 n a s := pow_pos (inv_pos.2 (by linarith)) _
  have w650868 : 1 ≤ w464261 a s := by linarith
  have w732630 := Real.sqrt_nonneg (v594492 s * v874003 n a s)
  have hσ1 : √(v594492 s * v874003 n a s) ≤ 1 := by nlinarith [one_le_pow₀ (n := n + 1) w650868]
  have w042606 : √(v594492 s * v874003 n a s) ^ 2 = v594492 s * v874003 n a s := Real.sq_sqrt (by positivity)
  have w160814 : (s.w900349 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn : (n : ℝ) ≤ v594492 s := (w439130.w181769.w293353 (n : ℝ)).trans hadm.ok.1
  have w619423 : 40 * (w226739 n a s : ℝ) * w464261 a s ^ k * v594492 s ^ 2 ≤ s.lam := by
    have w079759 : (w226739 n a s : ℝ) = 8 * n * v594492 s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
    have hk : w464261 a s ^ k ≤ v594492 s ^ ((2 * a + 2) * n) := by
      rw [w464261, ← pow_mul]
      exact pow_le_pow_right₀ w038255 (Nat.mul_le_mul_left _ (by omega))
    have w411456 : (320 : ℝ) ≤ v594492 s ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [w079759]
    calc 40 * (8 * n * v594492 s ^ (2 * a)) * w464261 a s ^ k * v594492 s ^ 2
        ≤ 40 * (8 * v594492 s * v594492 s ^ (2 * a)) * v594492 s ^ ((2 * a + 2) * n) * v594492 s ^ 2 := by gcongr
      _ = 320 * v594492 s ^ (2 * a + (2 * a + 2) * n + 3) := by ring
      _ ≤ v594492 s ^ 3 * v594492 s ^ (2 * a + (2 * a + 2) * n + 3) := by gcongr
      _ = v594492 s ^ (2 * a + (2 * a + 2) * n + 6) := by ring
      _ ≤ v594492 s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ w038255 (by nlinarith)
      _ ≤ s.lam := w354342
  obtain ⟨n1, w570428, w074350, w809400, w888237, w539055, w892391, w533896, w211120, w002111, w282909, w829801, w861260⟩ :=
    w893934 (e := w464261 a s ^ k * v874003 n a s * s.lam)
        (d := w464261 a s ^ k * √(v594492 s * v874003 n a s) * s.lam) ht w168213
      w989468 hε w911673 w732630 hσ1 w042606 (one_le_pow₀ w650868) w619423 w308795 rfl rfl
  rw [← show s.w109547 1 = s.lam⁻¹ ^ 1 from rfl] at w533896 w211120
  set θ := w938979 (w311880 n a s) s.w900349 with w606571
  have h7 : ∀ p : w353565 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (w006770 p).1.w023496
  choose y₄ w962612 using fun p => w520156 (W := (𝒮 p).W) θ (h7 p) (w716559 p) (w229982 p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ w311880 n a s := add_nonneg (by unfold v066965; positivity) (by positivity)
    rw [w606571, w938979, Real.coe_toNNReal', w160814]
    exact max_le (by nlinarith) (by linarith)
  have w448083 : ∀ {i i' : ℕ}, i ≤ i' → s.v115716 n 10 i ≤ s.v115716 n 10 i' := fun h => by
    have hb : 1 ≤ s.v929462 n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := w239942.trans ((le_self_pow₀ w239942 (by norm_num)).trans w308795)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have w461590 := s.w361384 n 10 1
  have w931667 := s.w361384 n 10 (2 * n + 50 - k)
  have : NeZero (s.v115716 n 10 1) := ⟨by omega⟩
  have : NeZero (s.v115716 n 10 (2 * n + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := w060629 w931667 w461590 (w688841 := 0) (w369714 := 1) fun h =>
      Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : w369767 B.X := v887503.w256805 w931667 B.w688841
  have hY : w369767 B.Y := v887503.w256805 w461590 B.w369714
  have w713293 : w369767 B.w864864 := hX.w205776 _
  have h1K : s.v115716 n 10 1 ≤ s.v115716 n 10 (2 * n + 50 - k) := w448083 (by omega)
  obtain ⟨u1, w251492, w702955⟩ := hyL (w136914 B.X) (w537974 hadm hX h1K) (w144679 B.X)
  obtain ⟨u0, w639214, w140355⟩ := w842990 (w136914 B.Y) (w537974 hadm hY le_rfl)
    fun ω => (w144679 B.Y ω).trans (by exact_mod_cast w448083 (by omega))
  obtain ⟨u, b, hu, w549478, w774095⟩ := w073129 (𝒮 := 𝒮) (k := 2 * n + 50 - k) (j := j) B (θ := θ)
      (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ w251492 w639214 w570428 w074350 n1
        (fun p => ⟨w716559 p, w229982 p⟩) w962612 w702955 w140355
  have hJ1 : (1 : ℝ) ≤ s.J := w239942.trans ((le_self_pow₀ w239942 (by norm_num)).trans w308795)
  have hj1 : j + 1 ≤ n := hjn
  have hK' : 2 * n + 49 - k + 1 = 2 * n + 50 - k := by omega
  have hpn : ∀ p : w353565 10 s.J, ((p.1 : ℕ) : ℝ) ^ n ≤ 2 * (s.v115716 n 10 (2 * n + 49 - k) : ℝ) := fun p =>
    (w006770 p).2.2.2.trans (by
      have : (s.v115716 n 10 1 : ℝ) ≤ s.v115716 n 10 (2 * n + 49 - k) := by exact_mod_cast w448083 (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.v115716 n 10 1)])
  have hsize : ∀ p : w353565 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤
      2 * (s.v115716 n 10 (2 * n + 49 - k) : ℝ) ∧
      2 * (s.v115716 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.v115716 n 10 (2 * n + 50 - k) : ℕ) ∧
      Real.log (s.v115716 n 10 (2 * n + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (w006770 p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.v115716 n 10 1 : ℝ) ≤ s.v115716 n 10 (2 * n + 49 - k) := by
        exact_mod_cast w448083 (by omega)
      linarith only [this, h2, h3]
    · have := w451782 (2 * n + 49 - k)
      rw [hK'] at this
      calc 2 * (s.v115716 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤
            2 * (s.v115716 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.v115716 n 10 (2 * n + 50 - k) : ℝ) ≤ (size n s 0 : ℕ) := by
        exact_mod_cast w448083 (by omega)
      have hpos : (0 : ℝ) < s.v115716 n 10 (2 * n + 50 - k) := by
        exact_mod_cast (by omega : 0 < s.v115716 n 10 (2 * n + 50 - k))
      have w308160 : 0 ≤ Real.log (size n s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.w361384 n 10 (3 * n + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      have w536689 : s.lam ≤ s.J := (le_self_pow₀ w239942 (by norm_num)).trans w308795
      calc Real.log (s.v115716 n 10 (2 * n + 50 - k) : ℕ) ≤ Real.log (size n s 0 : ℕ) :=
            Real.log_le_log hpos hle
        _ ≤ 400 * n * Real.log (size n s 0 : ℕ) :=
            le_mul_of_one_le_left w308160 (by linarith only [hn1])
        _ ≤ s.J := by linarith only [w463900, w317992, w536689]
  have w712332 : ∀ p, v214822 B.w864864 id (b p) (j + 1) (2 * (s.v115716 n 10 (2 * n + 49 - k) : ℝ)) s.J :=
      fun p =>
    ⟨w713293.1, w713293, w549478 p, hsize p⟩
  have w109255 : ∀ p, v214822 B.w864864 id (w226739 n a s • b p) (j + 1)
      (2 * (s.v115716 n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨w713293.1, w713293, w849039.w979112 (w549478 p) _, hsize p⟩
  have w688135 := fun p (hp : ∀ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w369767 E →
      v780494 (fun ω => E ω ≠ w398963 _ (w136914 B.w864864) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up n E) ≤ 12 * (w464261 a s ^ k * v874003 n a s * s.lam)) =>
    w499320 (w226739 n a s) (w006770 p).1 hj1 (w712332 p) (w962612 p).1 (hpn p) hp
  choose Y w556062 using fun p => w565256 (W := (𝒮 p).W) s.w900349 (w109255 p)
  have w892596 : w953472 (2 * (9 * w464261 a s ^ k * v874003 n a s) + s.w109547 1) fun p =>
      dist (A.w420401 p.1 (w226739 n a s • u)) ((𝒮 p).v133105 (w226739 n a s • b p)) ≤
        w226739 n a s * (7 * (w464261 a s ^ k * v874003 n a s * s.lam)) ∧
      w949109 B.w864864 id (w226739 n a s • b p) (j + 1) (2 * (s.v115716 n 10 (2 * n + 49 - k) : ℝ)) s.J
        (2 * w226739 n a s * (12 * (w464261 a s ^ k * v874003 n a s * s.lam))) :=
    w774095.mono le_rfl fun p hp => ⟨by
      rw [v746865.w817772, w379801.w460046, w903466.v039638]
      exact mul_le_mul_of_nonneg_left hp.1 (w226739 n a s).2, (w688135 p hp.2.2).1⟩
  obtain ⟨w962502, w695579⟩ := w598498 (𝒮 := 𝒮) (k := 2 * n + 49 - k) (j := j + 1)
      (Q := s.v115716 n 10 (2 * n + 50 - k))
    (Z := B.w864864) (x := id) (v := w226739 n a s • u) (b := fun p => w226739 n a s • b p) (Y := Y) hA hadm
        (by omega) (by omega)
    hj1 (w448083 (by omega)) (hu.smul hA _) w809400 w888237 w109255 w556062 w892596
  refine ⟨Y, fun p => (w556062 p).1, ?_, fun V hV w245832 => ?_⟩
  swap
  · rw [show 2 * n + 50 - (k + 1) = 2 * n + 49 - k by omega] at w245832
    obtain ⟨w, hw, w188908⟩ := w695579 V hV w245832
    rw [pow_succ (w464261 a s) k]
    exact ⟨w, hw.mono w539055 w892391, w188908.mono w211120 w861260⟩
  rw [pow_succ (w464261 a s) k, Nat.add_sub_add_right]
  refine (((w167360.v873474 w510323).v873474 w774095).v873474 w962502).mono w533896 fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ =>
      ⟨?_, ?_, fun E hE => (Hp E hE).trans w829801⟩
  ·
    obtain ⟨w512442, w017274, w350326⟩ := w765590 (L := T.low p) (w006770 p).1 (w006770 p).2.2.1
        (w006770 p).2.1 w653026 rfl hjn
    have w643850 := (w807693 (h7 p) w017274 (w716559 p) (w229982 p) (w962612 p) w846707 Hc.2.1).1 H1.1 H0.1
    have r := w101969 w017274.w228972.1 s.w900349
    have w145241 := w982939 w450110 r.eqv (w101969 w017274.w228972.2.2 _)
      (w849039.w315389 (w962612 p).1 _) w350326 (w597359 w643850 (w226739 n a s))
    have lm := w644980 (w006770 p).1 hj1 (w109255 p) (w556062 p) r (w017274.le.1.smul s.w900349)
      ((w688135 p Hc.2.2).2.1 _ _ r.eqv (w017274.le.1.smul s.w900349) w145241)
    exact w893235 lm (by rw [w160814]; exact w002111)
  ·
    obtain ⟨w166199, w908310, w222972, w389869⟩ := w100089 (L := T.high p) (i := j - k) (j := j) (w006770 p).1
        (w006770 p).2.2.1 w653026
      (Nat.sub_le j k) hjn
    have w273917 := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at w273917
    have w007433 := (w807693 (h7 p) w908310 (w716559 p) (w229982 p) (w962612 p) w846707 Hc.2.1).2 w273917 H0.2.1
    have hR : (0 : ℝ≥0) < w999028 (w311880 n a s) s.w900349 :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, w160814]; linarith) (w006770 p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ v594492 s := by
      refine w264680 w846707 ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have w971654 : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right w971654 hp0).trans (w006770 p).1.w536605.1
    have w254702 : ∀ E : w131897 → ZMod ((p.1 : ℕ) ^ (j + 1)), w369767 E →
        w225675 (w226739 n a s • w166199 E) ≤ 2 * w226739 n a s * s.w900349 * v594492 s := fun E hE => by
      rw [w889675, w160814]
      have h1 := w917406 hR w908310.w228972.2.2 w908310.le.2.2 hE
      have h2 : (w999028 (w311880 n a s) s.w900349 : ℝ) ≤ 2 * s.lam := by
        rw [← w160814]; exact_mod_cast (w006770 p).1.le.2.2
      have h3 : w225675 (w166199 E) ≤ 2 * s.lam * v594492 s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (w226739 n a s : ℝ) * w225675 (w166199 E) ≤ w226739 n a s * (2 * s.lam * v594492 s) :=
            mul_le_mul_of_nonneg_left h3 (w226739 n a s).2
        _ = _ := by ring
    have w789637 := w104071 (w006770 p).1 hj1 (w109255 p) (w556062 p) (w101969 w908310.w228972.2.2 _) w653026 w254702 w222972
      ((w688135 p Hc.2.2).2.2 w166199 _ w007433) Hp
    have hz : w762319 (v645221 (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).w228972
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (w100089 (L := T.high p) (i := i) (j := j) (w006770 p).1 (w006770 p).2.2.1 w653026
            (by omega) hjn).choose_spec.1.w228972.1
    have w285731 := w467160 w450110 (w556062 p).1 w222972 (w849039.w315389 hz.eqv _) w789637 w389869
    exact w893235 w285731 (by rw [w160814]; exact w282909)

end w439130.E.w999802
