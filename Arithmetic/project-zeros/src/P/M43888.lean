module
public import P.M26065
public import P.M86618
public import P.M52190
public import P.M54630
public import P.M27143
public import P.M00765
public import P.M73375
public import P.M13136
public import P.M07908
public import P.M73284
public import P.M76480
public import P.M04475
public import P.M88010
public import P.M63565
public import P.M17259

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w134787
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

set_option maxHeartbeats 800000 in
theorem w690192 (hTS : v193216.w103517) (w158879 : w883580.w416668) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ, 1 ≤ C ∧ ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.w953472 (Θ ^ (-(A : ℝ))) fun P =>
        ∀ E : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 E →
          dist (w967363 (w := w) sc.n ϖ r 0 g f P E) (w142633 (w := w) sc.n (v795985.w229600 r (w710799 g f)) P E) ≤
            Θ ^ (-(A : ℝ)) := by
  obtain ⟨w593578, w248363⟩ := w817537 hTS w158879
  obtain ⟨cS, w965514⟩ := w806247
  refine ⟨w593578 + cS, fun ce hce A => ?_⟩
  obtain ⟨w686899, w242070, w941601⟩ := w248363 ce (by omega) (2 * A + 10)
  obtain ⟨cF, hF⟩ := w920300.w502244.w763012.w244194 w158879 ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = w242070 + cS + cF + (10000 + 20 * ce) + 2000000 + 1000 * (cF + 31) +
      729 * (2 * A + 10) := ⟨_, rfl⟩
  refine ⟨w686899 + 1, c, by omega, ?_⟩
  intro w sc g w106278 w643445 w465659 w889606 w528228 he Θ r hr1 hrn w156941 hΘ w671688 w981415 w630171 hη ϖ i₀ hi₀ w339800 hϖ f w044520 hf
  rcases sc.ω.S.eq_empty_or_nonempty with hS | ⟨P₀, hP₀⟩
  · refine v052466.w953472.mono sc.ω (v052466.w064037 sc.ω (Q := fun _ => False) fun P hP => ?_)
      (Real.rpow_nonneg (by linarith) _) fun _ _ h => h.elim
    rw [hS] at hP
    exact absurd hP (Finset.notMem_empty P)
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : 0 < Θ := by linarith
  have w417284 : (1 : ℝ) ≤ sc.G := w857782.trans sc.w935568
  have w005050 : (100 : ℝ) ≤ sc.G := sc.w487912.trans sc.w935568
  obtain ⟨-, w354342, w874779, w691213, -, -, -, -⟩ := id w643445
  have w814361 : 0 < g.β := g.w751549
  have w117257 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ w857782 (by omega)).trans w874779
  have w414016 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.w487912 w404670.le
  have w137334 : 100 ≤ g.β := by linarith [sc.w487912]
  have w893992 : 100 ≤ g.β * sc.T := w137334.trans (le_mul_of_one_le_right w814361.le w857782)
  have w231552 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left w404670.le (by linarith)
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have w967713 : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w048730 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ w320978 (by omega)).trans w691213
  have w829595 : g.β * sc.T ≤ sc.G :=
    (le_self_pow₀ w320978 (by omega : c ≠ 0)).trans w465659
  have w517208 : Θ ≤ sc.T := (le_self_pow₀ w650868 (by omega)).trans w671688
  have w838541 : i₀ ≤ g.K := by omega
  have w603626 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have w611488 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast w838541) g.w890138.le)) w354342
  have w326949 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right w814361.le w603626
  have w669437 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left w611488 w814361.le
  have w070453 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have w482701 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have w041374 : (0 : ℝ) < ϖ := by linarith
  have w845218 : 0 < ϖ := by exact_mod_cast w041374
  have w611096 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) ∧ r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) ∧
      ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    have hw := sc.w694196 P hP
    have h4 : 4 * (ϖ : ℝ) < sc.lo := by rw [hϖ]; linarith
    have w573582 : (r : ℝ) < sc.lo := by linarith
    have h7 : (7 : ℝ) ≤ sc.lo := by linarith
    refine ⟨by exact_mod_cast h7.trans hw.1, by exact_mod_cast w573582.trans_le hw.1, by linarith [hw.1], hw.2⟩
  have w180309 : (7 : ℝ) ≤ sc.Y := by
    have h := w611096 P₀ hP₀
    have : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h.1
    linarith [h.2.2.2]
  have w722820 : (1 : ℝ) ≤ sc.Y := by linarith
  have w515559 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ w722820
  have w108215 : 0 ≤ Real.log sc.Y := Real.log_nonneg w722820
  have w618199 : 0 ≤ sc.n * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) w108215
  have w271969 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg w320978
  have w414347 : sc.Y ^ sc.n ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos w515559)
  have w300150 : g.β * sc.T ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos w320978)
  have w667311 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w432456 : ∀ k m : ℕ, 0 < m → k * m ≤ c → Θ ^ k ≤ sc.T ^ (1 / (m : ℝ)) := fun k m hm w815056 =>
    w500173.w690038 w650868 w671688 (by exact_mod_cast hm) (by exact_mod_cast w815056)
  have w155282 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := w432456 2 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have w421335 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ w423507.le
  have hcF : cF ≤ c := by omega
  have w263654 : Real.log (sc.Y ^ sc.n) ≤ Θ := by rw [Real.log_pow]; exact w981415
  have w785303 : Θ ^ (cF + 31) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := w432456 (cF + 31) 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  obtain ⟨q, q', w190203, w944487, w724704, w166180, w879427, w226118, w222804⟩ := w500173.w188763 (r := r) (c := cF) w515559
    w263654 w893992 w630171 w857782 w231552 w156941 hΘ w785303 w814361 rfl w106278.1.2
  haveI : NeZero q := ⟨w190203.ne'⟩
  haveI : NeZero q' := ⟨w944487.ne'⟩
  have w098729 : Real.log q ≤ sc.T := by
    have w450847 : 0 ≤ Real.log q' := Real.log_nonneg (Nat.one_le_cast.2 w944487)
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  set R : ℕ := ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊ with w528665
  have w235926 : (ϖ : ℝ) * sc.G ^ 2 ≤ R := Nat.le_ceil _
  have w751564 : (R : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R : ℝ) < (ϖ : ℝ) * sc.G ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right w482701 (sq_nonneg _)
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ w417284
    have h4 : 100 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right w005050 (by linarith)
    have e1 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have e2 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  obtain ⟨J⟩ := hF w sc g (w386538.w635123 w643445 w857782 hcF) ((pow_le_pow_right₀ w320978 hcF).trans w465659) he w106278.1.2
    (w501028 g f) q (w920300.w322900.w035634 g f w044520) (w500173.w755395 g f)
    (w500173.w334869 g f) w166180 w098729
  have w234599 : cS ≤ c := by omega
  have w800729 := w965514 w sc g (w111917.mono (by omega) w106278) ((pow_le_pow_right₀ w320978 w234599).trans w465659) w889606
    ((pow_le_pow_right₀ w417284 w234599).trans w528228) Θ r r 0 hr1 (by simp) hrn w156941 hΘ ((pow_le_pow_right₀ w650868 w234599).trans w671688)
    w981415 w630171 hη ϖ i₀ w339800 hϖ f w044520 hf R w235926 w751564 q q' w724704 w879427 w222804 J
  have w730544 : sc.G ^ 100 ≤ sc.ω.Λ := (pow_le_pow_right₀ w417284 (by omega)).trans w528228
  have w062960 : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have w669174 : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) :=
    le_trans (le_of_eq (by ring)) w724704
  have w775088 := (w935643 (w := w) w889606 w062960 (w920300.w322900.w035634 g f w044520)
    (w500173.w334869 g f) J w669174 w879427 w222804 w730544 w070453 w482701 w235926 w751564).1
  have w094721 : 10 * w648824.v670591 sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    unfold w648824.v670591
    exact w500173.w402016 w889606.1
  have hZT : (100 * Θ) ^ 1000000 ≤ sc.T := by
    calc (100 * Θ) ^ 1000000 ≤ (Θ ^ 2) ^ 1000000 := pow_le_pow_left₀ (by positivity) w421335 _
      _ = Θ ^ 2000000 := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ w650868 (by omega)
      _ ≤ sc.T := w671688
  have hτ' : 0 < sc.τ / sc.T := div_pos sc.w282656 w404670
  have w925897 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.w282656.le w857782
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ 100 * Θ := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have w511248 : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ w404670]
    linarith
  have w184674 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := (pow_le_pow_right₀ w417284 (by omega)).trans w528228
  have M2 := w524132.w015536 w889606 he w184674 (by linarith : (100 : ℝ) ≤ 100 * Θ) hZT (by linarith) hτ' w925897 hcard
    (q := fun _ : Unit × Fin (r + 1) => q') (fun _ => w511248) (fun _ => by linarith) w094721 w775088
    (fun P => w664613.w456076 sc.n ϖ r 0 g w044520 P) w800729
  have w860387 : w242070 ≤ c := by omega
  have w918520 : ⌈(w686899 : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg w650868)) g.w890138.le
    push_cast
    linarith
  have w064955 := v052466.w600634 sc.ω (Finset.range (r + 1)) (fun _ => Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
    (fun k P => w838105 (Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
      (w142633 (w := w) sc.n (v795985.w687120 r k (v795985.w313887 r (r - k) k (w710799 g f))) P) (w967363 sc.n ϖ r 0 g f P))
    (fun k hk => w941601 w sc g (w111917.mono (by omega) w106278) (w386538.w635123 w643445 w857782 w860387)
      ((pow_le_pow_right₀ w320978 w860387).trans w465659) w889606 ((pow_le_pow_right₀ w417284 w860387).trans w528228) he Θ r k hr1
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hrn w156941 hΘ ((pow_le_pow_right₀ w650868 w860387).trans w671688) w981415 w630171 hη
      ϖ i₀ w918520 w339800 hϖ f w044520 hf)
  set a : ℝ := Θ ^ A with w112074
  have ha : 1 ≤ a := one_le_pow₀ w650868
  have w058502 : Θ ^ (2 * A + 10) = a ^ 2 * Θ ^ 10 := by rw [w112074]; ring
  have hA' : Θ ^ (-((2 * A + 10 : ℕ) : ℝ)) = (a ^ 2 * Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg w423507.le, Real.rpow_natCast, w058502]
  have hA : Θ ^ (-(A : ℝ)) = a⁻¹ := by rw [Real.rpow_neg w423507.le, Real.rpow_natCast]
  have w961853 : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by positivity
  have w032394 : ∀ j ≤ 6, w648824.v670591 sc j ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by
    intro j hj
    have h1 := w500173.w754391 w857782 hj
    have h2 : Θ ^ (2 * A + 10) ≤ sc.T ^ (1 / 729 : ℝ) := by
      have h := w432456 (2 * A + 10) 729 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    unfold w648824.v670591
    refine h1.trans ?_
    rw [Real.rpow_neg w404670.le, ← w058502]
    exact inv_anti₀ (by positivity) h2
  have h5 := w032394 5 (by norm_num)
  have w911673 := w032394 6 le_rfl
  have w502008 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg w404670.le _
  have w264636 : 0 ≤ w648824.v670591 sc 6 := Real.rpow_nonneg w404670.le _
  have w157920 : 62 * (a ^ 2 * Θ ^ 10)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have h2 : Θ ^ 10 ≤ a ^ 2 * Θ ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    norm_num at h1
    linarith
  rw [hA]
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω w064955 M2) ?_ fun P hP hQ E hE => ?_
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hA']
    have := w500173.w606095 hΘ ha w156941 w264636 w911673
    push_cast
    linarith
  · obtain ⟨h7, w518737, w998519, w768970⟩ := w611096 P hP
    have w789783 := w500173.w221274 w.w012600 g f w044520 hf P (by linarith) w998519
    have w522544 : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ + (20 * w648824.v670591 sc 6 + 4 * (10 * w648824.v670591 sc 5) + w648824.v670591 sc 6) := by
      linarith
    have w806824 : (a ^ 2 * Θ ^ 10)⁻¹ + (20 * w648824.v670591 sc 6 + 4 * (10 * w648824.v670591 sc 5) + w648824.v670591 sc 6) ≤
        62 * (a ^ 2 * Θ ^ 10)⁻¹ := by linarith
    have hd := w500173.w706022 (w := w) hr1 sc.w098468 w845218 g f P h7 w518737 w789783 w522544 (by linarith)
      (fun k hk => by
        intro E₁ E₂ h
        refine (hQ.1 k (Finset.mem_range.2 (by omega)) E₁ E₂ h).trans ?_
        rw [hA']
        linarith)
      (fun E hE => (hQ.2 E hE).trans (by linarith)) hE
    refine hd.trans ?_
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have hL : ((r : ℝ) + 1) * sc.n * Real.log (P : ℕ) ≤ ((r : ℝ) + 1) * Θ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 w768970) (Nat.cast_nonneg _)) w981415
    exact w500173.w353907 hΘ ha (Nat.cast_nonneg r) w156941 hL w522544 w806824

end w920300.v359527.w134787
