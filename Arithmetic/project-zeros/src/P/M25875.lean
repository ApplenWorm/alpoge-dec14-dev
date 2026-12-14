module

public import P.M22798
public import P.M71056
public import P.M42036
public import P.M33164
public import P.M56282
public import P.M40698
public import P.M78063
public import P.M48772
public import P.M03106

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w265117 {κ : Type} [Fintype κ] [DecidableEq κ] {q q' : ℕ} [NeZero q] [NeZero q']
    (X : w131897 → w778835 w.D q') (w975236 : κ → w131897 → w778835 w.D q) (hU : w369767 (v908891 X fun o k => w975236 k o)) :
    w369767 (v908891 X fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o) := by
  obtain ⟨hX, hY, hXY⟩ := w250976.1 hU
  have hs := Indep.w381272 hY hXY.symm fun x : w778835 w.D q' =>
    Equiv.addRight (fun _ : κ => w909024 (w.v072991 1) q (-w136914 (w.v072991 1) x))
  exact w250976.2 ⟨hX, hs.1, hs.2.symm⟩

set_option maxHeartbeats 800000 in
theorem v908000 {κ : Type} [Fintype κ] [DecidableEq κ] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → w354910 L)
    (hc : 1 ≤ c) (w009678 : 2 ≤ c) (hS : ∀ k, w733139 w sc c B m (S k)) (hsum : w733139 w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → w979548 m (S k) (S l) = 0) (w254759 : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (hq : w668408 w sc m q) (hq' : w668408 w sc m q')
    (w985840 : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : w131897 → w778835 w.D q') (w975236 : κ → w131897 → w778835 w.D q)
    (hU : w369767 (v908891 X fun o k => w975236 k o)) :
    w369767 (v908891 X fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o) ∧
      dist ((w381257 Finset.univ fun k => R.w293067 (S k) q (w975236 k)) ⊞₂
          w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o))
        (R.w293067 (∑ k, S k) q' X ⊞₂ w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ≤
        sc.e * sc.T ^ 2 * Fintype.card κ ∧
      w530770 (w381257 Finset.univ fun k => R.w293067 (S k) q (w975236 k))
               (w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ≤
        sc.e * sc.T ^ 4 * Fintype.card κ := by
  classical
  have hAU := w265117 X w975236 hU
  obtain ⟨hX, w123109, -⟩ := w250976.1 hU
  have w389562 : ∀ k, w369767 (w975236 k) := ((w834876 (E := w975236)).1 w123109).1
  have w293482 : Loc (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o) := (w250976.1 hAU).2.1.1
  have w142865 := (w250976.1 hAU).2.1
  obtain ⟨hm1, hmn, g, w080981, w850534, -⟩ := id hsum
  have hn : (w816080.depth sc m).n = m := w816080.w495889 hm1 hmn
  obtain ⟨-, hT', w681963, -⟩ := w816080.w543995 sc m
  have hT := sc.w487912
  have he0 := sc.w126749
  have w551961 := sc.w282656
  have w251178 : 0 ≤ sc.e * sc.T ^ 2 := by positivity
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc := w.w284840
  have w336675 : 1 ≤ w.w809109 := w110546.trans hdc
  have w251034 : w.w809109 ≤ (w816080.depth sc m).T :=
    (le_self_pow₀ w336675 (by norm_num : (10 : ℕ) ≠ 0)).trans w080981.2.2.2
  have w660186 : w.w231743 (w816080.depth sc m).ω := w080981.2.2.1.w131364
  have w544534 : (Fintype.card κ : ℝ) ≤ sc.T := hcard.trans (by
    calc sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w279836 : H (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o) ≤ sc.T ^ 2 := by
    refine (w883580.w340130 w293482).trans ?_
    have w463900 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have w439582 : Real.log (Fintype.card (κ → w778835 w.D q)) =
        Fintype.card κ * (Fintype.card w.D * Real.log q) := by
      simp [Fintype.card_fun, ZMod.card, Real.log_pow] <;> ring
    rw [w439582]
    calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log q) ≤ sc.T * sc.T :=
          mul_le_mul w544534 hq.2 (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  have hSt : ∀ k τ, w849085 m (S k τ) ∧ ∀ j μ, S k τ j μ ≤ 1 := fun k τ => by
    obtain ⟨-, -, _, -, -, w408410⟩ := hS k
    exact ⟨(w408410 τ).1, (w408410 τ).2.2⟩
  have w532384 : ∀ i : κ × (L ≃ₐ[ℚ] L), w849085 (w816080.depth sc m).n (S i.1 i.2) := fun i => by
    rw [hn]; exact (hSt i.1 i.2).1
  have hle : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ ≤ 1 := fun i => (hSt i.1 i.2).2
  have w791923 : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ = 0 ∨ S i.1 i.2 j μ = 1 := fun i => w254759 i.1 i.2
  have w404670 : w733139 w sc c B m (0 : w354910 L) :=
    ⟨hm1, hmn, g, w080981, w850534, fun τ => ⟨w883580.Field.v690086.w003011.w738663.w698673.w797619 m,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => by simp⟩⟩
  obtain ⟨⟨-, w665466⟩, -, -, w874779, w691213, -⟩ := w080981.1
  have w195375 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans w874779
  have w814361 : 0 < g.β := by linarith
  have w607208 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right w665466 w814361.le
    rwa [inv_mul_cancel₀ w814361.ne'] at this
  have w320978 : 1 ≤ g.β * sc.T := by nlinarith
  have w651980 : g.β * sc.T ≤ sc.lo := by
    have := pow_le_pow_right₀ w320978 hc
    rw [pow_one] at this
    exact this.trans w691213
  have w369222 : 10 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    have w754179 := w080981.2.2.2
    rcases le_or_gt w.w809109 10 with h | h
    · nlinarith
    · have h2 : w.w809109 ^ 2 ≤ w.w809109 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have w313550 : sc.T ≤ sc.τ * sc.lo := by
    nlinarith [mul_le_mul_of_nonneg_left w651980 w551961.le, mul_le_mul_of_nonneg_right w607208 (by linarith : (0 : ℝ) ≤ sc.T)]
  have w206306 : 1 ≤ sc.lo := by linarith
  have w032394 : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (w816080.depth sc m).n : ℕ) : ℝ) / q' ≤
      sc.τ / 10 ∧ (P : ℕ) ^ (w816080.depth sc m).n ≤ q' := by
    intro P hP
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have hY : 0 ≤ sc.Y := le_trans (Nat.cast_nonneg _) w768970
    have w556062 : 0 ≤ sc.Y ^ m := pow_nonneg hY m
    have w022361 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 m
    have w944487 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.τ * q' := by
      nlinarith [mul_le_mul_of_nonneg_left hq'.1 w551961.le, mul_le_mul_of_nonneg_left w313550 w556062,
        mul_le_mul_of_nonneg_left w369222 w556062]
    have h2 : sc.Y ^ m ≤ q' := by nlinarith [mul_le_mul_of_nonneg_left w206306 w556062, hq'.1]
    rw [hn]
    push_cast
    constructor
    · rw [div_le_iff₀ w944487]
      nlinarith [mul_le_mul_of_nonneg_left w022361 (by linarith : (0 : ℝ) ≤ Fintype.card w.D)]
    · exact_mod_cast w022361.trans h2
  have w724704 : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 8 := by
    rw [div_le_iff₀ w190203]; linarith
  have hx := R.w973593 m S (fun _ => q) w975236 (fun _ => (1 : ℝ≥0)) w544534 hS (fun _ => hq) w389562 (fun _ => le_rfl)
  have hx' := R.w973593 (ν := Unit) m (fun _ => ∑ k, S k) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => hsum) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have hx0 := R.w973593 (ν := Unit) m (fun _ => (0 : w354910 L)) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => w404670) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have w105713 : ∀ y : w.W.M.F, (w381257 (Finset.univ : Finset Unit) fun _ => y) = y := fun y => by simp [w381257]
  simp only [one_smul] at hx hx' hx0
  rw [w105713] at hx' hx0
  rw [R.zero] at hx0
  have w721131 : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n))
      (ε : ℝ) (V : Unit → w131897 → 𝓞 L), w.w356504 P (w816080.depth sc m).n ε E' V → w369767 (fun o i => E' i o) :=
    fun P E' ε V h => by convert h.1 using 2
  have hz : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n)),
      w369767 (fun o i => E' i o) → ∀ i, w.v886128.v439092 P (w816080.depth sc m).n 0 (E' i) = 0 := fun P E' w745764 i =>
    w883580.Field.v690086.w003011.w738663.w698673.w356519 w.v886128 P _ (((w834876 (E := E')).1 w745764).1 i)
  have w758297 : Fintype.card κ ≤ 1 → ∀ P ∈ sc.ω.S, ∀ [NeZero ((P : ℕ) ^ (w816080.depth sc m).n)], ∃
      (E' : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n)),
      w.w356504 P (w816080.depth sc m).n sc.τ E' (fun _ => w.w623945 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o) ∧
      w369767 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.w293067 P (w816080.depth sc m).n (i.2 • w136914 (w.v072991 1) (w.w425505 1 (w975236 i.1) (fun o' => -w.w623945 1 X o') o))) ∧
      w.w356504 P (w816080.depth sc m).n sc.τ
        (fun i o => E' ((), i.2) o + w.w293067 P (w816080.depth sc m).n
          (i.2 • w136914 (w.v072991 1) (w.w425505 1 (w975236 i.1) (fun o' => -w.w623945 1 X o') o)))
        (fun k => w.w623945 1 (w975236 k)) := by
    intro h1 P hP _
    have hSp : P ∈ w.w467740 := w660186 hP
    obtain ⟨he1, w158248⟩ := w032394 P hP
    obtain ⟨E', w074268, w515480, w513829, w515585⟩ :=
      w417168.w763269 w hSp (n := (w816080.depth sc m).n) (Or.inr h1) w158248 X w975236 hU
    exact ⟨E', ⟨w074268.1, fun α τ' => (w074268.2 α τ').trans (by linarith)⟩, w515480, w513829,
      ⟨w515585.1, fun α τ' => (w515585.2 α τ').trans (by linarith)⟩⟩
  have hN : w225675 (w381257 Finset.univ fun k => R.w293067 (S k) q (w975236 k)) ≤ Fintype.card κ * (sc.T / 2) := by
    refine (w883580.Field.v690086.w959298.w954858 w _ _).trans ?_
    have h1 : ∀ k, w225675 (R.w293067 (S k) q (w975236 k)) ≤ sc.T / 2 := fun k => by
      have h2 := R.w353427 hc w009678 (hS k) hq (w389562 k)
      have h3 : 0 ≤ w225675 (R.w293067 (S k) q (w975236 k)) := dist_nonneg
      nlinarith
    calc ∑ k ∈ Finset.univ, w225675 (R.w293067 (S k) q (w975236 k)) ≤ ∑ _k ∈ (Finset.univ : Finset κ), sc.T / 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = Fintype.card κ * (sc.T / 2) := by simp
  have w595136 : w225675 (0 : w.W.M.F) ≤ Fintype.card κ * (sc.T / 2) := by
    rw [w225675, dist_self]; positivity
  have w213196 : 0 ≤ sc.e * sc.T ^ 3 := by positivity
  have w458475 : sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) w251178]
  refine ⟨hAU, ?_, ?_⟩
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [w381257, R.zero]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : dist ((w381257 Finset.univ fun k => R.w293067 (S k) q (w975236 k)) ⊞₂ (1 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o))
            (R.w293067 (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 2 := by
            refine w315057 w251034 w660186 hx hx' w293482 w293482 w279836 w279836 le_rfl le_rfl ?_
            intro P hP
            have hSp : P ∈ w.w467740 := w660186 hP
            haveI : NeZero ((P : ℕ) ^ (w816080.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', w074268, w515480, w513829, w515585⟩ := w758297 h1 P hP
            refine ⟨_, E', w515585, w074268, ?_⟩
            have hc' := w466250.v930172 w   hSp (fun i => S i.1 i.2) w532384 hle w791923 (fun k l _ w794563 => absurd (Fintype.card_le_one_iff.1 h1 k l) w794563) w142865 E' (w721131 P E' _ _ w074268)
              w515480 (fun i a => w.w293067 P (w816080.depth sc m).n (i.2 • w136914 (w.v072991 1) (a i.1))) w513829
            simp only [one_smul, Finset.sum_apply]
            exact (dist_eq_zero.2 hc').le
        simp only [one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        calc _ ≤ 0 + sc.e * sc.T ^ 2 := key
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk w251178]
    · have key : dist ((w381257 Finset.univ fun k => R.w293067 (S k) q (w975236 k)) ⊞₂ (1 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o))
            (R.w293067 (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := by
          refine w315057 w251034 w660186 hx hx' w293482 w293482 w279836 w279836 le_rfl le_rfl ?_
          intro P hP
          obtain ⟨E, E', hE, w745764, hd, -⟩ :=
            w916253.w167505 S hc hS hsum hdisj w254759 hcard h2 hq hq' w985840 X w975236 hU P hP
          refine ⟨E, E', hE, w745764, ?_⟩
          simp only [one_smul]
          exact hd
      simp only [one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := key
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk w251178]
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [w381257]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : 0 - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ w530770 ((w381257 Finset.univ fun k => R.w293067 (S k) q (w975236 k)) ⊞₂ (0 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ∧
            w530770 ((w381257 Finset.univ fun k => R.w293067 (S k) q (w975236 k)) ⊞₂ (0 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
            refine w167088 w251034 w660186 hx hx0 w293482 w293482 w279836 w279836 zero_le_one le_rfl hN w595136 ?_
            intro P hP
            have hSp : P ∈ w.w467740 := w660186 hP
            haveI : NeZero ((P : ℕ) ^ (w816080.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', w074268, w515480, w513829, w515585⟩ := w758297 h1 P hP
            refine ⟨_, E', w515585, w074268, ?_⟩
            have hc' := w466250.w706410     w hSp (fun i => S i.1 i.2) w532384 hle w791923 (fun k l _ w794563 => absurd (Fintype.card_le_one_iff.1 h1 k l) w794563) w142865 E'
              (w721131 P E' _ _ w074268) w515480 (fun i a => w.w293067 P (w816080.depth sc m).n (i.2 • w136914 (w.v072991 1) (a i.1))) w513829
            simp only [Pi.zero_apply, hz P E' (w721131 P E' _ _ w074268), w883580.Field.v690086.w003011.w738663.w698673.w375732,
              w903466.v720974, w903466.w360789, w903466.w305512, one_smul]
            erw [w903466.w360789, w903466.w305512]
            exact ⟨hc'.ge, hc'.le⟩
        simp only [w903466.v720974, w903466.w360789, w903466.w305512, one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        have hfin : Fintype.card κ * (sc.T / 2) + 1 ≤ sc.T * Fintype.card κ := by nlinarith
        calc _ ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
          _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin w213196]
          _ = _ := by ring
    · have key : -(sc.e * sc.T ^ 2) - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ w530770 ((w381257 Finset.univ fun k => R.w293067 (S k) q (w975236 k)) ⊞₂ (0 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ∧
            w530770 ((w381257 Finset.univ fun k => R.w293067 (S k) q (w975236 k)) ⊞₂ (0 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • w851296 w.W (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
          refine w167088 w251034 w660186 hx hx0 w293482 w293482 w279836 w279836 zero_le_one le_rfl hN w595136 ?_
          intro P hP
          obtain ⟨E, E', hE, w745764, -, hip⟩ :=
            w916253.w167505 S hc hS hsum hdisj w254759 hcard h2 hq hq' w985840 X w975236 hU P hP
          refine ⟨E, E', hE, w745764, ?_⟩
          simp only [Pi.zero_apply, hz P E' (w721131 P E' _ _ w745764), w883580.Field.v690086.w003011.w738663.w698673.w375732,
            w903466.v720974, w903466.w360789, w903466.w305512, one_smul]
          erw [w903466.w360789, w903466.w305512]
          exact abs_le.1 hip
      simp only [w903466.v720974, w903466.w360789, w903466.w305512, one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      have hfin : Fintype.card κ * (sc.T / 2) + 2 ≤ sc.T * Fintype.card κ := by nlinarith
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
        _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin w213196]
        _ = _ := by ring

end w920300.v476373
