import P.M89658
import P.M44360

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560 w439130.w906888.w682013.w597945
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

set_option maxHeartbeats 1000000 in
theorem w543417 {A : v166225} {n : ℕ} {L : w140411 A n} (h : L.v502187) :
    w597945.v502187 L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, w535036⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, w894435, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, w794754, -, -⟩,
      ⟨sz, -, H1, x⟩, -, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have w383021 : (1 : ℝ) ≤ L.U := by linarith
  have w857491 : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ w383021 hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ w383021
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have w399601 : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [w857491 (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (w399601.trans (pow_le_pow_right₀ w383021 hi))
  have w146188 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have w455129 : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans
      (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have w585370 : 1 ≤ L.J := (one 36).trans J
  have w510753 : m * L.ρ ≤ L.S.w392597 := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have w308122 : (m : ℝ) * L.ρ ≤ L.S.w392597 := by exact_mod_cast w510753
  have w353073 : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [w857491 (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
  have w588463 : (1 : ℝ) ≤ L.S.w392597 := by exact_mod_cast L.S.one_le
  have c0 := L.S.w727006.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.w392597 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) w308122 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.w392597 →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have w214124 : 0 ≤ L.S.c₀ * (L.S.w392597 : ℝ) ^ 3 := by positivity
  have w553964 : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have w699173 : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have w513829 : L.J ≤ L.h := by
    rw [w140411.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ w383021 (show 3 ≤ 30 by norm_num)])
        (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [w140411.top, w140411.h]; field_simp
  have w310890 : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have w936624 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, w140411.ε]; field_simp
  have w663254 : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← w936624, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ w510753, ?_, ?_, by exact_mod_cast w353073⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, w310890⟩,
      ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [w857491 (show 6 < 7 by norm_num), w857491 (show 7 < 8 by norm_num), w857491 (show 8 < 9 by norm_num),
        w857491 (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.w794754 - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [w857491 (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _))
          (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) w794754]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [w857491 (show 1 < 4 by norm_num)]
  · rw [← hm, w023137]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12)
        (mul_nonneg (by linarith) (w553964 (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) w588463)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((w553964 (by linarith)).2.trans (by linarith)) (w553964 (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (w553964 (by linarith)).1
        ((w553964 (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [w857491 (show 0 < 12 by norm_num)]) w308122 (by positivity)
          (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (w857491 (show 18 < 60 by norm_num)) w214124
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.w392597 : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, w993491, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) w699173
    have t := term (i := 60) (w553964 one').1 ((w553964 one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ w383021 (show 6 ≤ 60 by norm_num)]) w308122 (by positivity)
          (by positivity)))
    have hT : L.J ≤ L.top := w513829.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [w857491 (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have w744651 : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.w890138.le
    have a₁ := mul_le_mul_of_nonneg_right w308122 w744651
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [w857491 (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith)
          (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ w383021 (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) w310890) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.w890138.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨w146188.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ w383021 (show 6 ≤ 30 by norm_num)]
  · intro r e w575353 e0 he r₁ r₂
    rw [eK, w140411.κ₁, ← hε] at *
    have w248409 : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) w575353 two_ne_zero).1
        (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ w575353 (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.w963999 (by positivity)) (by positivity)
        _ = _ := by rw [w936624]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [w936624]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [w936624]; ring
    have w194885 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le w383021
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [w857491 (show 5 < 25 by norm_num), one 5])
          (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) w146188.le).trans_eq
          (by rw [w936624]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 :=
        fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (w857491 hij) (sq_nonneg ε))
    have w159277 := w (show 6 < 9 by norm_num)
    have w137783 := w (show 7 < 9 by norm_num)
    have w016780 := w (show 8 < 9 by norm_num)
    have w623009 := w (show 9 < 10 by norm_num)
    have w813550 : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (w857491 (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨w146188, lo, by linarith, by linarith, by linarith⟩

theorem w923898 : w900050 := by
  intro w072617 house point move w081356 w837740 w755921 finish A n L hN 𝒜 _ _ z z' w j u D c ok w938749 u0 hu
      lift Z w024166
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.v129527) = w284285 w 0 := by
    funext b l
    cases b <;> cases l <;> simp [w284285]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, w501155, hD⟩, rep⟩ := lift Z w024166
  obtain ⟨K, un⟩ : ∃ K, w597945.v502187 L K := ⟨_, w543417 hN⟩
  have M := w072617 L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have w441057 : (c : ℝ) ≤ L.U := by exact_mod_cast ok.w361913
  have w837908 := hN.w987722.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have w002935 : L.S.w889322 Z L.π := fun P hP => ((w081356 Z _ L.x w024166).1 L.S ok.w641148 P hP).imp fun E h =>
      ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.w987722.1)⟩
  obtain ⟨N, w606045⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [w606045]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), w606045]
    omega
  have w727026 : ∀ v, ∃ g : w354531, w932892 (w060389 g Z) (v987712 (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((w081356 Z _ L.x w024166).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h =>
        le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.w987722.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [w938749 α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using w727026
  have w497879 : ∀ v : Fin (K + 2), ∃ y', A.v011500 L.ρ (v467792 v * A.D y) y' ∧ dist y' (v467792 v • y) ≤
      2 := fun v => by
    unfold v467792
    split_ifs
    · exact ⟨y, ⟨fin, w501155, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, w305471⟩ := A.w665973 fin w501155.w694196 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, w305471⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj w305471 using w497879
  obtain ⟨C⟩ := L.S.w727006.w482450.w701285 (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [w606045, w606045] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.v481252 _, w352097.w028290 (obj v).2.1 _⟩
  have w830506 : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.w316874 (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, w887932]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.v129527) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have w794695 : v896959.w168457 (u : A.v129527) ≤ L.J := by
    have := (house (0 : A.v129527) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right w441057 un.height.1
  have red := w837740 L.S C u _ (2 * L.J) ne un.range.2.1
      (le_trans (add_le_add (w830506.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2)
        (by linarith [un.w456622.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁)
      (by rw [Nat.cast_succ c]; linarith [un.w456622.1]) fun _ _ h => h
  have w351979 : ∀ P ∈ L.S.W, L.S.w557519 P Z (w284285 w 0) (w685963 j) y (c * L.ε)
      (100 * L.π) → ∀ E,
      w395727 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.w420401 P (g v • y)) (L.S.v749107 (w284285 w (N v)) (w685963 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.w420401 P (g v • p v)) (v467792 v • A.w420401 P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ w024166.1 (off v)
        (w780854 w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← v166225.w817772, show (v467792 v • g v • y : A.M.F) =
          g v • v467792 v • y from (A.tow058570.w527087 _ _ _).symm]
      refine ((v166225.w586893 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact w305471 v⟩
  have frames : ∀ P ∈ L.S.W, w999350 P (w284285 w 0) → ∀ t, w999350 P (w284285 w t) :=
      fun P hP f t => by
    obtain ⟨E, hE⟩ := w002935 P hP
    have := ((point L.S P _ E hP f hE.1).w381272 (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show w025540 (fun _ : Unit => false) (fun _ => true) (fun _ => t) (w284285 w 0) = w284285 w t by
      funext b l; cases b <;> cases l <;> simp [w284285, w025540]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), v467792 v := ⟨_, rfl⟩
  have w568829 : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, w887932]
  have w286316 : ∀ P ∈ L.S.W, L.S.w557519 P Z (w284285 w 0) (w685963 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : v608917 P.1))) ∧
          dist (A.w420401 P (C.v892529 u))
        (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (g v • p v))
                 (w356867 (P.2 u))) ≤ 1 → ∀ E, w395727 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.w420401 P (C.v892529 u)) (k • L.S.v749107 (w284285 w u) (w685963 j) P E) ≤
          k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := w504365 (x := A.w420401 P (C.v892529 u)) (s := (u : A.v129527)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (w351979 P hP h.1 E hE).1 (w351979 P hP h.1 E hE).2 h.2.2.2
      rw [w568829, hk]
      linarith [un.w286316.2.2]
  have height : A.D (C.v892529 u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.w701285 good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.w456622.2.2.2)
          un.w456622.2.2.1)
    obtain ⟨E, w636585⟩ := w002935 P hP
    have hE : w395727 ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨w636585.1, w636585.2.trans (by linarith)⟩
    have hx := hx.trans un.w286316.2.1
    have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.w286316.1.le
    have w483221 := w529149 j L.S
    obtain ⟨w146188, lo, small, G₁, G₂⟩ := un.w464261 (w113447 L.S (w685963 j) 0) _ (Real.sqrt_nonneg _) e0
        (mul_le_mul_of_nonneg_right w441057 un.w286316.1.le)
      w483221.1 (w483221.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.w963999)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (w685963 j)
        (w685963 j)).2
    have w043798 : ∀ (a : w354531) (x : A.M.F), w225675 (a • x) = w225675 x := fun a x =>
      (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1
          (by rw [← w206583, ← w206583]; exact A.tow058570.w808764 a x x)
    have w575353 := (half_pos w146188).trans_le lo
    have low := w909724 hP hE.1 h.1 inj unit (w351979 P hP h E hE).1
        (w351979 P hP h E hE).2 hx w755921 w575353 small
      (fun v => (v166225.w466093 P _).trans (w043798 _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have w118672 : w225675 (A.w420401 P (C.v892529 u)).w219048 = w225675 (C.v892529 u).w219048 := by
      rw [w560912.w219048, v166225.w194888, ← v166225.w997375, v166225.w466093, w560912.w219048]
    have up : w225675 (C.v892529 u).w219048 ≤ k * (w113447 L.S (w685963 j) 0 + (c * L.ε + L.ε / 2)) := by
      have w881442 : w225675 (A.w420401 P (C.v892529 u)) ≤ _ + w903466.w225675
          (k • L.S.v749107 (w284285 w u) (w685963 j) P E) :=
        dist_triangle (A.w420401 P (C.v892529 u)) (k • L.S.v749107 (w284285 w u) (w685963 j) P E) 0
      rw [v166225.w466093, w889675, (hr u).1] at w881442
      linarith [w560912.w257955 hm (C.v892529 u), w286316 P hP ⟨h, inj, unit, hx⟩ E hE]
    have w007073 : ∑ v, w225675 (g v • p v).w219048 ≤ (2 + K / 2) * w225675 y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (v467792 v : ℝ) * w225675 y + 2) fun v _ =>
          ?_).trans_eq ?_
      · have w881442 : w225675 (p v) ≤ _ + w903466.w225675 (v467792 v • y) := dist_triangle (p v) (v467792 v • y) 0
        rw [w889675] at w881442
        linarith [w560912.w257955 hm (g v • p v), w043798 (g v) (p v), w305471 v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, w887932]
        simp
        ring
    rw [w118672] at low
    have w450000 := L.S.w963999
    have w464261 := w965740 (S := ∑ v, w225675 (g v • p v).w219048) (w603083 _) k.coe_nonneg
        (by linarith [un.w286316.1]) w146188 lo up
      (by linarith [mul_le_mul_of_nonneg_right w007073 w575353.le]) (by positivity) G₁ G₂
    have law := L.S.w727006.w482450.w464261 C u u0 neg
    have := mul_le_mul_of_nonneg_left w464261 (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [w568829] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', w177215⟩ := finish L hN Z Z id (w284285 w u) (w284285 w u) (w685963 j)
      (C.v892529 u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, w568829]; positivity) (L.S.w727006.w482450.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [v501792.v749107, (L.S.cont P hP).w515110.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact w286316 P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.w286316.2.1⟩ E hE⟩) w002935 w024166.1
    (le_trans (show v780494 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [w080701.v780494]) w837908.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at w177215

end w439130.w906888.w682013.v992012
