module
public import P.M89084

@[expose] public section

namespace w439130.v648205.w308999

theorem w697995 {n : ℕ} (hn : Odd n) {x : ℤ} (hx : |x| ≤ 1) : x ^ n = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have w143865 : n ≠ 0 := hn.pos.ne'
  interval_cases x
  · exact hn.neg_one_pow
  · exact zero_pow w143865
  · exact one_pow n

theorem w180286 {n : ℕ} (hn : 2 ≤ n) {x y : ℤ} (h : x ^ n = 3 * y ^ n) :
    y = 0 := by
  by_contra hy
  have hN : x.natAbs ^ n = 3 * y.natAbs ^ n := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs h
  have hy' : y.natAbs ^ n ≠ 0 := pow_ne_zero n (Int.natAbs_ne_zero.2 hy)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have w573381 := congrArg (padicValNat 3) hN
  rw [padicValNat.pow, padicValNat.mul (show (3 : ℕ) ≠ 0 by norm_num) hy', padicValNat.pow,
    padicValNat_self] at w573381
  have h1 := congrArg (· % n) w573381
  simp only [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show 1 < n by omega)] at h1
  omega

theorem w915860 (y : Fin 3 → ℤ) (hs : ∑ i, y i = 0) (hy : ∀ i, y i ≠ 0) :
    ∀ I : Finset (Fin 3), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, y i ≠ 0 := by
  intro I hI hU
  rw [Fin.sum_univ_three] at hs
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have key : ∑ i ∈ I, y i = ∑ i, if i ∈ I then y i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [key, Fin.sum_univ_three]
  by_cases a0 : (0 : Fin 3) ∈ I <;> by_cases a1 : (1 : Fin 3) ∈ I <;>
    by_cases a2 : (2 : Fin 3) ∈ I <;> simp only [a0, a1, a2, ↓reduceIte] <;>
    first
    | omega
    | (exfalso; obtain ⟨x, hx⟩ := hI; fin_cases x <;> simp_all; done)
    | (refine absurd (Finset.eq_univ_of_forall ?_) hU; intro x; fin_cases x <;> simp_all; done)

theorem w372530 (y : Fin 4 → ℤ) (hs : ∑ i, y i = 0) (hy : ∀ i, y i ≠ 0)
    (w254759 : y 0 + y 1 ≠ 0) (w574193 : y 0 + y 2 ≠ 0) (w214862 : y 0 + y 3 ≠ 0) :
    ∀ I : Finset (Fin 4), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, y i ≠ 0 := by
  intro I hI hU
  rw [Fin.sum_univ_four] at hs
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  have key : ∑ i ∈ I, y i = ∑ i, if i ∈ I then y i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [key, Fin.sum_univ_four]
  by_cases a0 : (0 : Fin 4) ∈ I <;> by_cases a1 : (1 : Fin 4) ∈ I <;>
    by_cases a2 : (2 : Fin 4) ∈ I <;> by_cases a3 : (3 : Fin 4) ∈ I <;>
    simp only [a0, a1, a2, a3, ↓reduceIte] <;>
    first
    | omega
    | (exfalso; obtain ⟨x, hx⟩ := hI; fin_cases x <;> simp_all; done)
    | (refine absurd (Finset.eq_univ_of_forall ?_) hU; intro x; fin_cases x <;> simp_all; done)

theorem w690467 {A n r : ℕ} (hT : w487288 A) (hn : 24 + 2 * A < n) (hr : r = 3 ∨ r = 4)
    (z s : Fin r → ℤ) (hs : ∀ i, s i ∣ 3) (hs0 : ∀ i, s i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hsum : ∑ i, s i * z i ^ n = 0)
    (w867565 : ∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, s i * z i ^ n ≠ 0)
    (hH : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ z i) → False) : ∀ i, |z i| ≤ 1 := by
  have w807921 : r ≤ 4 := by omega
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hG : Finset.univ.gcd (fun i => z i ^ n) = 1 := by
    obtain ⟨G, w281082⟩ : ∃ G, G = Finset.univ.gcd (fun i => z i ^ n) := ⟨_, rfl⟩
    rw [← w281082]
    have w875819 : normalize G = G := by rw [w281082]; exact Finset.normalize_gcd
    have w736210 : 0 ≤ G := Int.nonneg_of_normalize_eq_self w875819
    by_contra w713276
    have w417284 : G.natAbs ≠ 1 := by
      intro h1
      apply w713276
      have h2 := Int.natAbs_of_nonneg w736210
      rw [h1] at h2
      exact_mod_cast h2.symm
    obtain ⟨p, hp, w139292⟩ := Nat.exists_prime_and_dvd w417284
    refine hH p hp fun i => ?_
    have h3 : G ∣ z i ^ n := by rw [w281082]; exact Finset.gcd_dvd (Finset.mem_univ i)
    exact (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow ((Int.natCast_dvd.2 w139292).trans h3)
  obtain ⟨g, w799495⟩ : ∃ g, g = Finset.univ.gcd (fun i => s i * z i ^ n) := ⟨_, rfl⟩
  have hg3 : g ∣ 3 := by
    have h3 : Finset.univ.gcd (fun i => 3 * z i ^ n) = 3 := by
      rw [Finset.gcd_mul_left, hG, mul_one, Int.normalize_of_nonneg (by norm_num)]
    rw [← h3, w799495]
    exact Finset.dvd_gcd fun i _ =>
      (Finset.gcd_dvd (Finset.mem_univ i)).trans (mul_dvd_mul_right (hs i) _)
  have hgn : normalize g = g := by rw [w799495]; exact Finset.normalize_gcd
  have hdvd : ∀ i, g ∣ s i * z i ^ n := fun i => by
    rw [w799495]; exact Finset.gcd_dvd (Finset.mem_univ i)
  have hy0 : ∀ i, s i * z i ^ n ≠ 0 := fun i => mul_ne_zero (hs0 i) (pow_ne_zero _ (hz i))
  have hg0 : g ≠ 0 := by
    intro h
    have h1 := hdvd ⟨0, by omega⟩
    rw [h, zero_dvd_iff] at h1
    exact hy0 _ h1
  have w453817 : 0 < g := lt_of_le_of_ne (Int.nonneg_of_normalize_eq_self hgn) (Ne.symm hg0)
  have w974577 : g ≤ 3 := Int.le_of_dvd (by norm_num) hg3
  obtain ⟨x, w099048⟩ : ∃ x : Fin r → ℤ, x = fun i => s i * z i ^ n / g := ⟨_, rfl⟩
  have hyx : ∀ i, s i * z i ^ n = g * x i := fun i => by
    rw [w099048]; exact (Int.mul_ediv_cancel' (hdvd i)).symm
  have w691744 : ∑ i, x i = 0 := by
    have h1 : g * ∑ i, x i = 0 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun i _ => (hyx i).symm).trans hsum
    exact (mul_eq_zero.1 h1).resolve_left hg0
  have w474171 : ∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0 := by
    intro I hI hU h0
    apply w867565 I hI hU
    have h1 : g * ∑ i ∈ I, x i = ∑ i ∈ I, s i * z i ^ n := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (hyx i).symm
    rw [← h1, h0, mul_zero]
  have hxg : Finset.univ.gcd x = 1 := by
    have h1 : Finset.univ.gcd (fun i => g * x i) = normalize g * Finset.univ.gcd x :=
      Finset.gcd_mul_left
    have h2 : Finset.univ.gcd (fun i => g * x i) = g := by
      exact (Finset.gcd_congr rfl fun i _ => (hyx i).symm).trans w799495.symm
    rw [h2, hgn] at h1
    exact mul_left_cancel₀ hg0 (h1.symm.trans (mul_one g).symm)
  obtain ⟨i0, w802658⟩ := Finite.exists_max fun i => |z i|
  intro i
  refine (w802658 i).trans ?_
  by_contra hM
  push_neg at hM
  have w521269 : (2 : ℤ) ≤ |z i0| := by linarith [Int.add_one_le_of_lt hM]
  obtain ⟨M, w357003⟩ : ∃ M : ℝ, M = |(z i0 : ℝ)| := ⟨_, rfl⟩
  have hM2 : (2 : ℝ) ≤ M := by rw [w357003, ← Int.cast_abs]; exact_mod_cast w521269
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have w926280 : ∀ j, |(z j : ℝ)| ≤ M := fun j => by
    rw [w357003, ← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast w802658 j
  have hTi := hT r x hr w691744 w474171 hxg i0
  have hP0 : (3 * ∏ j, z j) ≠ 0 :=
    mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.2 fun j _ => hz j)
  have hsub : (∏ j, x j).natAbs.primeFactors ⊆ (3 * ∏ j, z j).natAbs.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    obtain ⟨hpp, w237598, -⟩ := hp
    refine ⟨hpp, ?_, Int.natAbs_ne_zero.2 hP0⟩
    have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hpp
    have h1 : (p : ℤ) ∣ ∏ j, s j * z j ^ n :=
      (Int.natCast_dvd.2 w237598).trans
        (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => ⟨g, by rw [hyx j]; ring⟩)
    obtain ⟨j, -, hj⟩ := w903077.exists_mem_finset_dvd h1
    apply Int.natCast_dvd.1
    rcases w903077.dvd_or_dvd hj with h | h
    · exact (h.trans (hs j)).mul_right _
    · exact ((w903077.dvd_of_dvd_pow h).trans (Finset.dvd_prod_of_mem z (Finset.mem_univ j))).mul_left _
  have w003307 : ∏ p ∈ (∏ j, x j).natAbs.primeFactors, p ≤ (3 * ∏ j, z j).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hP0)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))
  have hρ : ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) ≤ 3 * M ^ 4 := by
    calc ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)
        = ((∏ p ∈ (∏ j, x j).natAbs.primeFactors, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (((3 * ∏ j, z j).natAbs : ℕ) : ℝ) := by exact_mod_cast w003307
      _ = 3 * ∏ j, |(z j : ℝ)| := by
          rw [Nat.cast_natAbs]; push_cast; rw [abs_mul, Finset.abs_prod]; norm_num
      _ ≤ 3 * ∏ _j : Fin r, M := by
          gcongr with j
          exact w926280 j
      _ = 3 * M ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ 3 * M ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 w807921) (by norm_num)
  have w800715 : M ^ n ≤ 3 * |(x i0 : ℝ)| := by
    have e : (s i0 : ℝ) * (z i0 : ℝ) ^ n = (g : ℝ) * (x i0 : ℝ) := by exact_mod_cast hyx i0
    have e' : |(s i0 : ℝ)| * M ^ n = (g : ℝ) * |(x i0 : ℝ)| := by
      rw [w357003, ← abs_pow, ← abs_mul, e, abs_mul,
        abs_of_pos (by exact_mod_cast w453817 : (0 : ℝ) < g)]
    have hs1 : (1 : ℝ) ≤ |(s i0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (hs0 i0)
    have w101098 : (g : ℝ) ≤ 3 := by exact_mod_cast w974577
    have w509288 : 0 ≤ M ^ n := by positivity
    calc M ^ n = 1 * M ^ n := (one_mul _).symm
      _ ≤ |(s i0 : ℝ)| * M ^ n := mul_le_mul_of_nonneg_right hs1 w509288
      _ = g * |(x i0 : ℝ)| := e'
      _ ≤ 3 * |(x i0 : ℝ)| := mul_le_mul_of_nonneg_right w101098 (abs_nonneg _)
  have hE : Real.exp (A : ℝ) ≤ 4 ^ A := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) A
  have w974735 : M ^ n ≤ 243 * (4 ^ A * M ^ 16) := by
    have h1 : |(x i0 : ℝ)| ≤ Real.exp A * (3 * M ^ 4) ^ 4 :=
      hTi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ 4)
        (Real.exp_pos _).le)
    have h2 : Real.exp A * M ^ 16 ≤ 4 ^ A * M ^ 16 := mul_le_mul_of_nonneg_right hE (by positivity)
    calc M ^ n ≤ 3 * (Real.exp A * (3 * M ^ 4) ^ 4) := w800715.trans (by linarith)
      _ = 243 * (Real.exp A * M ^ 16) := by ring
      _ ≤ 243 * (4 ^ A * M ^ 16) := by linarith
  have w744491 : 512 * (4 ^ A * M ^ 16) ≤ M ^ n := by
    have h1 : (2 : ℝ) ^ (9 + 2 * A) ≤ M ^ (n - 16) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) hM2 _)
    have h2 : (2 : ℝ) ^ (9 + 2 * A) = 512 * 4 ^ A := by rw [pow_add, pow_mul]; norm_num
    calc 512 * (4 ^ A * M ^ 16) = 2 ^ (9 + 2 * A) * M ^ 16 := by rw [h2]; ring
      _ ≤ M ^ (n - 16) * M ^ 16 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M ^ n := pow_sub_mul_pow M (by omega)
  have hK : 0 < 4 ^ A * M ^ 16 := by positivity
  linarith

theorem w132494 {A n : ℕ} (hT : w487288 A) (hn : 24 + 2 * A < n) (z s : Fin 3 → ℤ)
    (hs : ∀ i, s i ∣ 3) (hs0 : ∀ i, s i ≠ 0) (hz : ∀ i, z i ≠ 0) (hsum : ∑ i, s i * z i ^ n = 0)
    (hH : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ z i) → False) : ∀ i, |z i| ≤ 1 :=
  w690467 hT hn (Or.inl rfl) z s hs hs0 hz hsum
    (w915860 _ hsum fun i => mul_ne_zero (hs0 i) (pow_ne_zero _ (hz i))) hH

theorem w450191 {A n : ℕ} (hT : w487288 A) (hn : 24 + 2 * A < n) (hodd : Odd n)
    {a b c e : ℤ} (h : a ^ n + 3 * b ^ n = c ^ n + 3 * e ^ n)
    (hH : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → (p : ℤ) ∣ c → (p : ℤ) ∣ e → False) :
    a = c ∧ b = e := by
  have hinj : Function.Injective fun t : ℤ => t ^ n := hodd.strictMono_pow.injective
  have hn2 : 2 ≤ n := by omega
  have w143865 : n ≠ 0 := by omega
  have z0 : (0 : ℤ) ^ n = 0 := zero_pow w143865
  by_cases hac : a = c
  · subst hac
    exact ⟨rfl, hinj (by linarith : b ^ n = e ^ n)⟩
  by_cases hbe : b = e
  · subst hbe
    exact absurd (hinj (by linarith : a ^ n = c ^ n)) hac
  have w910096 : a ^ n ≠ c ^ n := fun h' => hac (hinj h')
  have w248954 : a ^ n + 3 * b ^ n ≠ 0 := by
    intro h0
    have hb : b = 0 := neg_eq_zero.1
      (w180286 (x := a) hn2 (by rw [hodd.neg_pow]; linarith))
    have he : e = 0 := neg_eq_zero.1
      (w180286 (x := c) hn2 (by rw [hodd.neg_pow]; linarith))
    subst hb he
    exact hac (((pow_eq_zero_iff w143865).1 (by linarith)).trans ((pow_eq_zero_iff w143865).1 (by linarith)).symm)
  have w061671 : a ^ n ≠ 3 * e ^ n := by
    intro h0
    have he : e = 0 := w180286 hn2 h0
    have hb : b = 0 := w180286 (x := c) hn2 (by subst he; linarith)
    subst hb he
    exact hac (((pow_eq_zero_iff w143865).1 (by linarith)).trans ((pow_eq_zero_iff w143865).1 (by linarith)).symm)
  have w700477 : |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧ |e| ≤ 1 := by
    by_cases ha0 : a = 0
    · subst ha0
      have w055743 : b ≠ 0 := by rintro rfl; exact w248954 (by linarith)
      have hc0 : c ≠ 0 := by rintro rfl; exact hac rfl
      have he0 : e ≠ 0 := by rintro rfl; exact w061671 (by linarith)
      have hL := w132494 hT hn ![b, c, e] ![3, -1, -3]
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp [w055743, hc0, he0])
        (by simp [Fin.sum_univ_three]; linarith)
        (fun p hp hd => hH p hp (dvd_zero _) (by simpa using hd 0) (by simpa using hd 1)
          (by simpa using hd 2))
      exact ⟨by simp, by simpa using hL 0, by simpa using hL 1, by simpa using hL 2⟩
    by_cases w055743 : b = 0
    · subst w055743
      have hc0 : c ≠ 0 := by rintro rfl; exact w061671 (by linarith)
      have he0 : e ≠ 0 := by rintro rfl; exact hbe rfl
      have hL := w132494 hT hn ![a, c, e] ![1, -1, -3]
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp [ha0, hc0, he0])
        (by simp [Fin.sum_univ_three]; linarith)
        (fun p hp hd => hH p hp (by simpa using hd 0) (dvd_zero _) (by simpa using hd 1)
          (by simpa using hd 2))
      exact ⟨by simpa using hL 0, by simp, by simpa using hL 1, by simpa using hL 2⟩
    by_cases hc0 : c = 0
    · subst hc0
      have he0 : e ≠ 0 := by rintro rfl; exact w248954 (by linarith)
      have hL := w132494 hT hn ![a, b, e] ![1, 3, -3]
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp [ha0, w055743, he0])
        (by simp [Fin.sum_univ_three]; linarith)
        (fun p hp hd => hH p hp (by simpa using hd 0) (by simpa using hd 1) (dvd_zero _)
          (by simpa using hd 2))
      exact ⟨by simpa using hL 0, by simpa using hL 1, by simp, by simpa using hL 2⟩
    by_cases he0 : e = 0
    · subst he0
      have hL := w132494 hT hn ![a, b, c] ![1, 3, -1]
        (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp [ha0, w055743, hc0])
        (by simp [Fin.sum_univ_three]; linarith)
        (fun p hp hd => hH p hp (by simpa using hd 0) (by simpa using hd 1) (by simpa using hd 2)
          (dvd_zero _))
      exact ⟨by simpa using hL 0, by simpa using hL 1, by simpa using hL 2, by simp⟩
    have hsum : ∑ i, (![1, 3, -1, -3] : Fin 4 → ℤ) i * (![a, b, c, e] : Fin 4 → ℤ) i ^ n = 0 := by
      simp [Fin.sum_univ_four]; linarith
    have hL := w690467 hT hn (Or.inr rfl) ![a, b, c, e] ![1, 3, -1, -3]
      (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> simp [ha0, w055743, hc0, he0]) hsum
      (w372530 _ hsum (fun i => by fin_cases i <;> simp [ha0, w055743, hc0, he0, w143865])
        (by simp; intro h'; exact w248954 (by linarith))
        (by simp; intro h'; exact w910096 (by linarith))
        (by simp; intro h'; exact w061671 (by linarith)))
      (fun p hp hd => hH p hp (by simpa using hd 0) (by simpa using hd 1) (by simpa using hd 2)
        (by simpa using hd 3))
    exact ⟨by simpa using hL 0, by simpa using hL 1, by simpa using hL 2, by simpa using hL 3⟩
  obtain ⟨h1, h2, h3, h4⟩ := w700477
  rw [w697995 hodd h1, w697995 hodd h2,
    w697995 hodd h3, w697995 hodd h4] at h
  obtain ⟨h1l, w794512⟩ := abs_le.1 h1
  obtain ⟨w144314, w619063⟩ := abs_le.1 h3
  exact absurd (by omega) hac

theorem w372016 {A n : ℕ} (hT : w487288 A) (hn : 24 + 2 * A < n)
    (hodd : Odd n) {a b c e : ℤ} (h : a ^ n + 3 * b ^ n = c ^ n + 3 * e ^ n) : a = c ∧ b = e := by
  by_cases w264725 : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := w264725
    exact ⟨rfl, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Finset.univ.gcd (![a, b, c, e] : Fin 4 → ℤ) := ⟨_, rfl⟩
  obtain ⟨w, hw, hw1⟩ :=
    Finset.extract_gcd (s := Finset.univ) (![a, b, c, e] : Fin 4 → ℤ) Finset.univ_nonempty
  rw [← hG] at hw
  have ha : a = G * w 0 := by simpa using hw 0 (Finset.mem_univ _)
  have hb : b = G * w 1 := by simpa using hw 1 (Finset.mem_univ _)
  have hc : c = G * w 2 := by simpa using hw 2 (Finset.mem_univ _)
  have he : e = G * w 3 := by simpa using hw 3 (Finset.mem_univ _)
  have w736210 : G ≠ 0 := by
    rintro rfl
    exact w264725 ⟨by simpa using ha, by simpa using hb, by simpa using hc, by simpa using he⟩
  rw [ha, hb, hc, he] at h
  have hw' : w 0 ^ n + 3 * w 1 ^ n = w 2 ^ n + 3 * w 3 ^ n :=
    mul_left_cancel₀ (pow_ne_zero n w736210) (by linear_combination h)
  have hH : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ w 0 → (p : ℤ) ∣ w 1 → (p : ℤ) ∣ w 2 →
      (p : ℤ) ∣ w 3 → False := by
    intro p hp h0 h1 h2 h3
    have hd : (p : ℤ) ∣ Finset.univ.gcd w := Finset.dvd_gcd fun i _ => by
      fin_cases i
      exacts [h0, h1, h2, h3]
    rw [hw1] at hd
    have w860464 : p ∣ 1 := by exact_mod_cast hd
    exact hp.not_dvd_one w860464
  obtain ⟨w574193, h13⟩ := w450191 hT hn hodd hw' hH
  exact ⟨by rw [ha, hc, w574193], by rw [hb, he, h13]⟩

theorem w242572 (q : ℚ) {m : ℤ} (h : (q.den : ℤ) ∣ m) : ∃ k : ℤ, (k : ℚ) = q * m := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨q.num * t, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

theorem w462419 : w349447 := by
  intro A hT n hodd hn ⟨u, v⟩ ⟨u', v'⟩ hzw
  simp only at hzw
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (u.den : ℤ) * v.den * u'.den * v'.den := ⟨_, rfl⟩
  have hD0 : (D : ℚ) ≠ 0 := by simp [hD, Rat.den_nz]
  obtain ⟨a, ha⟩ := w242572 u (m := D)
    (by rw [hD]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  obtain ⟨b, hb⟩ := w242572 v (m := D)
    (by rw [hD]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  obtain ⟨c, hc⟩ := w242572 u' (m := D)
    (by rw [hD]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨e, he⟩ := w242572 v' (m := D) (by rw [hD]; exact dvd_mul_left _ _)
  have hint : a ^ n + 3 * b ^ n = c ^ n + 3 * e ^ n := by
    have h1 : (a : ℚ) ^ n + 3 * (b : ℚ) ^ n = (c : ℚ) ^ n + 3 * (e : ℚ) ^ n := by
      rw [ha, hb, hc, he]
      linear_combination (D : ℚ) ^ n * hzw
    exact_mod_cast h1
  obtain ⟨hac, hbe⟩ := w372016 hT hn hodd hint
  have h1 : u * D = u' * D := by rw [← ha, ← hc, hac]
  have h2 : v * D = v' * D := by rw [← hb, ← he, hbe]
  exact Prod.ext (mul_right_cancel₀ hD0 h1) (mul_right_cancel₀ hD0 h2)

end w439130.v648205.w308999
