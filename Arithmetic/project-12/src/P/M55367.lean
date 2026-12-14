import P.M03032

noncomputable section

namespace w439130.w559789.w451509

open w439130.w469703 w439130.w057554
open Classical MvPolynomial IntermediateField NumberField Height Module

namespace w203735

lemma w216470 (a : ℤ) : (a % 2 = 0 ∧ a ^ 2 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 2 % 4 = 1) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · left
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [this]; omega
  · right
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [this]; omega

lemma w968440 (a : ℤ) (h : a % 2 = 1) : ∃ t, a ^ 2 = 8 * t + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
  exact ⟨t, by rw [hk]; linear_combination 4 * ht⟩

lemma w270659 (a : ℤ) (h : a % 2 = 1) : IsCoprime a 2 :=
  ⟨1, -(a / 2), by omega⟩

lemma w086176 {a b : ℤ} (h : IsCoprime a b) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    False := by
  have := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hb)
  rcases Int.isUnit_iff.mp this with h2 | h2 <;> norm_num at h2

lemma w704132 {a b c : ℤ} (h : IsCoprime a b) (hab : a * b = c ^ 2) (ha : 0 < a) :
    ∃ a0, a = a0 ^ 2 := by
  obtain ⟨a0, h0 | h0⟩ := Int.sq_of_isCoprime h hab
  · exact ⟨a0, h0⟩
  · nlinarith [sq_nonneg a0]

lemma w178598 {e M Y : ℤ} (he : e ≠ 0) (h : e ^ 2 * M = Y ^ 2) : ∃ t, M = t ^ 2 := by
  have hd : e ^ 2 ∣ Y ^ 2 := ⟨M, h.symm⟩
  obtain ⟨t, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd
  refine ⟨t, ?_⟩
  have : e ^ 2 * (M - t ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) he
  · linarith

lemma reduce (m n k : ℤ) (hmn : IsCoprime m n) (hn : n ≠ 0) (hpos : 0 < m ^ 2 - n ^ 2)
    (hk : (m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) = k ^ 2) :
    ∃ x y d z : ℤ, IsCoprime x y ∧ y ≠ 0 ∧ y % 2 = 0 ∧ x ^ 2 ≤ m ^ 2 ∧
      x ^ 2 - y ^ 2 = d ^ 2 ∧ x ^ 2 + 7 * y ^ 2 = z ^ 2 := by
  have w440759 : IsCoprime (m ^ 2) n := hmn.pow_left
  have w575152 : 0 ≤ n ^ 2 := sq_nonneg n
  by_cases hodd : m % 2 = 1 ∧ n % 2 = 1
  · obtain ⟨t1, w038255⟩ := w968440 m hodd.1
    obtain ⟨t2, w342257⟩ := w968440 n hodd.2
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = t1 - t2 := ⟨_, rfl⟩
    have w376869 : m ^ 2 - n ^ 2 = 8 * κ := by rw [hκ]; linarith
    have w820765 : m ^ 2 + 7 * n ^ 2 = 8 * (κ + n ^ 2) := by linarith
    have w498617 : 0 < κ := by linarith
    have w053627 : (8 : ℤ) ^ 2 ∣ k ^ 2 := ⟨κ * (κ + n ^ 2), by rw [← hk, w376869, w820765]; ring⟩
    obtain ⟨k', rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp w053627
    have w728137 : κ * (κ + n ^ 2) = k' ^ 2 := by
      have w008945 : (64 : ℤ) * (κ * (κ + n ^ 2)) = 64 * k' ^ 2 := by
        rw [w376869, w820765] at hk; linear_combination hk
      exact mul_left_cancel₀ (by norm_num) w008945
    have hcop : IsCoprime κ (κ + n ^ 2) := by
      have h1 : IsCoprime (8 * κ) n := by
        have := w440759.add_mul_left_left (-n)
        rwa [show m ^ 2 + n * -n = 8 * κ by linarith] at this
      have h2 : IsCoprime κ n := h1.of_isCoprime_of_dvd_left (dvd_mul_left κ 8)
      have h3 : IsCoprime κ (n ^ 2) := h2.pow_right
      have := h3.add_mul_right_right 1
      rwa [show n ^ 2 + 1 * κ = κ + n ^ 2 by ring] at this
    obtain ⟨a0, ha0⟩ := w704132 hcop w728137 w498617
    obtain ⟨w277002, w055743⟩ := w704132 hcop.symm (by rw [mul_comm]; exact w728137) (by positivity)
    refine ⟨w277002, a0, n, m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : IsCoprime (a0 ^ 2) (w277002 ^ 2) := by rw [← ha0, ← w055743]; exact hcop
      exact ((this.of_isCoprime_of_dvd_left (dvd_pow_self a0 two_ne_zero)).of_isCoprime_of_dvd_right
        (dvd_pow_self w277002 two_ne_zero)).symm
    · rintro rfl; simp at ha0; linarith
    · have := w216470 a0; have := w216470 w277002; have := w216470 n
      omega
    · linarith
    · linarith
    · linarith
  · have hX : (m ^ 2 - n ^ 2) % 2 = 1 := by
      have := w216470 m; have := w216470 n
      have w713276 : ¬ (m % 2 = 0 ∧ n % 2 = 0) := fun h => w086176 hmn h.1 h.2
      omega
    have hc : IsCoprime (m ^ 2 - n ^ 2) (m ^ 2 + 7 * n ^ 2) := by
      have c1 : IsCoprime (m ^ 2 - n ^ 2) n := by
        have := w440759.add_mul_left_left (-n)
        rwa [show m ^ 2 + n * -n = m ^ 2 - n ^ 2 by ring] at this
      have c2 : IsCoprime (m ^ 2 - n ^ 2) (2 ^ 3) := (w270659 _ hX).pow_right
      have w915672 : IsCoprime (m ^ 2 - n ^ 2) (2 ^ 3 * n ^ 2) := c2.mul_right c1.pow_right
      have := w915672.add_mul_right_right 1
      rwa [show 2 ^ 3 * n ^ 2 + 1 * (m ^ 2 - n ^ 2) = m ^ 2 + 7 * n ^ 2 by ring] at this
    obtain ⟨d0, w579870⟩ := w704132 hc hk hpos
    obtain ⟨z0, w333658⟩ := w704132 hc.symm (by rw [mul_comm]; exact hk) (by positivity)
    refine ⟨m, n, d0, z0, hmn, hn, ?_, le_refl _, w579870, w333658⟩
    have := w216470 m; have := w216470 n; have := w216470 d0
    omega


lemma w921599 {X y Z : ℤ} (w178158 : IsCoprime X y) (w512847 : Z ^ 2 = X ^ 2 + 7 * y ^ 2) :
    IsCoprime X Z := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpX w903077
  have hX : (p : ℤ) ∣ X := Int.natCast_dvd.mpr hpX
  have hZ' : (p : ℤ) ∣ Z := Int.natCast_dvd.mpr w903077
  have hunit : ∀ w : ℤ, (p : ℤ) ∣ w → IsCoprime X w → False := by
    intro w hw hc
    have := hc.isUnit_of_dvd' hX hw
    rw [Int.isUnit_iff] at this
    rcases this with h | h
    · have : p = 1 := by exact_mod_cast h
      exact hp.one_lt.ne' this
    · have : (0 : ℤ) ≤ p := by positivity
      omega
  have h7 : (p : ℤ) ∣ 7 * y ^ 2 := by
    have : 7 * y ^ 2 = Z * Z - X * X := by linear_combination -w512847
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left hZ' _) (dvd_mul_of_dvd_left hX _)
  rcases Int.Prime.dvd_mul hp h7 with h | h
  · have w122007 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp (by simpa using h)
    subst w122007
    obtain ⟨X', rfl⟩ := hX
    obtain ⟨Z', rfl⟩ := hZ'
    have hy2 : ((7 : ℕ) : ℤ) ∣ y ^ 2 := ⟨Z' ^ 2 - X' ^ 2, by
      push_cast at w512847 ⊢
      have h' : 7 * (y ^ 2 - 7 * (Z' ^ 2 - X' ^ 2)) = 0 := by linear_combination -w512847
      omega⟩
    exact hunit y (Int.Prime.dvd_pow' hp hy2) w178158
  · have hy : (p : ℤ) ∣ y := Int.Prime.dvd_pow' hp (Int.natCast_dvd.mpr h)
    exact hunit y hy w178158

theorem w691511 (N : ℕ) : ∀ m n k : ℤ, m.natAbs = N → IsCoprime m n → n ≠ 0 →
    (m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) = k ^ 2 → m ^ 2 = n ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m n k hN hmn hn hk
  by_contra w713276
  have hpos : 0 < m ^ 2 - n ^ 2 := by
    rcases lt_or_gt_of_ne w713276 with h | h
    · exfalso
      have h7 : 0 < m ^ 2 + 7 * n ^ 2 := by positivity
      nlinarith [sq_nonneg k]
    · linarith
  obtain ⟨x, y, d, z, hxy, hy0, w556797, hxm, hd, hz⟩ := reduce m n k hmn hn hpos hk
  obtain ⟨X, w836095⟩ : ∃ X, X = |x| := ⟨_, rfl⟩
  have hX2 : X ^ 2 = x ^ 2 := by rw [w836095]; exact sq_abs x
  have w178158 : IsCoprime X y := by
    rcases abs_choice x with h | h <;> rw [w836095, h]
    exacts [hxy, hxy.neg_left]
  have w697250 : X % 2 = 1 := by
    by_contra h
    exact w086176 w178158 (by omega) w556797
  have w966046 : 0 < X := by
    have : 0 ≤ X := by rw [w836095]; exact abs_nonneg x
    omega
  have hdy : IsCoprime d y := by
    have h1 : IsCoprime (X ^ 2) y := w178158.pow_left
    rw [show X ^ 2 = d ^ 2 + y * y by linear_combination hX2 + hd] at h1
    exact (h1.of_add_mul_left_left).of_isCoprime_of_dvd_left (dvd_pow_self d two_ne_zero)
  have w287889 : d % 2 = 1 := by
    have := w216470 d; have := w216470 X; have := w216470 y
    have : d ^ 2 + y ^ 2 = X ^ 2 := by linear_combination -hX2 - hd
    omega
  have w167635 : PythagoreanTriple d y X := by
    unfold PythagoreanTriple; linear_combination -hX2 - hd
  obtain ⟨g, h, w375690, hyg, w393345, hgh, w484628, -⟩ := PythagoreanTriple.coprime_classification' w167635
    (Int.isCoprime_iff_gcd_eq_one.mp hdy) w287889 w966046
  have hg0 : g ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have w767044 : h ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have w284504 : X % 4 = 1 := by
    have := w216470 g; have := w216470 h
    omega
  obtain ⟨Z, w508491⟩ : ∃ Z, Z = |z| := ⟨_, rfl⟩
  have hZ2 : Z ^ 2 = X ^ 2 + 7 * y ^ 2 := by
    rw [w508491, sq_abs]; linear_combination -hz - hX2
  have w679258 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy0))
  have w019127 : 0 ≤ Z := by rw [w508491]; exact abs_nonneg z
  have w437781 : X < Z := by nlinarith
  have w582951 : Z % 2 = 1 := by
    have := w216470 Z; have := w216470 X; have := w216470 y
    omega
  obtain ⟨P, hP⟩ : ∃ P, Z - X = 2 * P := ⟨(Z - X) / 2, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Z + X = 2 * Q := ⟨(Z + X) / 2, by omega⟩
  have hXe : X = Q - P := by linarith
  have w886162 : Z = P + Q := by linarith
  have hP0 : 0 < P := by linarith
  have w307765 : 0 < Q := by linarith
  have hPQ : P * Q = 7 * (g * h) ^ 2 := by
    have h4 : 4 * (P * Q) = 4 * (7 * (g * h) ^ 2) := by
      have h' := hZ2
      rw [hXe, w886162, hyg] at h'; linear_combination h'
    exact mul_left_cancel₀ (by norm_num) h4
  have w295631 : IsCoprime P Q := by
    obtain ⟨a, b, hab⟩ := w921599 w178158 hZ2
    exact ⟨b - a, a + b, by rw [hXe, w886162] at hab; linear_combination hab⟩
  have h7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hsplit : ∃ i j : ℤ, X = i ^ 2 - 7 * j ^ 2 ∧ i * j = g * h ∧ IsCoprime i j ∧ i ≠ 0 := by
    rcases h7.dvd_or_dvd ⟨(g * h) ^ 2, hPQ⟩ with ⟨P', rfl⟩ | ⟨Q', rfl⟩
    · have h1 : P' * Q = (g * h) ^ 2 := by
        have : 7 * (P' * Q) = 7 * (g * h) ^ 2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc : IsCoprime P' Q := w295631.of_isCoprime_of_dvd_left (dvd_mul_left P' 7)
      obtain ⟨w271445, hj0⟩ := w704132 hc h1 (by linarith)
      obtain ⟨i0, w802658⟩ := w704132 hc.symm (by rw [mul_comm]; exact h1) w307765
      have hsq : (i0 * w271445) ^ 2 = (g * h) ^ 2 := by rw [mul_pow, ← w802658, ← hj0, ← h1]; ring
      have hij : IsCoprime i0 w271445 := by
        have : IsCoprime (i0 ^ 2) (w271445 ^ 2) := by rw [← w802658, ← hj0]; exact hc.symm
        exact
          (this.of_isCoprime_of_dvd_left (dvd_pow_self i0 two_ne_zero)).of_isCoprime_of_dvd_right
          (dvd_pow_self w271445 two_ne_zero)
      have w069362 : i0 ≠ 0 := by rintro rfl; simp at w802658; linarith
      rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
      · exact ⟨i0, w271445, by rw [hXe, w802658, hj0], he, hij, w069362⟩
      · exact ⟨i0, -w271445, by rw [hXe, w802658, hj0]; ring, by linear_combination -he, hij.neg_right, w069362⟩
    · exfalso
      have h1 : P * Q' = (g * h) ^ 2 := by
        have : 7 * (P * Q') = 7 * (g * h) ^ 2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc : IsCoprime P Q' := w295631.of_isCoprime_of_dvd_right (dvd_mul_left Q' 7)
      obtain ⟨i0, w802658⟩ := w704132 hc h1 hP0
      obtain ⟨w271445, hj0⟩ := w704132 hc.symm (by rw [mul_comm]; exact h1) (by linarith)
      have w384750 : X = 7 * w271445 ^ 2 - i0 ^ 2 := by rw [hXe, w802658, hj0]
      have := w216470 i0; have := w216470 w271445
      omega
  obtain ⟨i, j, w384750, hij, -, w802658⟩ := hsplit
  obtain ⟨e, k, ⟨f, rfl⟩, ⟨l, rfl⟩, rfl⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show i ∣ g * h from ⟨j, hij.symm⟩)
  have he0 : e ≠ 0 := left_ne_zero_of_mul w802658
  have hj : j = f * l := by
    have : (e * k) * (j - f * l) = 0 := by linear_combination hij
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' w802658
    · linarith
  subst hj
  have heq : e ^ 2 * (k ^ 2 - f ^ 2) = l ^ 2 * (k ^ 2 + 7 * f ^ 2) := by
    linear_combination w393345 - w384750
  have w029106 : f ≠ 0 := right_ne_zero_of_mul hg0
  have w308160 : l ≠ 0 := right_ne_zero_of_mul w767044
  obtain ⟨t, ht⟩ := w178598 he0 (show e ^ 2 * ((k ^ 2 - f ^ 2) * (k ^ 2 + 7 * f ^ 2)) =
    (l * (k ^ 2 + 7 * f ^ 2)) ^ 2 by linear_combination (k ^ 2 + 7 * f ^ 2) * heq)
  have hkf : IsCoprime k f := by
    have hc : IsCoprime (e * f) (k * l) := Int.isCoprime_iff_gcd_eq_one.mpr hgh
    exact ((hc.of_isCoprime_of_dvd_left (dvd_mul_left f e)).of_isCoprime_of_dvd_right
      (dvd_mul_right k l)).symm
  have w407437 : k ^ 2 ≤ (k * l) ^ 2 :=
    Int.natAbs_le_iff_sq_le.mp (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right k l) w767044)
  have hg1 : 0 < (e * f) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg0))
  have w653761 : (k * l) ^ 2 < X ^ 2 := by
    rw [w393345]; nlinarith [sq_nonneg (k * l), sq_nonneg ((k * l) ^ 2)]
  have w815056 : k ^ 2 < m ^ 2 := by linarith
  have hlt : k.natAbs < N := by rw [← hN]; exact Int.natAbs_lt_iff_sq_lt.mpr w815056
  have w149743 := ih _ hlt k f t rfl hkf w029106 ht
  rw [w149743, sub_self, mul_zero] at heq
  have hf2 : 0 < f ^ 2 := lt_of_le_of_ne (sq_nonneg f) (Ne.symm (pow_ne_zero 2 w029106))
  have : l ^ 2 * (f ^ 2 + 7 * f ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 w308160) (by
      have w376869 : 0 < f ^ 2 + 7 * f ^ 2 := by linarith
      exact w376869.ne')
  exact this heq.symm


lemma w460011 (t : ℚ) : t ^ 2 ≠ 2 := by
  intro h
  have hs : IsSquare ((2 : ℤ) : ℚ) := ⟨t, by push_cast; rw [← h]; ring⟩
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp hs
  have h1 : r ≤ 1 := by nlinarith
  have h2 : -1 ≤ r := by nlinarith
  interval_cases r <;> norm_num at hr

lemma w617949 (t v : ℚ) (h : (t ^ 2 - 1) * (t ^ 2 + 7) = v ^ 2) : t ^ 2 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = t.num := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = t.den := ⟨_, rfl⟩
  have w160907 : n ≠ 0 := by rw [hn]; exact_mod_cast t.den_nz
  have w143865 : (n : ℚ) ≠ 0 := by exact_mod_cast w160907
  have hmt : (m : ℚ) = t * n := by rw [hm, hn]; push_cast; exact (Rat.mul_den_eq_num t).symm
  have hsq : IsSquare (((m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) : ℤ) : ℚ) :=
    ⟨v * n ^ 2, by push_cast; rw [hmt]; linear_combination (n : ℚ) ^ 4 * h⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hcop : IsCoprime m n := by
    rw [Int.isCoprime_iff_nat_coprime, hm, hn, Int.natAbs_natCast]; exact t.reduced
  have hmn := w691511 _ m n k rfl hcop w160907 (by rw [hk]; ring)
  have h' : (m : ℚ) ^ 2 = (n : ℚ) ^ 2 := by exact_mod_cast hmn
  rw [hmt] at h'
  have h2 : (n : ℚ) ^ 2 * (t ^ 2 - 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) w143865
  · linarith

lemma w565946 (w be d n : ℚ) (hbe : be ≠ 0) (e1 : be ^ 2 = (w ^ 2 - 4 * w + 2) ^ 2 * n)
    (e2 : d ^ 2 = w * (w - 4) * (w - 2) ^ 2 * n) :
    w ≠ 1 ∧ (w ≠ 2 → ∃ r, w * (w - 4) = r ^ 2) := by
  have w772833 : 0 < be ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hbe))
  refine ⟨?_, fun w503105 => ?_⟩
  · rintro rfl
    norm_num at e1 e2
    nlinarith [sq_nonneg d]
  · have hq : w ^ 2 - 4 * w + 2 ≠ 0 := by
      intro h0
      have : be ^ 2 = 0 := by rw [e1, h0]; ring
      exact hbe (pow_eq_zero_iff two_ne_zero |>.mp this)
    have w238543 : (w - 2) * be ≠ 0 := mul_ne_zero (sub_ne_zero.mpr w503105) hbe
    refine ⟨d * (w ^ 2 - 4 * w + 2) / ((w - 2) * be), ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 w238543)]
    linear_combination w * (w - 4) * (w - 2) ^ 2 * e1 - (w ^ 2 - 4 * w + 2) ^ 2 * e2

lemma w754697 (w be d d' n n' : ℚ) (hbe : be ≠ 0) (hw0 : w ≠ 0)
    (e1 : be ^ 2 = (w ^ 2 - 4 * w + 2) ^ 2 * n) (e2 : d ^ 2 = w * (w - 4) * (w - 2) ^ 2 * n)
    (w791086 : be ^ 2 = ((2 / w) ^ 2 - 4 * (2 / w) + 2) ^ 2 * n')
    (w376330 : d' ^ 2 = (2 / w) * (2 / w - 4) * (2 / w - 2) ^ 2 * n') : False := by
  obtain ⟨h1, h2⟩ := w565946 w be d n hbe e1 e2
  obtain ⟨w860464, h2'⟩ := w565946 (2 / w) be d' n' hbe w791086 w376330
  have w503105 : w ≠ 2 := by rintro rfl; norm_num at w860464
  obtain ⟨r, hr⟩ := h2 w503105
  obtain ⟨s, hs⟩ := h2' (by
    intro h
    apply h1
    rw [div_eq_iff hw0] at h
    linarith)
  have ht : (s * w / 2) ^ 2 = 1 - 2 * w := by
    have : s ^ 2 * w ^ 2 = 4 - 8 * w := by
      rw [← hs]; field_simp; ring
    linear_combination this / 4
  have := w617949 (s * w / 2) (2 * r) (by rw [ht]; linear_combination 4 * hr)
  rw [ht] at this
  exact hw0 (by linarith)


lemma w441101 {R : Type*} [CommRing R] (x y W : R) (h : (x + y) ^ 2 = W * x * y) :
    (x ^ 4 + y ^ 4) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * (x ^ 4 * y ^ 4) ∧
    (x ^ 4 - y ^ 4) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * (x ^ 4 * y ^ 4) := by
  have h1 : x ^ 4 + y ^ 4 = (W ^ 2 - 4 * W + 2) * (x ^ 2 * y ^ 2) := by
    linear_combination (x ^ 2 + y ^ 2 + (W - 2) * x * y) * h
  constructor
  · rw [h1]; ring
  · linear_combination (x ^ 4 + y ^ 4 + (W ^ 2 - 4 * W + 2) * (x ^ 2 * y ^ 2)) * h1

lemma w157600 {R : Type*} [Field R] [CharZero R] (W : R) (be d n : ℚ) (hbe : be ≠ 0)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n) (hW : W ^ 2 + 2 = 0) : False := by
  have h : ((8 * d ^ 2 - 9 * be ^ 2 : ℚ) : R) = 0 := by
    push_cast
    linear_combination 8 * e2 - 9 * e1 + (n : R) * (-W ^ 2 + 8 * W - 18) * hW
  have h' : (8 * d ^ 2 - 9 * be ^ 2 : ℚ) = 0 := by exact_mod_cast h
  apply w460011 (4 * d / (3 * be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero three_ne_zero hbe))]
  linear_combination 2 * h'

lemma w431142 {R : Type*} [Field R] [CharZero R] (W : R) (be d n : ℚ) (hbe : be ≠ 0)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n) (hW : W ^ 2 - 4 * W + 8 = 0) :
    False := by
  have h : ((9 * d ^ 2 - 8 * be ^ 2 : ℚ) : R) = 0 := by
    push_cast
    linear_combination 9 * e2 - 8 * e1 + (n : R) * (W ^ 2 - 4 * W - 4) * hW
  have h' : (9 * d ^ 2 - 8 * be ^ 2 : ℚ) = 0 := by exact_mod_cast h
  apply w460011 (3 * d / (2 * be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hbe))]
  linear_combination h'

lemma v537254 {R : Type*} [Field R] [CharZero R] (W W' : R) (be d d' n n' : ℚ) (hbe : be ≠ 0)
    (w012486 : W * W' = 2)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n)
    (w791086 : (be : R) ^ 2 = (W' ^ 2 - 4 * W' + 2) ^ 2 * n')
    (w376330 : (d' : R) ^ 2 = W' * (W' - 4) * (W' - 2) ^ 2 * n') : False := by
  have w751881 : (be : R) ^ 2 ≠ 0 := pow_ne_zero 2 (Rat.cast_ne_zero.mpr hbe)
  have w547309 : W ≠ 0 := by rintro rfl; simp at w012486
  have hq : W ^ 2 - 4 * W + 2 ≠ 0 := by intro h0; apply w751881; rw [e1, h0]; ring
  have hn : (n : R) ≠ 0 := by intro h0; apply w751881; rw [e1, h0]; ring
  have hx : (W' ^ 2 - 4 * W' + 2) * W ^ 2 = 2 * (W ^ 2 - 4 * W + 2) := by
    linear_combination (W' * W + 2 - 4 * W) * w012486
  have w401770 : W ^ 4 * n = 4 * n' := by
    have key : (W ^ 2 - 4 * W + 2) ^ 2 * (W ^ 4 * n - 4 * n') = 0 := by
      linear_combination (-W ^ 4) * e1 + W ^ 4 * w791086 +
        (n' : R) * ((W' ^ 2 - 4 * W' + 2) * W ^ 2 + 2 * (W ^ 2 - 4 * W + 2)) * hx
    rcases mul_eq_zero.mp key with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hq
    · linear_combination h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℚ, W ^ 4 = ρ := ⟨4 * n' / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination w401770⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℚ, (W ^ 2 - 4 * W + 2) ^ 2 = τ := ⟨be ^ 2 / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination -e1⟩
  obtain ⟨c, hc⟩ : ∃ c : ℚ, 2 * W ^ 3 - 5 * W ^ 2 + 4 * W = c := ⟨(ρ + 4 - τ) / 4, by
    push_cast; linear_combination (1 / 4 : R) * hρ - (1 / 4 : R) * hτ⟩
  have w745081 : ((2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) : R) * W +
      ((5 * c ^ 2 - 4 * c * ρ - 16 * c - 45 * ρ : ℚ) : R) = 0 := by
    push_cast
    linear_combination (4 * (c : R) + 45 - 34 * W) * hρ +
      (16 - 5 * (c : R) + (20 - 2 * (c : R)) * W + 17 * W ^ 2) * hc
  by_cases hL : (2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) = 0
  · have hf : 4 * (W ^ 2 + 2) * (W ^ 2 - 4 * W + 8) * (2 * W ^ 2 - 2 * W + 1) = 0 := by
      have h0 : ((2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) : R) = 0 := by rw [hL]; simp
      push_cast at h0
      linear_combination h0 + (2 * ((c : R) + (2 * W ^ 3 - 5 * W ^ 2 + 4 * W)) - 40) * hc +
        34 * hρ
    rcases mul_eq_zero.mp hf with hf | hf
    · rcases mul_eq_zero.mp hf with hf | hf
      · rcases mul_eq_zero.mp hf with hf | hf
        · norm_num at hf
        · exact w157600 W be d n hbe e1 e2 hf
      · exact w431142 W be d n hbe e1 e2 hf
    · have w376869 : (W' ^ 2 - 4 * W' + 8) * W ^ 2 = 0 := by
        linear_combination 4 * hf + (W' * W + 2 - 4 * W) * w012486
      rcases mul_eq_zero.mp w376869 with w376869 | w376869
      · exact w431142 W' be d' n' hbe w791086 w376330 w376869
      · exact w547309 (pow_eq_zero_iff two_ne_zero |>.mp w376869)
  · obtain ⟨w, hw⟩ : ∃ w : ℚ, W = w :=
      ⟨-(5 * c ^ 2 - 4 * c * ρ - 16 * c - 45 * ρ) / (2 * c ^ 2 - 40 * c + 34 * ρ + 64), by
        rw [Rat.cast_div, eq_div_iff (Rat.cast_ne_zero.mpr hL)]
        push_cast at w745081 ⊢
        linear_combination w745081⟩
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact w547309 hw
    have hW' : W' = ((2 / w : ℚ) : R) := by
      push_cast; rw [← hw, eq_div_iff w547309]; linear_combination w012486
    rw [hw] at e1 e2
    rw [hW'] at w791086 w376330
    exact w754697 w be d d' n n' hbe hw0 (by exact_mod_cast e1) (by exact_mod_cast e2)
      (by exact_mod_cast w791086) (by exact_mod_cast w376330)

end w203735
theorem w203735 : w737251 := by
  intro R _ _ u hu hY
  obtain ⟨σ, α, A, B, C, E, hα, hA, hB, hC, hE, h1, h2⟩ := hY
  obtain ⟨hsum, w713276, w286148⟩ := hu
  beta_reduce at hA hB hC hE
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    rw [← hsum, ← Equiv.sum_comp σ u, Fin.sum_univ_four]
  have w048101 : (u (σ 0) : R) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by exact_mod_cast hs
  have hbe : u (σ 0) + u (σ 1) ≠ 0 := w286148 _ _ (σ.injective.ne (by decide))
  have w183632 : ∀ i, (u i : R) ≠ 0 := fun i => Rat.cast_ne_zero.mpr (w713276 i)
  have w671926 : A ≠ 0 := by rintro rfl; apply w183632 (σ 0); linear_combination -hA
  have hB0 : B ≠ 0 := by rintro rfl; apply w183632 (σ 1); linear_combination -hB
  have w819175 : C ≠ 0 := by rintro rfl; apply w183632 (σ 2); linear_combination hC
  have w076856 : E ≠ 0 := by rintro rfl; apply w183632 (σ 3); linear_combination hE
  have hAB : A ^ 2 * B ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 w671926) (pow_ne_zero 2 hB0)
  have hCE : C ^ 2 * E ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 w819175) (pow_ne_zero 2 w076856)
  obtain ⟨W, w591657⟩ : ∃ W : R, W = α ^ 2 * A ^ 2 * B ^ 2 / (C ^ 2 * E ^ 2) := ⟨_, rfl⟩
  obtain ⟨W', w793955⟩ : ∃ W' : R, W' = α ^ 2 * C ^ 2 * E ^ 2 / (A ^ 2 * B ^ 2) := ⟨_, rfl⟩
  have w012486 : W * W' = 2 := by
    rw [w591657, w793955, div_mul_div_comm, div_eq_iff (mul_ne_zero hCE hAB)]
    linear_combination (A ^ 2 * B ^ 2 * C ^ 2 * E ^ 2) * hα
  have hxy : (C ^ 2 + E ^ 2) ^ 2 = W * C ^ 2 * E ^ 2 := by
    rw [h2, w591657, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hCE]; ring
  have hab : (A ^ 2 + B ^ 2) ^ 2 = W' * A ^ 2 * B ^ 2 := by
    rw [h1, w793955, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hAB]; ring
  obtain ⟨w087246, w105579⟩ := w203735.w441101 (C ^ 2) (E ^ 2) W hxy
  obtain ⟨w255098, w344523⟩ := w203735.w441101 (A ^ 2) (B ^ 2) W' hab
  have w421463 : (C ^ 2) ^ 4 = -(u (σ 2) : R) := by rw [← hC]; ring
  have w734877 : (E ^ 2) ^ 4 = -(u (σ 3) : R) := by rw [← hE]; ring
  have w955566 : (A ^ 2) ^ 4 = (u (σ 0) : R) := by rw [← hA]; ring
  have w709898 : (B ^ 2) ^ 4 = (u (σ 1) : R) := by rw [← hB]; ring
  rw [w421463, w734877] at w087246 w105579
  rw [w955566, w709898] at w255098 w344523
  apply w203735.v537254 W W' (u (σ 0) + u (σ 1)) (u (σ 2) - u (σ 3)) (u (σ 0) - u (σ 1))
    (u (σ 2) * u (σ 3)) (u (σ 0) * u (σ 1)) hbe w012486
  · push_cast
    linear_combination w087246 + ((u (σ 0) : R) + u (σ 1) - u (σ 2) - u (σ 3)) * w048101
  · push_cast; linear_combination w105579
  · push_cast; linear_combination w255098
  · push_cast; linear_combination w344523

end w439130.w559789.w451509
