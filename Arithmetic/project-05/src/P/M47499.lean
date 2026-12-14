module
public import P.M95130

@[expose] public section

noncomputable section

namespace w387988

open Polynomial w351061

private lemma w688113 (a : ℕ) : 0 < w856042 a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma w091030 {a : ℕ} (ha : 0 < a) : w856042 a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma w899986 (a b : ℕ) : w856042 (a * b) ≤ w856042 a * w856042 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (w688113 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (w688113 a)
  unfold w856042
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma w769985 {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : w856042 a ≤ w856042 b :=
  Nat.le_of_dvd (w688113 b) (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hb))

private lemma w942496 {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : w856042 (a ^ k) ≤ a := by
  unfold w856042
  rw [Nat.primeFactors_pow a hk]
  exact w091030 ha

private lemma w719799 {u v k : ℕ} (hu : 0 < u) (w573381 : 0 < v) (hk : k ≠ 0) :
    w856042 (u * v ^ k) ≤ u * v :=
  (w899986 _ _).trans (Nat.mul_le_mul (w091030 hu) (w942496 w573381 hk))

private lemma w935914 {K : ℕ} (hK : w481361 (1 / 20) K) : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ K ^ 20 * (w856042 A * B * w856042 C) ^ 21 := by
  intro A B C hA hB hC
  have hg0 : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B hA
  obtain ⟨a, hAa⟩ := Nat.gcd_dvd_left A B
  obtain ⟨b, w287275⟩ := Nat.gcd_dvd_right A B
  set g := Nat.gcd A B with hg
  have hcop : Nat.Coprime a b := by
    have := Nat.coprime_div_gcd_div_gcd (m := A) (n := B) hg0
    rwa [← hg, hAa, w287275, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  have ha : 0 < a := Nat.pos_of_mul_pos_left (hAa ▸ hA)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (w287275 ▸ hB)
  have w190810 : C = g * (a + b) := by rw [← hC, hAa, w287275, mul_add]
  have h := hK a b (a + b) ha hb hcop rfl
  set r : ℝ := (w856042 (a * b * (a + b)) : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) < (a + b : ℕ) := by exact_mod_cast Nat.add_pos_left ha b
  have w739633 : ((a + b : ℕ) : ℝ) ^ 20 ≤ (K : ℝ) ^ 20 * r ^ 21 := by
    calc ((a + b : ℕ) : ℝ) ^ 20 ≤ ((K : ℝ) * r ^ (1 + 1 / 20 : ℝ)) ^ 20 := pow_le_pow_left₀ hc0.le h 20
      _ = (K : ℝ) ^ 20 * r ^ 21 := by
        rw [mul_pow, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0]
        norm_num
  have hR : w856042 (a * b * (a + b)) ≤ w856042 A * b * w856042 C := by
    calc w856042 (a * b * (a + b)) ≤ w856042 a * w856042 b * w856042 (a + b) :=
          (w899986 _ _).trans (Nat.mul_le_mul_right _ (w899986 _ _))
      _ ≤ w856042 A * b * w856042 C := by
          gcongr
          · exact w769985 ⟨g, by rw [hAa, mul_comm]⟩ hA.ne'
          · exact w091030 hb
          · exact w769985 ⟨g, by rw [w190810, mul_comm]⟩ (by omega)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have key : ((C ^ 20 : ℕ) : ℝ) ≤ ((K ^ 20 * (w856042 A * B * w856042 C) ^ 21 : ℕ) : ℝ) := by
    calc ((C ^ 20 : ℕ) : ℝ) = (g : ℝ) ^ 20 * ((a + b : ℕ) : ℝ) ^ 20 := by rw [w190810]; push_cast; ring
      _ ≤ (g : ℝ) ^ 20 * ((K : ℝ) ^ 20 * r ^ 21) := by gcongr
      _ ≤ (g : ℝ) ^ 20 * ((K : ℝ) ^ 20 * ((w856042 A * b * w856042 C : ℕ) : ℝ) ^ 21) := by
          gcongr
          rw [hr]; exact_mod_cast hR
      _ ≤ (g : ℝ) ^ 21 * ((K : ℝ) ^ 20 * ((w856042 A * b * w856042 C : ℕ) : ℝ) ^ 21) := by
          gcongr
          norm_num
      _ = ((K ^ 20 * (w856042 A * B * w856042 C) ^ 21 : ℕ) : ℝ) := by rw [w287275]; push_cast; ring
  exact_mod_cast key

private lemma w085431 {b f k Q : ℕ} (hb : 1 ≤ b) (h : b ^ (f + k) ≤ Q * b ^ f) : b ^ k ≤ Q := by
  rw [pow_add, mul_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

private lemma w549958 {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : k < b ^ k :=
  (Nat.lt_pow_self (by omega : 1 < 2)).trans_le (Nat.pow_le_pow_left hb k)

private lemma w093543 {x a : ℕ} (ha : x = a + 1) (k : ℕ) : (∑ i ∈ Finset.range k, x ^ i) * a + 1 = x ^ k := by
  subst ha; exact geom_sum_mul_add a k

private lemma w645669 {x i k : ℕ} (hi : i < k) : x ^ i ≤ ∑ j ∈ Finset.range k, x ^ j :=
  Finset.single_le_sum (f := fun j => x ^ j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

def w392181 (P : ℕ) : ℕ :=
  (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) + 2 ^ 22 * (P + 1) ^ (85 + P) + (85 + P)

private lemma w830453 {P P' : ℕ} (h : P ≤ P') :
    w392181 P ≤ w392181 P' := by
  unfold w392181
  gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma w523817 {M : ℕ} (hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ M * (w856042 A * B * w856042 C) ^ 21) {x y m n : ℕ} (hs : w182815 x y m n) (hn : 4 ≤ n) :
    x ≤ w392181 (M * 2 ^ 42) ∧ y ≤ w392181 (M * 2 ^ 42) ∧
      m ≤ w392181 (M * 2 ^ 42) ∧
      n ≤ w392181 (M * 2 ^ 42) := by
  unfold w392181
  obtain ⟨hx2, hxy, -, hnm, hsum⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨d, hy⟩ : ∃ d, y = a + d + 1 := ⟨y - x, by omega⟩
  have w350689 : 1 ≤ a := by omega
  have w110546 : 1 ≤ d := by omega
  set S := ∑ i ∈ Finset.range n, y ^ i with hS
  have hxS : S * a + 1 = x ^ m := by rw [← hsum]; exact w093543 ha m
  have hyS : S * (a + d) + 1 = y ^ n := w093543 (by rw [hy]) n
  have hAC : a * y ^ n + d = (a + d) * x ^ m := by rw [← hxS, ← hyS]; ring
  have habc := hM (a * y ^ n) d ((a + d) * x ^ m) (Nat.mul_pos (by omega) (pow_pos (by omega) n)) (by omega) hAC
  have hR : w856042 (a * y ^ n) * d * w856042 ((a + d) * x ^ m) ≤ (2 * a) ^ 2 * y ^ 3 := by
    calc w856042 (a * y ^ n) * d * w856042 ((a + d) * x ^ m) ≤ (a * y) * d * ((a + d) * x) := by
          gcongr
          · exact w719799 (by omega) (by omega) (by omega)
          · exact w719799 (by omega) (by omega) (by omega)
      _ ≤ (2 * a) * y * y * (y * (2 * a)) := by gcongr <;> omega
      _ = (2 * a) ^ 2 * y ^ 3 := by ring
  have hC : a * y ^ n ≤ (a + d) * x ^ m := by rw [← hAC]; exact Nat.le_add_right _ _
  have w446696 : (a * y ^ n) ^ 20 ≤ M * ((2 * a) ^ 2 * y ^ 3) ^ 21 :=
    (Nat.pow_le_pow_left hC 20).trans (habc.trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hR 21)))
  have w593734 : y ^ (20 * n) ≤ M * 2 ^ 42 * (a ^ 22 * y ^ 63) := by
    have : a ^ 20 * y ^ (20 * n) ≤ a ^ 20 * (M * 2 ^ 42 * (a ^ 22 * y ^ 63)) := by
      calc a ^ 20 * y ^ (20 * n) = (a * y ^ n) ^ 20 := by ring
        _ ≤ M * ((2 * a) ^ 2 * y ^ 3) ^ 21 := w446696
        _ = a ^ 20 * (M * 2 ^ 42 * (a ^ 22 * y ^ 63)) := by ring
    exact le_of_mul_le_mul_left this (pow_pos w350689 20)
  generalize M * 2 ^ 42 = P at w593734 ⊢
  have w716434 : y ^ (20 * n) ≤ P * y ^ 85 := by
    refine w593734.trans ?_
    have : a ^ 22 ≤ y ^ 22 := Nat.pow_le_pow_left (by omega) 22
    calc P * (a ^ 22 * y ^ 63) ≤ P * (y ^ 22 * y ^ 63) := by gcongr
      _ = P * y ^ 85 := by ring
  have hnN : n ≤ 85 + P := by
    by_contra h
    have h1 : y ^ (85 + (P + 1)) ≤ P * y ^ 85 :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans w716434
    have h2 : P + 1 ≤ y ^ (P + 1) := (w549958 (by omega) _).le
    rw [pow_add] at h1
    have h3 : y ^ 85 * (P + 1) ≤ y ^ 85 * y ^ (P + 1) := Nat.mul_le_mul_left _ h2
    have h4 : 0 < y ^ 85 := pow_pos (by omega) _
    nlinarith
  have w311323 : x ^ n ≤ S := by rw [← hsum]; exact w645669 hnm
  have w362322 : x ^ n * y ≤ 2 * y ^ n := by
    have h1 : S * y ≤ 2 * (S * (a + d)) := by
      rw [hy]
      have := Nat.le_mul_of_pos_right S (by omega : 0 < a + d)
      nlinarith
    calc x ^ n * y ≤ S * y := Nat.mul_le_mul_right _ w311323
      _ ≤ 2 * (S * (a + d)) := h1
      _ ≤ 2 * y ^ n := by omega
  have w883883 : y ≤ 2 ^ 22 * (P) ^ n := by
    have w033666 : y ^ (85 * n) * y ≤ y ^ (20 * n * n + 22) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    have w574061 : y ^ (20 * n * n + 22) ≤ y ^ (85 * n) * (2 ^ 22 * (P) ^ n) := by
      calc y ^ (20 * n * n + 22) = (y ^ (20 * n)) ^ n * y ^ 22 := by ring
        _ ≤ (P * (a ^ 22 * y ^ 63)) ^ n * y ^ 22 := by gcongr
        _ = (P) ^ n * y ^ (63 * n) * ((a ^ n) ^ 22 * y ^ 22) := by ring
        _ ≤ (P) ^ n * y ^ (63 * n) * ((x ^ n) ^ 22 * y ^ 22) := by
            gcongr; omega
        _ = (P) ^ n * y ^ (63 * n) * (x ^ n * y) ^ 22 := by ring
        _ ≤ (P) ^ n * y ^ (63 * n) * (2 * y ^ n) ^ 22 := by gcongr
        _ = y ^ (85 * n) * (2 ^ 22 * (P) ^ n) := by ring
    exact le_of_mul_le_mul_left (w033666.trans w574061) (pow_pos (by omega) _)
  have w315501 : y ≤ 2 ^ 22 * (P + 1) ^ (85 + P) := by
    refine w883883.trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.pow_le_pow_left (Nat.le_succ _) n).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hnN)
  have w351207 : x ^ (m - 1) ≤ S := by rw [← hsum]; exact w645669 (by omega)
  have w047883 : S ≤ y ^ n := by
    have := Nat.le_mul_of_pos_right S (by omega : 0 < a + d)
    omega
  have w286368 : y ^ n ≤ (2 ^ 22 * (P + 1) ^ (85 + P)) ^ (85 + P) :=
    (Nat.pow_le_pow_left w315501 n).trans (Nat.pow_le_pow_right (by omega) hnN)
  have hm : m - 1 < x ^ (m - 1) := w549958 hx2 _
  refine ⟨by omega, by omega, by omega, by omega⟩

private lemma w685148 (y : ℕ) : ∑ i ∈ Finset.range 3, y ^ i = 1 + y + y ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

def w607831 (M : ℕ) : ℕ :=
  4 * (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) + (M ^ 2 * 1024 ^ 21 + 105)

private lemma w974592 {M M' : ℕ} (h : M ≤ M') :
    w607831 (M + 1) ≤ w607831 (M' + 1) := by
  unfold w607831
  gcongr
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma w627111 {M : ℕ} (hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
    C ^ 20 ≤ M * (w856042 A * B * w856042 C) ^ 21) {x y m n : ℕ} (hs : w182815 x y m n) (hn : n = 3)
    (hm : 6 ≤ m) :
    x ≤ w607831 M ∧ y ≤ w607831 M ∧ m ≤ w607831 M ∧
      n ≤ w607831 M := by
  unfold w607831
  subst hn
  obtain ⟨hx2, hxy, -, -, hsum⟩ := hs
  obtain ⟨a, ha⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  have w350689 : 1 ≤ a := by omega
  have hxS : (1 + y + y ^ 2) * a + 1 = x ^ m := by rw [← w685148, ← hsum]; exact w093543 ha m
  have w759487 : a * (2 * y + 1) ^ 2 + (3 * x + 1) = 4 * x ^ m := by rw [← hxS, ha]; ring
  have habc := hM (a * (2 * y + 1) ^ 2) (3 * x + 1) (4 * x ^ m) (by positivity) (by omega) w759487
  have hR : w856042 (a * (2 * y + 1) ^ 2) * (3 * x + 1) * w856042 (4 * x ^ m) ≤
      a * (2 * y + 1) * (3 * x + 1) * (4 * x) := by
    have h1 := w719799 (u := a) (v := 2 * y + 1) (k := 2) (by omega) (by omega) (by omega)
    have h2 := w719799 (u := 4) (v := x) (k := m) (by omega) (by omega) (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
  have hsq : (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2 ≤ 1024 * x ^ (m + 5) := by
    have w512847 : a * (2 * y + 1) ^ 2 ≤ 4 * x ^ m := by omega
    calc (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2 =
        a * (a * (2 * y + 1) ^ 2) * (3 * x + 1) ^ 2 * (16 * x ^ 2) := by ring
      _ ≤ x * (4 * x ^ m) * (4 * x) ^ 2 * (16 * x ^ 2) := by gcongr <;> omega
      _ = 1024 * x ^ (m + 5) := by ring
  have key : x ^ (21 * m + 105 + (19 * m - 105)) ≤ M ^ 2 * 1024 ^ 21 * x ^ (21 * m + 105) := by
    have e : 21 * m + 105 + (19 * m - 105) = 40 * m := by omega
    rw [e]
    calc x ^ (40 * m) ≤ 4 ^ 40 * x ^ (40 * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = ((4 * x ^ m) ^ 20) ^ 2 := by ring
      _ ≤ (M * (w856042 (a * (2 * y + 1) ^ 2) * (3 * x + 1) * w856042 (4 * x ^ m)) ^ 21) ^ 2 := by gcongr
      _ ≤ (M * (a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 21) ^ 2 := by gcongr
      _ = M ^ 2 * ((a * (2 * y + 1) * (3 * x + 1) * (4 * x)) ^ 2) ^ 21 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ M ^ 2 * (1024 * x ^ (m + 5)) ^ 21 := by gcongr
      _ = M ^ 2 * 1024 ^ 21 * x ^ (21 * m + 105) := by ring
  have hk := w085431 (by omega) key
  have hxQ : x ≤ M ^ 2 * 1024 ^ 21 := (le_self_pow (by omega) (by omega)).trans hk
  have w710219 : 19 * m - 105 < M ^ 2 * 1024 ^ 21 := (w549958 hx2 _).trans_le hk
  have hxm : x ^ m ≤ (M ^ 2 * 1024 ^ 21) ^ (M ^ 2 * 1024 ^ 21 + 105) :=
    (Nat.pow_le_pow_left hxQ m).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hy : y ≤ 4 * x ^ m := by
    have : 2 * y + 1 ≤ (2 * y + 1) ^ 2 := le_self_pow (by omega) (by omega)
    have : (2 * y + 1) ^ 2 ≤ a * (2 * y + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩

def w382304 (K : ℕ → ℕ) : ℕ :=
  max (w392181 ((K 19 ^ 20 + 1) * 2 ^ 42)) (w607831 (K 19 ^ 20 + 1))

theorem w492659 {K : ℕ → ℕ} (hK : ∀ t : ℕ, w481361 (1 / ((t : ℝ) + 1)) (K t)) {x y m n : ℕ}
    (hs : w182815 x y m n) (hn : 4 ≤ n ∨ (n = 3 ∧ 6 ≤ m)) :
    x ≤ w382304 K ∧ y ≤ w382304 K ∧ m ≤ w382304 K ∧
      n ≤ w382304 K := by
  have e : (1 : ℝ) / (((19 : ℕ) : ℝ) + 1) = 1 / 20 := by norm_num
  have w739633 := hK 19
  rw [e] at w739633
  have hM : ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C →
      C ^ 20 ≤ (K 19 ^ 20 + 1) * (w856042 A * B * w856042 C) ^ 21 :=
    fun A B C hA hB hC => (w935914 w739633 A B C hA hB hC).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  unfold w382304
  rcases hn with hn | ⟨hn, hm⟩
  · obtain ⟨h1, h2, h3, h4⟩ := w523817 hM hs hn
    exact ⟨le_max_of_le_left h1, le_max_of_le_left h2, le_max_of_le_left h3, le_max_of_le_left h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := w627111 hM hs hn hm
    exact ⟨le_max_of_le_right h1, le_max_of_le_right h2, le_max_of_le_right h3, le_max_of_le_right h4⟩

theorem w115124 {K K' : ℕ → ℕ} (h : ∀ t, K t ≤ K' t) :
    w382304 K ≤ w382304 K' := by
  have w164070 : K 19 ^ 20 ≤ K' 19 ^ 20 := Nat.pow_le_pow_left (h 19) 20
  exact max_le_max (w830453 (Nat.mul_le_mul_right _ (Nat.succ_le_succ w164070)))
    (w974592 w164070)

end w387988
