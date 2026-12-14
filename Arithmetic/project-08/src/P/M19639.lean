module
public import P.M30930

@[expose] public section

namespace w387988

open PowerSeries

section w253417

variable {R : Type*} [CommRing R] (s r₁ r₀ c : R) (w587135 : ℕ → R)

private noncomputable def w912026 : ℕ → R⟦X⟧
  | 0 => X
  | k + 1 => w912026 k + C (-(w587135 (k + 2) *
      coeff (k + 3) (w336587 s r₁ r₀ c (w912026 k)))) * X ^ (k + 2)

private lemma w221410 (k : ℕ) :
    w912026 s r₁ r₀ c w587135 (k + 1) - w912026 s r₁ r₀ c w587135 k =
      C (-(w587135 (k + 2) * coeff (k + 3) (w336587 s r₁ r₀ c (w912026 s r₁ r₀ c w587135 k)))) *
        X ^ (k + 2) := by
  rw [w912026]; ring

private lemma w324976 {k l : ℕ} (h : k ≤ l) :
    X ^ (k + 2) ∣ w912026 s r₁ r₀ c w587135 l - w912026 s r₁ r₀ c w587135 k := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l w794563 ih =>
    have e : w912026 s r₁ r₀ c w587135 (l + 1) - w912026 s r₁ r₀ c w587135 k =
        (w912026 s r₁ r₀ c w587135 (l + 1) - w912026 s r₁ r₀ c w587135 l) +
          (w912026 s r₁ r₀ c w587135 l - w912026 s r₁ r₀ c w587135 k) := by ring
    rw [e, w221410]
    exact dvd_add (Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _) ih

private lemma w523318 (k : ℕ) : X ^ 2 ∣ w912026 s r₁ r₀ c w587135 k - X := by
  have := w324976 s r₁ r₀ c w587135 (Nat.zero_le k)
  simpa [w912026] using this

private lemma w109063 {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) : X ∣ ψ := by
  have : ψ = (ψ - X) + X := by ring
  rw [this]
  exact dvd_add ((dvd_pow_self X two_ne_zero).trans h) (dvd_refl X)

private lemma w097752 {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) :
    constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 := by
  rw [X_pow_dvd_iff] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp only [map_sub, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, sub_zero,
    coeff_one_X] at h0 h1
  exact ⟨h0, sub_eq_zero.1 h1⟩

variable (hL : ∀ n, 2 ≤ n → w699371 s r₀ n * w587135 n = 1)
include hL

private lemma w037733 (k : ℕ) :
    X ^ (k + 3) ∣ w336587 s r₁ r₀ c (w912026 s r₁ r₀ c w587135 k) := by
  induction k with
  | zero => simpa [w912026] using w004368 s r₁ r₀ c
  | succ k ih =>
    obtain ⟨h0, h1⟩ := w097752 (w523318 s r₁ r₀ c w587135 k)
    set A := w912026 s r₁ r₀ c w587135 k
    set δ := -(w587135 (k + 2) * coeff (k + 3) (w336587 s r₁ r₀ c A))
    have hA : w912026 s r₁ r₀ c w587135 (k + 1) = A + C δ * X ^ (k + 2) := by
      rw [w912026]
    have hd := w767077 s r₁ r₀ c
      (w109063 (w523318 s r₁ r₀ c w587135 (k + 1)))
      (w109063 (w523318 s r₁ r₀ c w587135 k)) (k + 2)
      (by rw [w221410]; exact Dvd.intro_left _ rfl)
    rw [X_pow_dvd_iff] at ih hd ⊢
    intro m hm
    rcases Nat.lt_or_ge m (k + 3) with hm' | hm'
    · have := hd m hm'
      rw [map_sub, ih m hm', sub_zero] at this
      exact this
    · have w062960 : m = k + 3 := by omega
      subst w062960
      rw [hA, show k + 1 + 2 = k +    2 + 1 by ring,
        w104742 s r₁ r₀               c h0 h1 (by omega) δ]
      simp only [δ]
      have := hL (k + 2) (by omega)
      linear_combination (-(coeff     (k + 2 + 1) (w336587 s r₁ r₀ c A))) * this


private noncomputable def w485519 : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff n (w912026 s r₁ r₀ c w587135 n)

omit hL in
private lemma w891102 (k : ℕ) :
    X ^ (k + 2) ∣ w485519 s r₁ r₀ c w587135 - w912026 s r₁ r₀ c w587135 k := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, w485519, coeff_mk, sub_eq_zero]
  rcases le_total m k with h | h
  · have := w324976 s r₁ r₀ c w587135 h
    rw [X_pow_dvd_iff] at this
    exact (sub_eq_zero.1 (by simpa using this m (by omega))).symm
  · have := w324976 s r₁ r₀ c w587135 h
    rw [X_pow_dvd_iff] at this
    exact sub_eq_zero.1 (by simpa using this m (by omega))

omit hL in
private lemma w864653 : X ^ 2 ∣ w485519 s r₁ r₀ c w587135 - X := by
  have h := dvd_add (w891102 s r₁ r₀ c w587135 0) (w523318 s r₁ r₀ c w587135 0)
  simpa using h

private lemma w086871 : w336587 s r₁ r₀ c (w485519 s r₁ r₀ c w587135) = 0 := by
  ext m
  have hd := w767077 s r₁ r₀ c (w109063 (w864653 s r₁ r₀ c w587135))
    (w109063 (w523318 s r₁ r₀ c w587135 m)) (m + 2) (w891102 s r₁ r₀ c w587135 m)
  have ha := w037733 s r₁ r₀ c w587135 hL m
  rw [X_pow_dvd_iff] at hd ha
  have := hd m (by omega)
  rw [map_sub, ha m (by omega), sub_zero] at this
  rw [map_zero]; exact this

private lemma w966589 {ψ φ : R⟦X⟧} (hψ : X ^ 2 ∣ ψ - X) (hφ : X ^ 2 ∣ φ - X)
    (w208323 : w336587 s r₁ r₀ c ψ = 0) (w607904 : w336587 s r₁ r₀ c φ = 0) : ψ = φ := by
  have key : ∀ n, X ^ (n + 2) ∣ ψ - φ := by
    intro n
    induction n with
    | zero =>
      have : ψ - φ = (ψ - X) - (φ - X) := by ring
      rw [this]; exact dvd_sub hψ hφ
    | succ n ih =>
      set δ := coeff (n + 2) (ψ - φ)
      obtain ⟨h0, h1⟩ := w097752 hφ
      have hφ' : X ^ 2 ∣ (φ + C δ * X ^ (n + 2)) - X := by
        have : (φ + C δ * X ^ (n + 2)) - X = (φ - X) + C δ * X ^ 2 * X ^ n := by ring
        rw [this]; exact dvd_add hφ (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _)
      have w337904 : X ^ (n + 2 + 1) ∣ ψ - (φ + C δ * X ^ (n + 2)) := by
        rw [X_pow_dvd_iff] at ih ⊢
        intro m hm
        rcases Nat.lt_or_ge m (n + 2) with h | h
        · have := ih m h
          simp only [map_sub, map_add, coeff_C_mul_X_pow] at this ⊢
          rw [ite_eq_right (by omega)]; simpa using this
        · have hm' : m = n + 2 := by omega
          rw [hm', map_sub, map_add, coeff_C_mul_X_pow, ite_eq_left rfl]
          simp only [δ, map_sub]
          ring
      have hd := w767077 s r₁ r₀ c (w109063 hψ) (w109063 hφ') _ w337904
      rw [X_pow_dvd_iff] at hd
      have h3 := hd (n + 2 + 1) (by omega)
      rw [map_sub, w208323, w104742 s r₁ r₀ c h0 h1 (by omega) δ, w607904] at h3
      simp only [map_zero, zero_sub, zero_add, neg_eq_zero] at h3
      have hδ : δ = 0 := by
        have := hL (n + 2) (by omega)
        linear_combination (w587135 (n + 2)) * h3 - δ * this
      rw [X_pow_dvd_iff] at ih ⊢
      intro m hm
      rcases Nat.lt_or_ge m (n + 2) with h | h
      · exact ih m h
      · have hm' : m = n + 2 := by omega
        subst hm'; exact hδ
  ext m
  have := key m
  rw [X_pow_dvd_iff] at this
  exact sub_eq_zero.1 (by simpa using this m (by omega))

end w253417


section Map

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma w369442 (f : R →+* S) (ψ : R⟦X⟧) :
    d⁄dX (map f ψ) = map f (d⁄dX ψ) := by
  ext n; simp [coeff_derivative, coeff_map]

private lemma w428953 (f : R →+* S) (s r₁ r₀ c : R) (ψ : R⟦X⟧) :
    map f (w336587 s r₁ r₀ c ψ) = w336587 (f s) (f r₁) (f r₀) (f c) (map f ψ) := by
  simp only [w336587, map_mul, map_add, map_sub, map_pow, w369442, map_X, map_C,
    map_ofNat]

private lemma w213270 (f : R →+* S) {k : ℕ} {ψ : R⟦X⟧} (h : X ^ k ∣ ψ) :
    X ^ k ∣ map f ψ := by
  simpa [map_pow, map_X] using map_dvd (map f) h

end Map

private lemma w719806 {K : Type*} [CommRing K] (u : K) (f : K⟦X⟧) :
    d⁄dX (C u * f) = C u * d⁄dX f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

private lemma w627105 (K : Type) [Field K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) (u : K)
    (ψ x y φ : K⟦X⟧) (hφ : φ = C u * ψ) (hx : x = C (j₀ : K) + X) (hy : y = C (j₀ : K) + φ) :
    (2 * d⁄dX φ * d⁄dX (d⁄dX (d⁄dX φ)) - 3 * d⁄dX (d⁄dX φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      d⁄dX φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      d⁄dX φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) =
    C (u ^ 4) * w336587 (2 * (j₀ : K) - 1728) (2 * (j₀ : K) - 1968)
      ((j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208) u ψ := by
  subst hφ hx hy
  simp only [w719806, w336587]
  rcases hj with rfl | rfl <;>
    simp only [Int.cast_zero, Int.cast_ofNat, map_zero, map_sub, map_mul, map_pow, map_add,
      map_ofNat] <;> ring

private lemma w810627 {s r₁ r₀ : ℚ} (q : ℕ → ℚ) (k : ℕ) :
    ∀ m i, m ≤ i → (coeff m (w912026 (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X (fun n => Polynomial.C (q n)) k)).coeff i = 0 := by
  induction k with
  | zero =>
    intro m i hmi
    rw [w912026, coeff_X]
    split_ifs with h
    · subst h; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    · simp
  | succ k ih =>
    intro m i hmi
    rw [w912026, map_add, coeff_C_mul_X_pow, Polynomial.coeff_add, ih m i hmi, zero_add]
    split_ifs with h
    · subst h
      rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        w592266 (hψ := ih) (k + 3) i (by omega), mul_zero, neg_zero]
    · simp

private lemma w893032 {s r₀ : ℚ} (hs : s ≠ 0) (hr : 0 < r₀) {n : ℕ} (hn : 2 ≤ n) :
    0 < w699371 s r₀ n := by
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h0 : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 2) := mul_nonneg (by linarith) (by linarith)
  have h3 := mul_nonneg h0 (sq_nonneg s)
  unfold w699371
  exact mul_pos (mul_pos (by positivity) h1) (by linarith)

private lemma w592633 {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {n : ℕ} (hn : 2 ≤ n) :
    w699371 (2 * (j₀ : ℚ) - 1728) ((j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208) n ≠ 0 := by
  refine (w893032 ?_ ?_ hn).ne'
  · rcases hj with rfl | rfl <;> norm_num
  · rcases hj with rfl | rfl <;> norm_num

theorem w875321 : w864759 := by
  intro j₀ hj
  set sq : ℚ := 2 * (j₀ : ℚ) - 1728 with hsq
  set w626166 : ℚ := 2 * (j₀ : ℚ) - 1968 with w159627
  set w072539 : ℚ := (j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208 with w929990
  set q : ℕ → ℚ := fun n => (w699371 sq w072539 n)⁻¹ with hq
  have w180535 : ∀ n, w699371 (Polynomial.C sq) (Polynomial.C w072539) n =
      Polynomial.C (w699371 sq w072539 n) := by
    intro n
    simp only [w699371, map_mul, map_sub, map_pow, map_add, map_natCast, map_ofNat, map_one]
  have hL : ∀ n, 2 ≤ n → w699371 (Polynomial.C sq) (Polynomial.C w072539) n *
      Polynomial.C (q n) = 1 := by
    intro n hn
    rw [w180535, ← map_mul, hq, mul_inv_cancel₀ (w592633 hj hn), map_one]
  set S := w485519 (Polynomial.C sq) (Polynomial.C w626166) (Polynomial.C w072539) Polynomial.X
    (fun n => Polynomial.C (q n)) with hS
  refine ⟨fun n => Polynomial.X * coeff n S, fun n => ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Polynomial.coeff_X_mul, hS, w485519, coeff_mk]
    exact w810627 q n n N (by omega)
  · intro K _ _ u φ hu
    set f : Polynomial ℚ →+* K := (Polynomial.aeval u).toRingHom with hf
    set w306793 := map f S with w404947
    have hfC : ∀ a : ℚ, f (Polynomial.C a) = (a : K) := by
      intro a; simp [hf, Polynomial.aeval_C]
    have hfX : f Polynomial.X = u := by simp [hf]
    have hKsub : X ^ 2 ∣ w306793 - X := by
      have := w213270 f (w864653 (Polynomial.C sq) (Polynomial.C w626166)
        (Polynomial.C w072539) Polynomial.X (fun n => Polynomial.C (q n)))
      simpa [map_sub, map_X] using this
    set w821985 : K := 2 * (j₀ : K) - 1728 with hsK
    set w112042 : K := 2 * (j₀ : K) - 1968 with w921745
    set w736843 : K := (j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208 with w545161
    have w827350 : f (Polynomial.C sq) = w821985 := by rw [hfC]; push_cast [hsq, hsK]; ring
    have w738073 : f (Polynomial.C w626166) = w112042 := by rw [hfC]; push_cast [w159627, w921745]; ring
    have w662119 : f (Polynomial.C w072539) = w736843 := by rw [hfC]; push_cast [w929990, w545161]; ring
    have w423438 : w336587 w821985 w112042 w736843 u w306793 = 0 := by
      have := congrArg (map f) (w086871 (Polynomial.C sq) (Polynomial.C w626166)
        (Polynomial.C w072539) Polynomial.X (fun n => Polynomial.C (q n)) hL)
      rw [w428953, map_zero, w827350, w738073, w662119, hfX] at this
      exact this
    have hLK : ∀ n, 2 ≤ n → w699371 w821985 w736843 n * (q n : K) = 1 := by
      intro n hn
      have e : w699371 w821985 w736843 n = ((w699371 sq w072539 n : ℚ) : K) := by
        rw [← w827350, ← w662119, hfC, hfC]; simp [w699371]
      rw [e, hq]
      simp only [Rat.cast_inv]
      exact mul_inv_cancel₀ (Rat.cast_ne_zero.2 (w592633 hj hn))
    have huniq := fun {ψ} (h1 : X ^ 2 ∣ ψ - X) (h2 : w336587 w821985 w112042 w736843 u ψ = 0) =>
      w966589 w821985 w112042 w736843 u (fun n => (q n : K)) hLK h1 hKsub h2 w423438
    have hcoeff : ∀ n, Polynomial.aeval u (Polynomial.X * coeff n S) = coeff n (C u * w306793) := by
      intro n; simp [coeff_C_mul, w404947, coeff_map, hf]
    simp only [hcoeff]
    have w726338 : (C (u ^ 4) : K⟦X⟧) ≠ 0 := by
      intro h; apply hu
      have := congrArg (coeff 0) h
      simpa using this
    constructor
    · rintro ⟨h0, h1, heq⟩
      set ψ := C u⁻¹ * φ with hψ
      have hφ : φ = C u * ψ := by
        rw [hψ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
      have w799057 : w336587 w821985 w112042 w736843 u ψ = 0 := by
        have e := w627105 K hj u ψ _ _ φ hφ rfl rfl
        rw [heq _ _ rfl rfl, sub_self] at e
        exact (mul_eq_zero.1 e.symm).resolve_left w726338
      have hsub : X ^ 2 ∣ ψ - X := by
        rw [X_pow_dvd_iff]
        intro m hm
        interval_cases m
        · simp [hψ, h0]
        · simp [hψ, coeff_C_mul, h1, hu]
      rw [hφ, huniq hsub w799057]
      intro n; rfl
    · intro h
      have hφ : φ = C u * w306793 := by ext n; exact h n
      obtain ⟨h0, h1⟩ := w097752 hKsub
      refine ⟨by rw [hφ, map_mul, h0, mul_zero], by rw [hφ, coeff_C_mul, h1, mul_one], ?_⟩
      intro x y hx hy
      have e := w627105 K hj u w306793 x y φ hφ hx hy
      rw [w423438, mul_zero] at e
      exact sub_eq_zero.1 e

end w387988
