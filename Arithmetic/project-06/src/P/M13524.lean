import P.M37040
import P.M17239
import P.M44545
import P.M48609
import P.M33800

noncomputable section
namespace w439130.w660845.w437650
open NumberField Polynomial w357961
open w357961.w080701 (w702044)
open w439130.v896959 (w168457)

section Ring
variable {R : Type} [CommRing R]

def w345478 (l : ℕ) (G : R[X][X]) : R[X][X] := (l : R[X][X]) * derivative G - D.w632723 G

theorem w891709 {S : Type} [CommRing S] (f : R →+* S) {G : R[X][X]} (hG : G.Monic) (H : R[X][X]) :
    (w225675 G H).map f = w225675 (G.map (mapRingHom f)) (H.map (mapRingHom f)) := by
  have h := D.w662468 (mapRingHom f) hG H
  rw [coe_mapRingHom] at h
  exact h

theorem w727179 {S : Type} [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : v088177 a N G) : v088177 a N (G.map (mapRingHom f)) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i => by
    rw [coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)⟩

theorem w716460 {S T : Type} [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) (G : R[X][X]) :
    (G.map (mapRingHom f)).map (mapRingHom g) = G.map (mapRingHom (g.comp f)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

theorem w487785 {S : Type} [CommRing S] (f : R →+* S) (l : ℕ) (G : R[X][X]) :
    (w345478 l G).map (mapRingHom f) =
      (l : S[X][X]) * derivative (G.map (mapRingHom f)) - D.w632723 (G.map (mapRingHom f)) := by
  rw [w345478, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, derivative_map, D.w401813]

theorem w963527 {a N : ℕ} {G : R[X][X]} (hG : v088177 a N G) (i : ℕ) :
    ((derivative G).coeff i).natDegree ≤ a * (N - i) := by
  rw [coeff_derivative]
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [hc]
  exact (natDegree_mul_C_le _ _).trans ((hG.wt (i + 1)).trans (Nat.mul_le_mul_left a (by omega)))

theorem w607695 {a N : ℕ} {G : R[X][X]} (hG : v088177 a N G) (i : ℕ) :
    ((D.w632723 G).coeff i).natDegree ≤ a * (N - i) := by
  rw [D.w569746]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hG.wt i))

theorem w630170 {a N : ℕ} {G : R[X][X]} (hG : v088177 a N G) (l i : ℕ) :
    ((w345478 l G).coeff i).natDegree ≤ a * (N - i) := by
  rw [w345478, coeff_sub, ← map_natCast (C : R[X] →+* R[X][X]) l, coeff_C_mul]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (w607695 hG i))
  rw [← map_natCast (C : R →+* R[X]) l]
  exact (natDegree_C_mul_le _ _).trans (w963527 hG i)

theorem w402815 {a N : ℕ} {G : R[X][X]} (hG : v088177 a N G) (l : ℕ) :
    (w345478 l G).natDegree ≤ N := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [← map_natCast (C : R[X] →+* R[X][X]) l]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
  · exact (D.w759515.w632723 (A := N) (T := a * N) ⟨hG.deg.le, fun i => (hG.wt i).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩).1

theorem w961842 {K : Type} [Field K] (ψ : R →+* K) (P : R[X]) {n : ℕ} (hP : P.natDegree ≤ n) (m : ℕ)
    (x w : R) (hw : ψ w ≠ 0) :
    ψ (∑ j ∈ Finset.range (n + 1), P.coeff j * x ^ j * w ^ (m * (n - j))) =
      ψ w ^ (m * n) * (P.map ψ).eval (ψ x / ψ w ^ m) := by
  rw [eval_eq_sum_range' (n := n + 1) (lt_of_le_of_lt (natDegree_map_le.trans hP) (Nat.lt_succ_self n)),
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [coeff_map, map_mul, map_mul, map_pow, map_pow, div_pow, ← pow_mul]
  have hsplit : ψ w ^ (m * n) = ψ w ^ (m * (n - j)) * ψ w ^ (m * j) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj']
  rw [hsplit]
  have w554065 : ψ w ^ (m * j) ≠ 0 := pow_ne_zero _ hw
  field_simp

theorem w846209 {S σ : Type} [CommRing S] (φ : R →+* S) (g : σ → R) (P : MvPolynomial σ R) :
    φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

end Ring

section w991617
variable {F : Type} [Field F] [NumberField F]

theorem w119119 {v : 𝓞 F} {b : ℝ} (h : w168457 v ≤ b) : house (v : F) ≤ Real.exp b := by
  calc house (v : F) ≤ max 1 (house (v : F)) := le_max_right _ _
    _ = Real.exp (w168457 v) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem w212577 {v : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) : w168457 v ≤ b := by
  unfold v896959.w168457
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hb) h

theorem w137327 (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := D.w137405 x y

theorem w915336 : w168457 (1 : 𝓞 F) = 0 := by
  unfold v896959.w168457
  have h : ((1 : 𝓞 F) : F) = ((1 : ℤ) : F) := by simp
  rw [h, house_intCast]
  simp

theorem w200685 (x : 𝓞 F) (k : ℕ) : w168457 (x ^ k) ≤ k * w168457 x := by
  induction k with
  | zero => rw [pow_zero, w915336]; simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith [w137327 (x ^ k) x]

theorem w003643 {G : (𝓞 F)[X][X]} {Λ : ℝ} (h : w488775 G Λ) : D.w273311 G (Real.exp Λ) :=
  fun e => w119119 (h e.1 e.2)

theorem w967548 {G : (𝓞 F)[X][X]} {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : D.w273311 G (Real.exp Λ)) : w488775 G Λ :=
  fun i j => w212577 hΛ (h (i, j))

theorem w823058 {P : (𝓞 F)[X][X]} {B : ℝ} (n : ℕ) (hP : D.w273311 P B) :
    D.w273311 ((n : (𝓞 F)[X][X]) * P) (n * B) := by
  rintro ⟨i, j⟩
  have hc : D.w112503 ((n : (𝓞 F)[X][X]) * P) (i, j) = (n : 𝓞 F) * D.w112503 P (i, j) := by
    unfold D.w112503
    rw [← map_natCast (C : (𝓞 F)[X] →+* (𝓞 F)[X][X]) n, coeff_C_mul, ← map_natCast (C : 𝓞 F →+* (𝓞 F)[X]) n,
      coeff_C_mul]
  rw [hc]
  have h1 : (((n : 𝓞 F) * D.w112503 P (i, j) : 𝓞 F) : F) = ((n : ℤ) : F) * ((D.w112503 P (i, j) : 𝓞 F) : F) := by
    push_cast; rfl
  rw [h1]
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, show ((|(n : ℤ)| : ℤ) : ℝ) = (n : ℝ) by simp]
  exact mul_le_mul_of_nonneg_left (hP (i, j)) (Nat.cast_nonneg n)

theorem w577395 {a N l : ℕ} {G : (𝓞 F)[X][X]} {Λ : ℝ} (hG : v088177 a N G) (hB : w488775 G Λ)
    (hl : Real.log (l + 1) ≤ Λ) (ha : 1 ≤ a) (hN : 2 ≤ N) :
    w488775 (w345478 l G) (2 * Λ + v929462 a N 1) ∧ w488775 (derivative G) (2 * Λ + v929462 a N 1) ∧
      w488775 G (2 * Λ + v929462 a N 1) := by
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : v929462 a N 1 = 30 * a * N ^ 2 := by simp [v929462]
  have w285842 : (N : ℝ) ≤ v929462 a N 1 := by rw [hb]; nlinarith
  have w983168 : ((a * N : ℕ) : ℝ) ≤ v929462 a N 1 := by push_cast; rw [hb]; nlinarith
  have w055743 : 0 ≤ v929462 a N 1 := by rw [hb]; positivity
  have hbe : v929462 a N 1 ≤ Real.exp (v929462 a N 1) := by linarith [Real.add_one_le_exp (v929462 a N 1)]
  have w400209 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have w065503 : (l : ℝ) + 1 ≤ Real.exp Λ := by
    have := Real.exp_le_exp.2 hl
    rwa [Real.exp_log (by positivity)] at this
  have w354342 : Real.exp (2 * Λ + v929462 a N 1) = Real.exp Λ * Real.exp Λ * Real.exp (v929462 a N 1) := by
    rw [two_mul, Real.exp_add, Real.exp_add]
  have w827815 : 0 ≤ 2 * Λ + v929462 a N 1 := by linarith
  have hC := w003643 hB
  have w046396 : D.w759515 N (a * N) G :=
    ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩
  have w188932 := D.w273311.v367928 w046396 hC
  have w958299 := D.w273311.w632723 w046396 hC
  have hH := (w823058 l w188932).v121055 w958299
  have w148147 : 1 ≤ Real.exp (v929462 a N 1) := Real.one_le_exp w055743
  have w076856 : 0 ≤ Real.exp Λ := (Real.exp_pos Λ).le
  refine ⟨w967548 w827815 (hH.mono ?_), w967548 w827815 (w188932.mono ?_), w967548 w827815 (hC.mono ?_)⟩
  · rw [w354342]
    have h1 : (l : ℝ) * (N * Real.exp Λ) + ((a * N : ℕ) : ℝ) * Real.exp Λ ≤ ((l : ℝ) + 1) * v929462 a N 1 * Real.exp Λ := by
      have w308160 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith [mul_le_mul_of_nonneg_left w285842 w308160]
    have h2 : ((l : ℝ) + 1) * v929462 a N 1 * Real.exp Λ ≤ Real.exp Λ * Real.exp (v929462 a N 1) * Real.exp Λ := by
      gcongr
    linarith
  · rw [w354342]
    have : (N : ℝ) ≤ Real.exp Λ * Real.exp (v929462 a N 1) := by nlinarith
    nlinarith
  · rw [w354342]
    nlinarith

end w991617

section Reduction
variable {F : Type} [Field F] [NumberField F]

theorem w165927 {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : D.w933866 (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, w573381⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : w702044 p) = 0 := by
    have := congrArg (D.w933866.comp σ) w573381
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (w702044 p) p] at h1
  exact Int.natCast_dvd.2 h1

end Reduction

theorem w575994 {c e Λ L w043933 : ℝ} (hc : 4 ≤ c) (he : 1 ≤ e) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (w569935 : w043933 = (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c))) :
    50 * e * (c + 1) ^ 2 * (1 + w043933) + (30 * c * e) ^ 10 * (1 + Λ) + e * L + e * L + e * Λ +
      e * (w043933 + c * L + (c + 1)) ≤ (30 * c * e) ^ 12 * (1 + Λ) + 30 * c * e * L := by
  have hb1 : 30 * c ≤ 30 * c * e := by nlinarith
  have w758808 : e ≤ 30 * c * e := by nlinarith
  have hc1 : c + 1 ≤ 30 * c * e := by nlinarith
  have w133888 : 120 ≤ 30 * c * e := by nlinarith
  have w671575 : 0 ≤ w043933 := by rw [w569935]; exact mul_nonneg (by positivity) (by linarith)
  have w951282 : e * L + e * L + e * (c * L) ≤ 30 * c * e * L := by
    have : 0 ≤ e * L := mul_nonneg (by linarith) hL
    nlinarith
  set b := 30 * c * e with hb
  set T := 1 + Λ with hT
  have w857782 : 1 ≤ T := by linarith
  have w055743 : 0 < b := by linarith
  have h4 : (30 * c) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by linarith) hb1 4
  have w660186 : 1 + (2 * Λ + 30 * c) ≤ 3 * b * T := by nlinarith
  have w425680 : w043933 ≤ 3 * b ^ 5 * T := by
    rw [w569935]
    calc (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c)) ≤ b ^ 4 * (3 * b * T) :=
          mul_le_mul h4 w660186 (by linarith) (by positivity)
      _ = 3 * b ^ 5 * T := by ring
  have w957859 : 1 ≤ b ^ 5 := one_le_pow₀ (by linarith)
  have w128943 : b ≤ b ^ 5 * T := by
    have : b ≤ b ^ 5 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 5 by norm_num)
    nlinarith
  have w435719 : 0 < b ^ 8 := pow_pos w055743 8
  have w270758 : 0 < b ^ 6 := pow_pos w055743 6
  have w849435 : b ^ 8 * 200 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 8 * b ^ 2 := by ring
    rw [this]
    have hb2 : 200 ≤ b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hb2 w435719.le
  have w734003 : b ^ 6 * 4 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 6 * b ^ 4 := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ b by linarith) 4
    have : (4 : ℝ) ≤ b ^ 4 := by norm_num at h2; linarith
    exact mul_le_mul_of_nonneg_left this w270758.le
  have p1 : b ≤ b ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 10 by norm_num)
  have t1 : 50 * e * (c + 1) ^ 2 * (1 + w043933) ≤ b ^ 10 * T := by
    have h1 : 1 + w043933 ≤ 4 * b ^ 5 * T := by nlinarith
    have h2 : e * (c + 1) ^ 2 ≤ b ^ 3 := by
      have : (c + 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hc1 2
      calc e * (c + 1) ^ 2 ≤ b * b ^ 2 := mul_le_mul w758808 this (by positivity) w055743.le
        _ = b ^ 3 := by ring
    calc 50 * e * (c + 1) ^ 2 * (1 + w043933) = 50 * (e * (c + 1) ^ 2) * (1 + w043933) := by ring
      _ ≤ 50 * b ^ 3 * (4 * b ^ 5 * T) := by
          apply mul_le_mul (by linarith) h1 (by linarith) (by positivity)
      _ = (b ^ 8 * 200) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right w849435 (by linarith)
  have w823203 : e * Λ ≤ b ^ 10 * T := by nlinarith
  have w748634 : e * (w043933 + (c + 1)) ≤ b ^ 10 * T := by
    have h1 : w043933 + (c + 1) ≤ 4 * b ^ 5 * T := by nlinarith
    calc e * (w043933 + (c + 1)) ≤ b * (4 * b ^ 5 * T) := mul_le_mul w758808 h1 (by linarith) w055743.le
      _ = (b ^ 6 * 4) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right w734003 (by linarith)
  have fin : 4 * (b ^ 10 * T) ≤ b ^ 12 * T := by
    have : b ^ 12 = b ^ 10 * b ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ b ^ 10 * T := by positivity
    have hb2 : 4 ≤ b ^ 2 := by nlinarith
    calc 4 * (b ^ 10 * T) ≤ b ^ 2 * (b ^ 10 * T) := mul_le_mul_of_nonneg_right hb2 h0
      _ = b ^ 10 * b ^ 2 * T := by ring
  have split : e * (w043933 + c * L + (c + 1)) = e * (w043933 + (c + 1)) + e * (c * L) := by ring
  rw [split]
  linarith

end w439130.w660845.w437650
