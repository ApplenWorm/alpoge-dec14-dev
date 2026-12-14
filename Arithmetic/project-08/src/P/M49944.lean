module
public import P.M41089
public import P.M43232

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

namespace w028040

section w397142
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w943293 (p : F[X]) : w076559 (C p) = C (derivative p) := by
  ext1 i; rw [w308303, coeff_C, coeff_C]; split_ifs <;> simp

theorem w245299 (n : ℕ) (a : F[X]) : w076559 (monomial n a) = monomial n (derivative a) := by
  ext1 i; rw [w308303, coeff_monomial, coeff_monomial]; split_ifs <;> simp

def w279328 (B R : F[X]) (E : F[X][X]) (m : ℕ) (A : F[X][X]) : F[X][X] :=
  w076559 A * (C B * C R) + derivative A * (E * C B) -
    A * (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))

def w301736 (B R : F[X]) (E A : F[X][X]) : ℕ → F[X][X]
  | 0 => A
  | m + 1 => w279328 B R E m (w301736 B R E A m)

variable {t y : K} {D : Derivation F K K}

theorem v201910 (hD : D t = 1) (p : F[X]) : D (aeval t p) = aeval t (derivative p) := by
  rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]

theorem w102466 (hD : D t = 1) (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) = (w076559 A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, w122895, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [w245299, derivative_monomial, eval₂_monomial, eval₂_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul, map_mul, map_natCast,
      v201910 hD, nsmul_eq_mul]
    ring

theorem w745594 (B R : F[X]) (m : ℕ) :
    B * R * derivative (B ^ (m + 1) * R ^ m) =
      (((m : F[X]) + 1) * (derivative B * R) + m * (B * derivative R)) * (B ^ (m + 1) * R ^ m) := by
  rcases m with _ | m
  · simp; ring
  · simp only [derivative_mul, derivative_pow, C_eq_natCast, Nat.add_sub_cancel]; push_cast; ring

theorem w530656 (hD : D t = 1) {B R : F[X]} {E A : F[X][X]} {f : K}
    (hR : aeval t R * D y = E.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)
    (hf : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) (m : ℕ) :
    aeval t (B ^ (m + 1) * R ^ m) * D^[m] f = (w301736 B R E A m).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  induction m with
  | zero => simpa [w301736] using hf
  | succ m ih =>
    have h2 := congrArg D ih
    rw [Derivation.leibniz, w102466 hD, v201910 hD, smul_eq_mul, smul_eq_mul] at h2
    have h4 := congrArg (aeval t) (w745594 B R m)
    simp only [map_mul, map_add, map_natCast, map_one] at h4
    rw [Function.iterate_succ_apply', w301736, w279328]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_natCast, eval₂_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h2 ih hR ⊢
    simp only [map_mul, map_pow] at h2 ih h4 ⊢
    linear_combination (aeval t B * aeval t R) * h2 + (aeval t B * eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y (derivative (w301736 B R E A m))) * hR -
      (D^[m] f) * h4 - (((m : K) + 1) * (aeval t (derivative B) * aeval t R) + m * (aeval t B * aeval t (derivative R))) * ih
end w397142

section Step
variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]


theorem w269708 {B R : F[X]} {E A : F[X][X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : w348821 z 1 (C B)) (hR : w348821 z 1 (C R)) (hE : w348821 z 1 E)
    (w187344 : w027929 (C B) s) (w214359 : w027929 (C R) s) (w544493 : w027929 E s)
    (hA : w348821 x N A) (dA : w027929 A d) :
    w027929 (w279328 B R E m A) (d + (s + s)) ∧
    w348821 (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (w279328 B R E m A) := by
  set L := d + (s + s) + 1 with hL
  have w502267 : w027929 (C (derivative B)) s := by rw [← w943293]; exact w512515 w187344
  have w984412 : w027929 (C (derivative R)) s := by rw [← w943293]; exact w512515 w214359
  have hB' : w348821 z (s * 1) (C (derivative B)) := by rw [← w943293]; exact hB.w076559 w187344
  have hR' : w348821 z (s * 1) (C (derivative R)) := by rw [← w943293]; exact hR.w076559 w214359
  have w069117 : w027929 (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))
      (0 + (s + s)) := by
    rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
    exact w497831 (w093034 (w271871 _) (w093034 w502267 w214359))
      (w093034 (w271871 _) (w093034 w187344 w984412))
  refine ⟨?_, ?_⟩
  · unfold w279328
    refine w375450 (w497831 (w093034 (w512515 dA) (w093034 w187344 w214359))
      (w093034 (w102493 dA) (w093034 w544493 w187344))) (w694040 (w093034 dA w069117) (by omega))
  · have t1 := (hA.w076559 dA).mul (hB.mul hR w187344 w214359) (w512515 dA) (w093034 w187344 w214359)
    have t2 := (hA.v367928 dA).mul (hE.mul hB w544493 w187344) (w102493 dA) (w093034 w544493 w187344)
    have hM : w348821 (fun p : κ × κ => z p.1 * z p.2) ((2 * m + 1) * L ^ 3)
        (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R))) := by
      rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
      refine (((hB'.mul hR w502267 w214359).v246168 (m + 1)).add ((hB.mul hR' w187344 w984412).v246168 m)).mono ?_
      calc (m + 1) * ((s + s + 1) * ((s + s + 1) * (s * 1 * 1))) + m * ((s + s + 1) * ((s + s + 1) * (1 * (s * 1))))
          ≤ (m + 1) * (L * (L * L)) + m * (L * (L * L)) := by gcongr <;> omega
        _ = (2 * m + 1) * L ^ 3 := by ring
    have w823203 := hA.mul hM dA w069117
    unfold w279328
    refine ((t1.add t2).v121055 w823203).mono ?_
    calc (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (0 + (s + s)) + 1) * ((d + (0 + (s + s)) + 1) * (N * ((2 * m + 1) * L ^ 3)))
        ≤ L * (L * (L * N * (L * (L * 1)))) + L * (L * (L * N * (L * (L * 1)))) +
          L * (L * (N * ((2 * m + 1) * L ^ 3))) := by gcongr <;> omega
      _ = (2 * m + 3) * L ^ 5 * N := by ring
end Step

section Iterate
variable {F : Type} [Field F] [NumberField F]
open Height

def w499129 (g s : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * w499129 g s m

omit [NumberField F] in
theorem w743180 {ι κ : Type} [Fintype ι] [Fintype κ] {B R : F[X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : w348821 z 1 (C B)) (hR : w348821 z 1 (C R)) (w187344 : w027929 (C B) s) (w214359 : w027929 (C R) s)
    (hQ : w348821 x N (C (B ^ (m + 1) * R ^ m))) (w926911 : w027929 (C (B ^ (m + 1) * R ^ m)) d) :
    w027929 (C (B ^ (m + 1 + 1) * R ^ (m + 1))) (d + (s + s)) ∧
    w348821 (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (C (B ^ (m + 1 + 1) * R ^ (m + 1))) := by
  have e : C (B ^ (m + 1 + 1) * R ^ (m + 1)) = C (B ^ (m + 1) * R ^ m) * (C B * C R) := by
    rw [← map_mul, ← map_mul]; ring_nf
  rw [e]
  refine ⟨w093034 w926911 (w093034 w187344 w214359), (hQ.mul (hB.mul hR w187344 w214359) w926911 (w093034 w187344 w214359)).mono ?_⟩
  set L := d + (s + s) + 1 with hL
  have w831488 : 1 ≤ L := by omega
  calc L * (L * (N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) ≤ L * (L * (N * (L * (L * (1 * 1))))) := by
        gcongr <;> omega
    _ = L ^ 4 * N := by ring
    _ ≤ L ^ 5 * N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w831488 (by norm_num))
    _ ≤ (2 * m + 3) * L ^ 5 * N := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

theorem w548047 {ι₀ κ : Type} [Fintype ι₀] [Fintype κ] {B R : F[X]} {E A : F[X][X]} {g s : ℕ}
    {x₀ : ι₀ → F} {z : κ → F} (hB : w348821 z 1 (C B)) (hR : w348821 z 1 (C R)) (hE : w348821 z 1 E)
    (w187344 : w027929 (C B) s) (w214359 : w027929 (C R) s) (w544493 : w027929 E s) (hA : w348821 x₀ 1 A) (dA : w027929 A g)
    (hB₀ : w348821 x₀ 1 (C B)) (w956914 : w027929 (C B) g) (hx₀ : ∃ k, x₀ k = 1) (hz : ∃ k, z k = 1) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → F),
      Fintype.card ι = Fintype.card ι₀ * (Fintype.card κ * Fintype.card κ) ^ m ∧
      logHeight x = logHeight x₀ + m * (2 * logHeight z) ∧ (∃ k, x k = 1) ∧
      w027929 (w301736 B R E A m) (g + m * (s + s)) ∧ w348821 x (w499129 g s m) (w301736 B R E A m) ∧
      w027929 (C (B ^ (m + 1) * R ^ m)) (g + m * (s + s)) ∧
      w348821 x (w499129 g s m) (C (B ^ (m + 1) * R ^ m)) := by
  induction m with
  | zero => exact ⟨ι₀, inferInstance, x₀, by simp, by simp, hx₀, by simpa [w301736] using dA,
      by simpa [w301736, w499129] using hA, by simpa using w956914, by simpa [w499129] using hB₀⟩
  | succ m ih =>
    obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, w353675, w106705, w926911, hQ⟩ := ih
    obtain ⟨w776711, w881811⟩ := hz
    have st := w269708 (m := m) hB hR hE w187344 w214359 w544493 w106705 w353675
    have sq := w743180 hB hR w187344 w214359 hQ w926911
    refine ⟨ι × (κ × κ), inferInstance, fun p => x p.1 * (z p.2.1 * z p.2.2), ?_, ?_,
      ⟨(k, (w776711, w776711)), by simp [hk, w881811]⟩, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_prod, hcard, pow_succ]; ring
    · have hx0 : x ≠ 0 := fun h => by simp [h] at hk
      have w333658 : z ≠ 0 := fun h => by simp [h] at w881811
      have hw0 : (fun q : κ × κ => z q.1 * z q.2) ≠ 0 := fun h => by
        have := congrFun h (w776711, w776711); simp [w881811] at this
      rw [logHeight_fun_mul_eq hx0 hw0, logHeight_fun_mul_eq w333658 w333658, hh]; push_cast; ring
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact st.1
    · simpa [w301736, w499129, show g + m * (s + s) + (s + s) + 1 = g + m * (s + s) + (s + s) + 1 from rfl,
        mul_assoc] using st.2
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact sq.1
    · simpa [w499129, mul_assoc] using sq.2
end Iterate
theorem w336059 (g s : ℕ) (m : ℕ) : w499129 g s m ≤ (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
  induction m with
  | zero => simp [w499129]
  | succ m ih =>
    simp only [w499129]
    have hf : (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by
      calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ (3 * (m + 2)) * ((m + 2) * (g + 2 * s + 1)) ^ 5 := by
            gcongr
            · omega
            · nlinarith
        _ = 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by ring
    have hm : (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
      gcongr; omega
    calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * w499129 g s m
        ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) * (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m :=
          Nat.mul_le_mul hf (ih.trans hm)
      _ = _ := by ring

theorem w558494 (g s : ℕ) : ∀ m, 1 ≤ w499129 g s m
  | 0 => le_rfl
  | m + 1 => by
    simp only [w499129]; have := w558494 g s m
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end w028040

open w028040

def w826187 (g c : ℕ) : ℕ := 100 * (g + c + 1) ^ 5

private lemma w180788 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma w458909 {F : Type} [Field F] [NumberField F] (p : F[X]) {b : ℝ} (h0 : 0 ≤ b)
    (hp : ∀ j, ht (p.coeff j) ≤ b) (i j : ℕ) : ht (((C p).coeff i).coeff j) ≤ b := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [coeff_C_zero]; exact hp j
  · rw [coeff_C_of_ne_zero hi]; simpa [w180788] using h0

private lemma w242273 (g c m : ℕ) : g + m * ((g + c) + (g + c)) ≤ w826187 g c * (m + 1) := by
  unfold w826187
  have h : g + c + 1 ≤ (g + c + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  nlinarith [Nat.mul_le_mul_right (m + 1) h]

private lemma w422592 {w413510 H L m c1 c2 w915672 : ℝ} (hS1 : 1 ≤ w413510) (hH : 0 ≤ H) (w262360 : 0 ≤ L) (hm0 : 0 ≤ m)
    (h1 : c1 ≤ 3 * w413510 ^ 2 + m * (16 * w413510 ^ 4)) (h2 : c2 ≤ m * (3 + 6 * L + 15 * w413510))
    (h3 : w915672 ≤ 2 * w413510 ^ 2 * H + m * (6 * w413510 ^ 3 * (1 + H))) :
    c1 + c2 + w915672 ≤ 100 * w413510 ^ 5 * (m + 1) * (1 + H + L) := by
  have p2 : w413510 ^ 2 ≤ w413510 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have w042049 : w413510 ^ 3 ≤ w413510 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have w182631 : w413510 ^ 4 ≤ w413510 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have p1 : w413510 ≤ w413510 ^ 5 := by simpa using pow_le_pow_right₀ hS1 (by norm_num : 1 ≤ 5)
  have p0 : 1 ≤ w413510 ^ 5 := one_le_pow₀ hS1
  have w087246 : m * w413510 ^ 4 ≤ m * w413510 ^ 5 := mul_le_mul_of_nonneg_left w182631 hm0
  have w105579 : m * w413510 ≤ m * w413510 ^ 5 := mul_le_mul_of_nonneg_left p1 hm0
  have w358612 : m * w413510 ^ 3 ≤ m * w413510 ^ 5 := mul_le_mul_of_nonneg_left w042049 hm0
  have w862949 : m * 1 ≤ m * w413510 ^ 5 := mul_le_mul_of_nonneg_left p0 hm0
  have w343697 : (m * L) * 1 ≤ (m * L) * w413510 ^ 5 := mul_le_mul_of_nonneg_left p0 (mul_nonneg hm0 w262360)
  have w330112 : w413510 ^ 2 * H ≤ w413510 ^ 5 * H := mul_le_mul_of_nonneg_right p2 hH
  have w622047 : (m * H) * w413510 ^ 3 ≤ (m * H) * w413510 ^ 5 := mul_le_mul_of_nonneg_left w042049 (mul_nonneg hm0 hH)
  have r1 : 0 ≤ w413510 ^ 5 * L := by positivity
  have r2 : 0 ≤ m * H * w413510 ^ 5 := by positivity
  have w080042 : 0 ≤ w413510 ^ 5 * H := by positivity
  have w773159 : 0 ≤ m * w413510 ^ 5 := by positivity
  have w126696 : 0 ≤ m * L * w413510 ^ 5 := by positivity
  have w884570 : 0 ≤ w413510 ^ 5 := by positivity
  linarith

theorem w826315 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {D : Derivation F K K} (hD : D t = 1) {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (hf : v208099 F t y g H f)
    (hy : v208099 F t y c (c * (1 + H)) (D y)) (m : ℕ) :
    v208099 F t y (w826187 g c * (m + 1)) (w826187 g c * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f) := by
  classical
  obtain ⟨A, B, hB0, dA, w187344, w318764, w081617, hfe⟩ := hf
  obtain ⟨E, R, w221876, w544493, w214359, w515585, hRh, w446436⟩ := hy
  set s := g + c with hs
  have w982666 : w027929 (C B) g := w007160 w187344
  have w354855 : ∀ k, w027929 (![A, C B] k) g := by intro k; fin_cases k <;> simpa
  have w775185 : ∀ k, w027929 (![E, C B, C R] k) s := by
    intro k; fin_cases k
    · exact w694040 w544493 (by omega)
    · exact w694040 w982666 (by omega)
    · exact w694040 (w007160 w214359) (by omega)
  have hA := w395975 ![A, C B] w354855 0
  have hB₀ := w395975 ![A, C B] w354855 1
  have hE := w395975 ![E, C B, C R] w775185 0
  have hB := w395975 ![E, C B, C R] w775185 1
  have hR := w395975 ![E, C B, C R] w775185 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hA hB₀ hE hB hR
  obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, w353675, w106705, w926911, hQ⟩ := w548047 hB hR hE (w775185 1) (w775185 2) (w775185 0) hA dA
    hB₀ w982666 ⟨none, rfl⟩ ⟨none, rfl⟩ m
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set w413510 : ℝ := (s : ℝ) + 1 with w612204
  have hS1 : 1 ≤ w413510 := by simp [w612204]
  set L := Real.log ((m : ℝ) + 1) with w842274
  have w262360 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hg : (g : ℝ) + 1 ≤ w413510 := by simp [w612204, hs]
  have hc : (c : ℝ) + 1 ≤ w413510 := by simp [w612204, hs]
  have hc1 : Real.log (Fintype.card ι) ≤ 3 * w413510 ^ 2 + m * (16 * w413510 ^ 4) := by
    rw [hcard]
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (0 : ℝ) < 2 * ((g + 1) * (g + 1)) + 1 := by positivity
    have h2 : (0 : ℝ) < (3 * ((s + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) := by positivity
    rw [Real.log_mul h1.ne' (pow_pos h2 m).ne', Real.log_pow]
    have e1 := Real.log_le_self h1.le
    have e2 := Real.log_le_self h2.le
    have w694113 : 2 * (((g : ℝ) + 1) * (g + 1)) + 1 ≤ 3 * w413510 ^ 2 := by nlinarith
    have w033666 : (3 * (((s : ℝ) + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) ≤ 16 * w413510 ^ 4 := by
      rw [← w612204]; nlinarith [pow_le_pow_left₀ zero_le_one hS1 2]
    nlinarith
  have w009678 : Real.log (w499129 g s m) ≤ m * (3 + 6 * L + 15 * w413510) := by
    have hb := w336059 g s m
    have hb1 := w558494 g s m
    have hpos : (0 : ℝ) < 3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5 := by positivity
    calc Real.log (w499129 g s m) ≤ Real.log ((3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5) ^ m) := by
          apply Real.log_le_log (by exact_mod_cast hb1)
          exact_mod_cast hb
      _ = m * (Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1)) := by
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ m * (3 + 6 * L + 15 * w413510) := by
          have e1 : Real.log 3 ≤ 3 := (Real.log_le_self (by norm_num)).trans le_rfl
          have e2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ (g : ℝ) + 2 * s + 1)
          have w694113 : (g : ℝ) + 2 * s + 1 ≤ 3 * w413510 := by simp [w612204, hs]; nlinarith
          have : Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1) ≤ 3 + 6 * L + 15 * w413510 := by linarith
          exact mul_le_mul_of_nonneg_left this hm0
  have w270241 : ∀ k i j, ht (((![E, C B, C R] k).coeff i).coeff j) ≤ (c + 1) * (1 + H) := by
    intro k i j
    have w702812 : (c : ℝ) * (1 + H) ≤ (c + 1) * (1 + H) := by nlinarith
    have w837062 : H ≤ (c + 1) * (1 + H) := by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    have h0 : (0 : ℝ) ≤ (c + 1) * (1 + H) := by positivity
    fin_cases k
    · exact (w515585 i j).trans w702812
    · exact w458909 B h0 (fun j => (w081617 j).trans w837062) i j
    · exact w458909 R h0 (fun j => (hRh j).trans w702812) i j
  have hx0 : ∀ k i j, ht (((![A, C B] k).coeff i).coeff j) ≤ H := by
    intro k i j
    fin_cases k
    · exact w318764 i j
    · exact w458909 B hH w081617 i j
  have hc3 : Height.logHeight x / finrank ℚ F ≤ 2 * w413510 ^ 2 * H + m * (6 * w413510 ^ 3 * (1 + H)) := by
    have a1 := w531337 ![A, C B] g hx0
    have a2 := w531337 ![E, C B, C R] s w270241
    rw [hh, add_div, mul_div_assoc, mul_div_assoc]
    push_cast at a1 a2
    have w747348 : 2 * ((g : ℝ) + 1) ^ 2 * H ≤ 2 * w413510 ^ 2 * H := by gcongr
    have w583709 : 2 * (3 * ((s : ℝ) + 1) ^ 2 * ((c + 1) * (1 + H))) ≤ 6 * w413510 ^ 3 * (1 + H) := by
      rw [← w612204]
      have : w413510 ^ 2 * ((c + 1) * (1 + H)) ≤ w413510 ^ 2 * (w413510 * (1 + H)) := by gcongr
      nlinarith
    have w462446 : 2 * (Height.logHeight (w520262 ![E, C B, C R] s) / finrank ℚ F) ≤ 6 * w413510 ^ 3 * (1 + H) := by linarith
    have w810668 := mul_le_mul_of_nonneg_left w462446 hm0
    linarith
  have hbound : ∀ u, w404837 x (w499129 g s m) u →
      ht u ≤ (w826187 g c : ℝ) * ((m : ℝ) + 1) * (1 + H + L) := by
    intro u hu
    refine (w157451 (w558494 g s m) hk hu).trans ?_
    have hP : (w826187 g c : ℝ) = 100 * w413510 ^ 5 := by simp [w826187, w612204, hs]
    rw [hP]
    exact w422592 hS1 hH w262360 hm0 hc1 w009678 hc3
  refine ⟨w301736 B R E A m, B ^ (m + 1) * R ^ m, mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ w221876), ?_, ?_,
    fun i j => ?_, fun j => ?_, w530656 hD w446436 hfe m⟩
  · exact w694040 w353675 (w242273 g c m)
  · have := w926911.2 0
    rw [coeff_C_zero] at this
    exact this.trans (w242273 g c m)
  · exact hbound _ (w106705 i j)
  · have := hQ 0 j
    rw [coeff_C_zero] at this
    exact hbound _ this

end w387988.w897473
