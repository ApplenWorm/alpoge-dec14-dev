import P.M73278

noncomputable section
namespace w439130.w660845
open Polynomial
open D (w101995 w330585 w654877 w672347 v409239)

namespace w817677

section
variable {K : Type} [Field K]

theorem w700266 (a : ℕ) (h : K[X]) : w654877 a (h.natDegree : ℤ) (C h : K[X][X]) := by
  intro i hi
  rcases i with _ | i
  · simp
  · simp at hi

theorem w825072 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u) (k : ℕ) : w654877 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using w700266 a (1 : K[X])
  | succ k ih =>
    rw [pow_succ]
    have := (D.w863053 K a).1 _ _ _ _ ih hu
    push_cast
    convert this using 1
    ring

theorem w039987 (a N p n : ℕ) (v : Fin 3) :
    (lead (K := K) p n v).IsWeightedHomogeneous (w499190 (w831172 a N) p) (p * (w831172 a N v + 1)) := by
  unfold lead
  have hX : ∀ (u : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X u : w101995 K) ^ k).IsWeightedHomogeneous
      (w499190 (w831172 a N) p) (k * w499190 (w831172 a N) p u) := fun u k => (MvPolynomial.isWeightedHomogeneous_X K _ u).pow k
  have wt : ∀ {φ : w101995 K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (w499190 (w831172 a N) p) m →
      φ.IsWeightedHomogeneous (w499190 (w831172 a N) p) m' := fun h hφ => h ▸ hφ
  rw [← map_natCast (MvPolynomial.C : K →+* w101995 K) n, ← pow_one (MvPolynomial.X (v, 1) : w101995 K),
    ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : w101995 K)]
  exact (wt (by simp [w499190, w831172]; ring) ((hX (2, 0) p).mul (hX (v, 1) 1))).sub
    (wt (by simp [w499190, w831172]; ring) (((MvPolynomial.isWeightedHomogeneous_C _ _).mul (hX (v, 0) p)).mul (hX (2, 1) 1)))

theorem w518212 {a N : ℕ} {n : ℤ} {G u h : K[X][X]} (hG : G.Monic) (hd : G.natDegree = N) (hw : w654877 a (a * N) G)
    (hu : w654877 a n u) (hh : u = G * h) : w654877 a (n - a * N) h := by
  have := ((D.w863053 K a).2.2.2.2.2.1 N n G u hG hd hw hu).2
  rwa [hh, Polynomial.mul_divByMonic_cancel_left _ hG] at this

end

end w817677

open w817677 in
set_option maxHeartbeats 1000000 in
theorem w871431 : w817677 := by
  intro p _ K _ _ a N G b Δ C0 hA hC hp q qs w020806 ρ R R' w898539 hq hqs hqt hρ h1 h2 h3
  obtain ⟨hR, hR'⟩ := w898539
  have w350689 := hA.a1
  have hmonic := hA.monic
  have w795580 := hA.deg
  have hwG := hA.w289551
  have hwc := hA.w127315
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by have := hA.N2; omega⟩
  set δ := Δ.natDegree with hδ
  set k := w456038 p (n + 2) with hk
  set o := v407895 p (n + 2) with ho
  have w221092 : D.w601201 p a (n + 2) = p * (a * (n + 2) + 2) := rfl
  have w188873 : w601201 p a (n + 2) = p * (a * (n + 2) * (n + 1) + a + 2) := by simp [w601201]
  have hom' : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by
    have h5 := Nat.div_add_mod (p + 2 * (n + 2) - 1) (2 * (n + 2))
    have w911673 := Nat.mod_lt (p + 2 * (n + 2) - 1) (show 2 * (n + 2) > 0 by omega)
    have h7 : o = p + (p + 2 * (n + 2) - 1) / (2 * (n + 2)) := rfl
    have w376869 : p + 2 * (n + 2) - 1 = p + 2 * n + 3 := by omega
    rw [h7]
    rw [w376869] at h5 w911673 ⊢
    generalize (p + 2 * n + 3) / (2 * (n + 2)) = q0 at h5 ⊢
    generalize (p + 2 * n + 3) % (2 * (n + 2)) = w575353 at h5 w911673
    nlinarith
  have hap : a * (n + 2) ≤ p := by nlinarith
  set w692716 := w601201 p a (n + 2) with w785712
  set E := 2 * (n + 2) * (a * (n + 2)) with hE
  set M := 2 * (n + 2) * (p * δ) + 2 * (n + 2) * w692716 with hM
  have w075710 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * w692716 := by rw [w188873]; ring_nf; omega
  have w645561 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * w692716 := by rw [w188873]; ring_nf; omega
  have hh := Nat.mul_le_mul_right (a * (n + 2) * (n + 2)) hp1
  have w918341 : E + p * (2 * (n + 2) * a + 1) ≤ M := by rw [hM, hE, w188873]; ring_nf at hh ⊢; omega
  have w144187 : E + p * (2 * (n + 2) + 1) ≤ M := by rw [hM, hE, w188873]; ring_nf at hh ⊢; omega
  have w808681 : p + p * E ≤ M := by rw [hM, hE, w188873]; ring_nf; omega
  have w420364 : 2 * (n + 2) * a ≤ E := by rw [hE]; nlinarith
  have w844369 : 2 * (n + 2) ≤ E := by rw [hE]; nlinarith
  have hpz : (1 : ℤ) ≤ p := by exact_mod_cast hp1
  have w852336 : (1 : ℤ) ≤ a := by exact_mod_cast w350689
  have hnz : (0 : ℤ) ≤ n := by positivity
  have w035517 : (0 : ℤ) ≤ δ := by positivity
  have w881811 : (0 : ℤ) ≤ k := by positivity
  have w774830 : (p : ℤ) * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by exact_mod_cast hom'
  have w339183 : (a : ℤ) * (n + 2) ≤ p := by exact_mod_cast hap
  have w030409 : ((D.w601201 p a (n + 2) : ℕ) : ℤ) = p * (a * (n + 2) + 2) := by rw [w221092]; push_cast; ring
  have w108895 : ((w692716 : ℕ) : ℤ) = p * (a * (n + 2) * (n + 1) + a + 2) := by rw [w188873]; push_cast; ring
  have hpa : (0 : ℤ) ≤ p * a * n := by positivity
  have w786120 : (0 : ℤ) ≤ p * δ := by positivity
  have m1 : (0 : ℤ) ≤ p * a * (n + 2) * n := by positivity
  have w066881 : (0 : ℤ) ≤ p * a := by positivity
  have w258653 : (0 : ℤ) ≤ p * a * (n + 2) * (n + 1) := by positivity
  have w143224 : (0 : ℤ) ≤ o := by positivity
  obtain ⟨hmul, w081924, hmono, hdt, w197245, -, -, -⟩ := D.w863053 K a
  have w874692 : w654877 a ((p * δ : ℕ) : ℤ) (C (Δ ^ p)) := by
    have := w700266 a (Δ ^ p)
    rwa [natDegree_pow] at this
  have hg : w654877 a (a * (n + 2 : ℕ) - a) (derivative G) := w197245 _ _ hwG
  have hgt : w654877 a (a * (n + 2 : ℕ) - 1) (v409239 G) := hdt _ _ hwG
  obtain ⟨k1', w578897⟩ := h1
  obtain ⟨w119288, w053627⟩ := h2
  obtain ⟨w771312, w809222⟩ := h3
  have w247127 : w654877 a (((p * δ : ℕ) : ℤ) + w692716 - a * (n + 2 : ℕ)) k1' := by
    refine w518212 hmonic w795580 hwG (w081924 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ w874692 hq))
      (w081924 _ _ _ (hmono _ _ _ ?_ hR) (hmono _ _ _ ?_ (hmul _ _ _ _ hwc hρ))).1).2 w578897
    · rw [w030409, w108895]; push_cast; linarith
    · rw [w108895]; push_cast; linarith
    · rw [w108895]; push_cast; linarith
  have w187560 : w654877 a (((p * δ : ℕ) : ℤ) + w692716 - (a + 1) * p - a * (n + 2 : ℕ)) w119288 := by
    refine w518212 hmonic w795580 hwG (w081924 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ w874692 hqs))
      (hmono _ _ _ ?_ (hmul _ _ _ _ (w825072 hg p) hρ))).2 w053627
    · rw [w030409, w108895]; push_cast; linarith
    · rw [w108895]; push_cast; linarith
  have w850106 : w654877 a (((p * δ : ℕ) : ℤ) + w692716 - 2 * p - a * (n + 2 : ℕ)) w771312 := by
    refine w518212 hmonic w795580 hwG (w081924 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ w874692 hqt))
      (w081924 _ _ _ (hmono _ _ _ ?_ hR') (hmono _ _ _ ?_ (hmul _ _ _ _ (w825072 hgt p) hρ))).1).2 w809222
    · rw [w030409, w108895]; push_cast; linarith
    · rw [w108895]; push_cast; linarith
    · rw [w108895]; push_cast; linarith
  have w979581 : D.w601201 p a (n + 2) ≤ w692716 := by rw [w221092, w188873]; ring_nf; omega
  have w023321 : (2 : ℤ) * (n + 2) * (D.w601201 p a (n + 2) : ℕ) ≤ 2 * (n + 2) * (w692716 : ℕ) := by
    have := Nat.mul_le_mul_left (2 * (n + 2)) w979581
    exact_mod_cast this
  have hnp : (0 : ℤ) ≤ n * p := by positivity
  set ι := algebraMap (w101995 K) (w046834 K) with hι
  set W := ι (MvPolynomial.X (2, 0)) with w591657
  have hW : W ≠ 0 := w905106 (2, 0)
  set τ := ι (MvPolynomial.X (0, 0)) / W ^ (2 * (n + 2)) with hτ
  set σ := ι (MvPolynomial.X (1, 0)) / W ^ (2 * (n + 2) * a) with hσ
  obtain ⟨χ, w153302⟩ : ∃ χ : K[X][X] →+* w046834 K, χ = (Polynomial.evalRingHom τ).comp
      ((Polynomial.evalRingHom (Polynomial.C σ)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (ι.comp MvPolynomial.C)))) := ⟨_, rfl⟩
  have hχ : ∀ {e : ℕ} {m : ℤ} {u : K[X][X]}, w654877 a m u → 2 * ((n + 2 : ℕ) : ℤ) * m ≤ e →
      ι (hom a (n + 2) e u) = W ^ e * χ u := fun hu he => by
    rw [w153302]
    exact w685908 ι hu he hW
  have r1 : χ (C Δ) ^ p * χ q - (χ R + χ (w781207 C0) * χ ρ) = χ G * χ k1' := by
    have := congrArg χ w578897
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have r2 : χ (C Δ) ^ p * χ qs - χ (derivative G) ^ p * χ ρ = χ G * χ w119288 := by
    have := congrArg χ w053627
    simp only [map_sub, map_mul, map_pow] at this
    exact this
  have w080042 : χ (C Δ) ^ p * χ w020806 - (χ R' + χ (v409239 G) ^ p * χ ρ) = χ G * χ w771312 := by
    have := congrArg χ w809222
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have w547309 : ι (w330585 K (w857822 a (n + 2) G)) = W ^ E * χ G := by
    rw [w245879]
    exact hχ hwG (le_of_eq (by push_cast [hE]; ring))
  set L1 := lead (K := K) p (2 * (n + 2) * a) 1 with w966610
  set w763331 := lead (K := K) p (2 * (n + 2)) 0 with w525469
  set S1 := ι L1 / W ^ (p * (2 * (n + 2) * a + 1)) with hS1
  set T1 := ι w763331 / W ^ (p * (2 * (n + 2) + 1)) with w857782
  set w844658 := ι (w352017 p a (n + 2) G C0) / W ^ (p * E) with hV1
  set v1 := ι (MvPolynomial.X (2, 1)) / W ^ p with hv1
  have w256982 : ι L1 = W ^ (p * (2 * (n + 2) * a + 1)) * S1 := by rw [hS1]; field_simp
  have w916414 : ι w763331 = W ^ (p * (2 * (n + 2) + 1)) * T1 := by rw [w857782]; field_simp
  have w332684 : ι (w352017 p a (n + 2) G C0) = W ^ (p * E) * w844658 := by rw [hV1]; field_simp
  have w501216 : ι (MvPolynomial.X (2, 1)) = W ^ p * v1 := by rw [hv1]; field_simp
  have w904687 : MvPolynomial.X (2, 0) ^ p * w352017 p a (n + 2) G C0 - (E : w101995 K) * MvPolynomial.X (2, 1) *
      w330585 K (w857822 a (n + 2) G) ^ p = MvPolynomial.X (2, 0) ^ p * w330585 K C0 +
        w330585 K (MvPolynomial.pderiv 1 (w857822 a (n + 2) G)) ^ p * L1 +
        w330585 K (MvPolynomial.pderiv 0 (w857822 a (n + 2) G)) ^ p * w763331 :=
    w403090 C0 (w419719 (by exact_mod_cast hwG))
  have w819175 : w330585 K C0 = hom a (n + 2) (p * E) (w781207 C0) :=
    w810369 hC.hom hwc (le_of_eq (by push_cast [hE]; ring))
  rw [w819175, w321229, w331710] at w904687
  have w888272 := congrArg ι w904687
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at w888272
  have w237665 : 2 * (n + 2) * a ≤ 2 * (n + 2) * (a * (n + 2)) := w420364
  have w690885 : 2 * (n + 2) ≤ 2 * (n + 2) * (a * (n + 2)) := w844369
  rw [w547309, hχ (e := p * E) hwc (le_of_eq (by push_cast [hE]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a) hg (le_of_eq (by push_cast [Nat.cast_sub w237665]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2)) hgt (le_of_eq (by push_cast [Nat.cast_sub w690885]; ring)),
    w256982, w916414, w332684, w501216] at w888272
  have w682378 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a)) ^ p * W ^ (p * (2 * (n + 2) * a + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) * a + r := ⟨_, (Nat.add_sub_cancel' w237665).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have w276609 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2))) ^ p * W ^ (p * (2 * (n + 2) + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) + r := ⟨_, (Nat.add_sub_cancel' w690885).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have w035673 : w844658 - (E : w046834 K) * v1 * χ G ^ p =
      χ (w781207 C0) + χ (derivative G) ^ p * S1 + χ (v409239 G) ^ p * T1 := by
    apply mul_left_cancel₀ (pow_ne_zero (p + p * E) hW)
    linear_combination w888272 + χ (derivative G) ^ p * S1 * w682378 + χ (v409239 G) ^ p * T1 * w276609
  have w414620 : E ≤ M := by omega
  have w674822 : p * (2 * (n + 2) * a + 1) ≤ M - E := by omega
  have w425761 : p * (2 * (n + 2) + 1) ≤ M - E := by omega
  have w098803 : p * (2 * (n + 2) + 1) ≤ M := by omega
  have w538171 : p * E ≤ M := by omega
  have w910473 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * w601201 p a (n + 2) := w075710
  have w339122 : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * w601201 p a (n + 2) := w645561
  have w030490 : (2 : ℤ) * (n + 2) * (D.w601201 p a (n + 2) : ℕ) ≤ 2 * (n + 2) * ((w601201 p a (n + 2) : ℕ) : ℤ) := w023321
  have hnk : (0 : ℤ) ≤ n * k := by positivity
  have w324329 : (0 : ℤ) ≤ (w692716 : ℕ) := by positivity
  have w623640 : (0 : ℤ) ≤ n * (w692716 : ℕ) := by positivity
  have hb1 : (0 : ℤ) ≤ 2 * (n + 2) * (p * a * (n + 2) * n + p * a + p - a * (n + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have w729349 : 2 * ((n + 2 : ℕ) : ℤ) * (D.w601201 p a (n + 2) : ℕ) ≤ ((2 * (n + 2) * w601201 p a (n + 2) : ℕ) : ℤ) := by
    push_cast; linarith
  have w042546 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.w601201 p a (n + 2) : ℕ) : ℤ) - (a + 1) * p) ≤
      ((2 * (n + 2) * w601201 p a (n + 2) - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub w910473]; linarith
  have w908434 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.w601201 p a (n + 2) : ℕ) : ℤ) - 2 * p) ≤
      ((2 * (n + 2) * w601201 p a (n + 2) - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub w339122]; linarith
  have w229224 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) ≤ (M : ℕ) := by
    rw [hM]; push_cast; linarith
  have w111335 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) ≤ ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub w098803]; rw [hM]; push_cast; linarith
  have c1 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + w692716 - a * (n + 2 : ℕ)) ≤ ((M - E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub w414620]; rw [hM, hE]; push_cast; linarith
  have c2 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + w692716 - (a + 1) * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub w414620, Nat.cast_sub w674822]; rw [hM, hE]; push_cast; linarith
  have w915672 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + w692716 - 2 * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub w414620, Nat.cast_sub w425761]; rw [hM, hE]; push_cast; linarith
  have w963270 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤ ((M - p * E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub w538171]; rw [hM, hE, w188873]; push_cast; linarith
  have w957477 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤
      ((M - p - p * E : ℕ) : ℤ) := by
    rw [Nat.sub_sub]; push_cast [Nat.cast_sub w808681]; rw [hM, hE, w188873]; push_cast; linarith
  set w492572 := w330585 K (w857822 a (n + 2) G) with w285343
  set w584018 := w352017 p a (n + 2) G C0 with w515076
  have w951282 : ι (hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * w276576 p a (n + 2) q qs w020806) =
      W ^ M * (χ (C Δ) ^ p * (χ q + χ qs * S1 + χ w020806 * T1)) := by
    simp only [w276576, map_mul, map_add, map_pow]
    rw [hχ (e := 2 * (n + 2) * δ) (w700266 a Δ) (le_of_eq (by push_cast; ring)),
      hχ (e := 2 * (n + 2) * w601201 p a (n + 2)) hq w729349,
      hχ (e := 2 * (n + 2) * w601201 p a (n + 2) - p * (2 * (n + 2) * a + 1)) hqs w042546,
      hχ (e := 2 * (n + 2) * w601201 p a (n + 2) - p * (2 * (n + 2) + 1)) hqt w908434, w256982, w916414]
    have w524152 : (W ^ (2 * (n + 2) * δ)) ^ p * W ^ (2 * (n + 2) * w601201 p a (n + 2)) = W ^ M := by
      rw [hM, w785712, ← pow_mul, ← pow_add]; ring_nf
    have w733864 := pow_sub_mul_pow W w910473
    have w785716 := pow_sub_mul_pow W w339122
    linear_combination χ (C Δ) ^ p * (χ q + χ qs * S1 + χ w020806 * T1) * w524152 +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ qs * S1 * w733864 +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ w020806 * T1 * w785716
  have w678029 : ι (hom a (n + 2) M R) = W ^ M * χ R := hχ hR w229224
  have w645526 : ι (hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * w763331) = W ^ M * (χ R' * T1) := by
    rw [map_mul, hχ hR' w111335, w916414]
    linear_combination χ R' * T1 * pow_sub_mul_pow W w098803
  have t1 : ι (w492572 * hom a (n + 2) (M - E) k1') = W ^ M * (χ G * χ k1') := by
    rw [map_mul, w547309, hχ w247127 c1]
    linear_combination χ G * χ k1' * pow_sub_mul_pow W w414620
  have t2 : ι (w492572 * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) w119288 * L1) =
      W ^ M * (χ G * χ w119288 * S1) := by
    rw [map_mul, map_mul, w547309, hχ w187560 c2, w256982]
    linear_combination χ G * χ w119288 * S1 * (W ^ E * pow_sub_mul_pow W w674822 + pow_sub_mul_pow W w414620)
  have w823203 : ι (w492572 * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) w771312 * w763331) =
      W ^ M * (χ G * χ w771312 * T1) := by
    rw [map_mul, map_mul, w547309, hχ w850106 w915672, w916414]
    linear_combination χ G * χ w771312 * T1 * (W ^ E * pow_sub_mul_pow W w425761 + pow_sub_mul_pow W w414620)
  have w102627 : ι (w584018 * hom a (n + 2) (M - p * E) ρ) = W ^ M * (w844658 * χ ρ) := by
    rw [map_mul, w332684, hχ hρ w963270]
    linear_combination w844658 * χ ρ * pow_sub_mul_pow W w538171
  have w128975 : ι (w492572 ^ p * ((E : w101995 K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ)) =
      W ^ M * (χ G ^ p * (E : w046834 K) * v1 * χ ρ) := by
    rw [map_mul, map_pow, w547309, map_mul, map_mul, map_natCast, w501216, hχ hρ w957477]
    have f : W ^ (M - p - p * E) * W ^ (p + p * E) = W ^ M := by rw [Nat.sub_sub]; exact pow_sub_mul_pow W w808681
    linear_combination χ G ^ p * (E : w046834 K) * v1 * χ ρ * f
  have key : hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * w276576 p a (n + 2) q qs w020806 =
      hom a (n + 2) M R + hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * w763331 +
        w492572 * hom a (n + 2) (M - E) k1' + w492572 * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) w119288 * L1 +
        w492572 * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) w771312 * w763331 + w584018 * hom a (n + 2) (M - p * E) ρ -
        w492572 ^ p * ((E : w101995 K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ) := by
    apply w754832
    rw [w951282]
    simp only [map_add, map_sub]
    rw [w678029, w645526, t1, t2, w823203, w102627, w128975]
    linear_combination W ^ M * (r1 + S1 * r2 + T1 * w080042 - χ ρ * w035673)
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : w101995 K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (w499190 (w831172 a (n + 2)) p) m →
        φ.IsWeightedHomogeneous (w499190 (w831172 a (n + 2)) p) m' := fun h hφ => h ▸ hφ
    have e1 := w145526 (K := K) p hq w729349
    have e2 := (w145526 (K := K) p hqs w042546).mul
      (w039987 (K := K) a (n + 2) p (2 * (n + 2) * a) 1)
    have w694113 := (w145526 (K := K) p hqt w908434).mul
      (w039987 (K := K) a (n + 2) p (2 * (n + 2)) 0)
    unfold w276576
    exact (e1.add (wt (by simp [w831172]; omega) e2)).add (wt (by simp [w831172]; omega) w694113)
  ·
    have w214359 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) +
        ((2 * (n + 2) * w601201 p a (n + 2) + 2 * (n + 2) * w456038 p (n + 2) : ℕ) : ℤ) ≤ (M : ℕ) := by
      rw [hM, w785712, hk]; push_cast; linarith
    have w984412 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) +
        ((2 * (n + 2) * w601201 p a (n + 2) + 2 * (n + 2) * w456038 p (n + 2) : ℕ) : ℤ) ≤
          ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub w098803]; rw [hM, w785712, hk]; push_cast; linarith
    obtain ⟨A, hA'⟩ := w141226 (K := K) hR w214359
    obtain ⟨B, hB⟩ := w141226 (K := K) hR' w984412
    have m0 : (MvPolynomial.X (2, 0) : w101995 K) ^ (2 * (n + 2) * w601201 p a (n + 2) + 2 * (n + 2) * w456038 p (n + 2)) ∈
        Ideal.span {MvPolynomial.X (2, 0) ^ (2 * (n + 2) * w601201 p a (n + 2) + 2 * (n + 2) * w456038 p (n + 2)), w492572, w584018} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have w378190 : w492572 ∈ Ideal.span {(MvPolynomial.X (2, 0) : w101995 K) ^ (2 * (n + 2) * w601201 p a (n + 2) +
        2 * (n + 2) * w456038 p (n + 2)), w492572, w584018} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have w731130 : w584018 ∈ Ideal.span {(MvPolynomial.X (2, 0) : w101995 K) ^ (2 * (n + 2) * w601201 p a (n + 2) +
        2 * (n + 2) * w456038 p (n + 2)), w492572, w584018} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rw [key, hA', hB]
    exact sub_mem (add_mem (add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ w378190))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ w378190))) (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ w378190)))
      (Ideal.mul_mem_right _ _ w731130)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ w378190 p (by omega)))
  ·
    intro ξ h0 w860464 hw w713276 hQ
    apply w713276
    have hk' := congrArg (MvPolynomial.eval ξ) key
    rw [w525469] at hk'
    simp only [map_add, map_sub, map_mul, map_pow, hQ, h0, w860464, mul_zero, zero_mul, add_zero, sub_zero,
      zero_pow (show p ≠ 0 by omega)] at hk'
    rw [w760788 hR w229224 ξ hw, w760788 hR' w111335 ξ hw] at hk'
    have f := pow_sub_mul_pow (ξ (2, 0)) w098803
    have w911673 : ξ (2, 0) ^ (p * (2 * (n + 2) + 1)) * w672347 R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) + w672347 R' (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * MvPolynomial.eval ξ (lead p (2 * (n + 2)) 0) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero (M - p * (2 * (n + 2) + 1)) hw)
      linear_combination w672347 R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2))) (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * f - hk'
    field_simp
    linear_combination w911673

end w439130.w660845
