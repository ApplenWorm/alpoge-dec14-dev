import Mathlib
import P.M39309
import P.M11879
import P.M27417
import P.M96322
import P.M52144
import P.M36872
import P.M72305

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w046542

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem w580349 (l : ℂ) : (w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ =
    256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
  have h4 : (w733392.w651222 l).c₄ = 16 * (l ^ 2 - l + 1) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, w733392.w651222, w733392.v150566]
    ring
  have hD : (w733392.w651222 l).Δ = 16 * (l ^ 2 * (l - 1) ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, w733392.w651222, w733392.v150566]
    ring
  rw [h4, hD, mul_pow, show (16 : ℂ) ^ 3 = 16 * 256 by norm_num, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (16 : ℂ) ≠ 0)]

theorem w352275 (x : ℂ) : ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ = x := by
  have w795580 : (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]).degree = 6 := by
    compute_degree!
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
    (256 * (X ^ 2 - X + 1) ^ 3 - C x * X ^ 2 * (X - 1) ^ 2 : ℂ[X]) (by rw [w795580]; decide)
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) := by
    have := hl.eq_zero
    simp at this
    linear_combination this
  have w308160 : l ≠ 0 := by
    rintro rfl
    norm_num at he
  have w239942 : l ≠ 1 := by
    rintro rfl
    norm_num at he
  refine ⟨l, w308160, w239942, ?_⟩
  rw [w580349, he, mul_div_assoc, div_self (mul_ne_zero (pow_ne_zero _ w308160)
    (pow_ne_zero _ (sub_ne_zero.mpr w239942))), mul_one]

theorem w189160 (σ : ℂ →+* ℂ) (l : ℂ) :
    (w733392.w651222 (σ l)).c₄ ^ 3 / (w733392.w651222 (σ l)).Δ = σ ((w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ) := by
  rw [w580349, w580349]
  simp [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat]

theorem w868214 (σ : ℂ →+* ℂ) (L' L'' : PeriodPair) (h2 : L''.g₂ = σ L'.g₂)
    (h3 : L''.g₃ = σ L'.g₃) : w099071.P.w289135 L'' = σ (w099071.P.w289135 L') := by
  unfold w099071.P.w289135
  rw [h2, h3]
  simp [map_div₀, map_mul, map_pow, map_sub, map_ofNat]

theorem w484555 (L L' : PeriodPair) (h : L.lattice = L'.lattice) : w099071.P.w289135 L = w099071.P.w289135 L' := by
  obtain ⟨a, b⟩ := w099071.J.w318337.w147027 L L' h
  unfold w099071.P.w289135
  rw [a, b]

theorem w635622 (a b : ℂ) (h : 0 < (b / a).im) :
    w099071.P.w289135 (w733392.w556726.w379089.w951001 a b h) = w478872 (b / a) :=
  w099071.J.w714718.1 _ h

theorem w378376 (l : ℂ) (L : PeriodPair) (hc : w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l) (z : ℂ)
    (k : ℕ) : (k : ℂ) * z ∈ L.lattice ↔ k • w474454 L l z = 0 := by
  obtain ⟨w081924, w441061, -⟩ := w733392.w556726.w772494.w317708 l L hc
  have e : w474454 L l ((k : ℂ) * z) = k • w474454 L l z := by
    have := map_nsmul (w733392.w556726.w772494.w447192 l L w081924) k z
    rw [nsmul_eq_mul] at this
    exact this
  rw [← e]
  exact (w441061 _).symm

theorem w472814 (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) : L.ω₁ ≠ 0 := by
  intro h0
  rw [h0, div_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

theorem w527352 (l : ℂ) (w046264 L'' : PeriodPair) (hc : w733392.w556726.w069397 w046264 (w733392.v150566 l) = w733392.f l)
    (w418967 : w733392.w556726.v354052 w046264) (w : ℂ) (hA : w498123 w046264 L'' w) (N : ℕ) (hN : 0 < N)
    (w226332 : (N : ℂ) * w ∈ w046264.lattice) (w159613 : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ w046264.lattice → N ≤ k) :
    w528275 N (w099071.P.w289135 w046264) (w099071.P.w289135 L'') := by
  obtain ⟨P, hP, w287200⟩ := w733392.w556726.w269453 L''
  have hsub : w046264.lattice ≤ P.lattice := by
    rw [hP]
    intro z hz
    exact (hA z).2 ⟨0, by simpa using hz⟩
  obtain ⟨m0, n0, e0⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨1, 0, by simp⟩ : w046264.ω₁ ∈ w046264.lattice))
  obtain ⟨m1, n1, e1⟩ := PeriodPair.mem_lattice.mp (hsub (PeriodPair.mem_lattice.mpr ⟨0, 1, by simp⟩ : w046264.ω₂ ∈ w046264.lattice))
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![m0, n0; m1, n1] with w357003
  have h0 : w046264.ω₁ = (M 0 0 : ℂ) * P.ω₁ + (M 0 1 : ℂ) * P.ω₂ := by simpa [M] using e0.symm
  have h1 : w046264.ω₂ = (M 1 0 : ℂ) * P.ω₁ + (M 1 1 : ℂ) * P.ω₂ := by simpa [M] using e1.symm
  have w472461 := w733392.w556726.w094474 l w046264 P M hc h0 h1
  have w102701 : w733392.w556726.U.w711415 w046264 P (w733392.v150566 l) (w733392.w651222 l) = w733392.w556726.U.w711415 w046264 L'' (w733392.v150566 l) (w733392.w651222 l) := by
    simp only [w733392.w556726.U.w711415, hP]
  rw [w102701, w374214 l w046264 L'' hc w hA, w733392.v121985, Nat.card_zmultiples] at w472461
  have hao : addOrderOf (w474454 w046264 l w) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(w378376 l w046264 hc w N).1 w226332, fun m hm hm0 h => ?_⟩
    exact absurd (w159613 m hm0 ((w378376 l w046264 hc w m).2 h)) (not_le.2 hm)
  rw [hao] at w472461
  have hwP : w ∈ P.lattice := by
    rw [hP]
    exact (hA w).2 ⟨1, by simp⟩
  have hprim := w733392.w556726.w866937 w046264 P M h0 h1 ⟨w, hwP, fun k hk w368782 => w472461 ▸ w159613 k hk w368782⟩
  have hP1 := w472814 P w287200.1
  have w831488 := w472814 w046264 w418967.1
  set z := w046264.ω₂ / w046264.ω₁ with w080598
  set z' := P.ω₂ / P.ω₁ with w619208
  have hz : z * w046264.ω₁ = w046264.ω₂ := div_mul_cancel₀ _ w831488
  have hz' : z' * P.ω₁ = P.ω₂ := div_mul_cancel₀ _ hP1
  have key : z * ((m0 : ℂ) + n0 * z') = m1 + n1 * z' := by
    apply mul_left_cancel₀ hP1
    linear_combination hz + z * e0 - e1 + (z * n0 - n1) * hz'
  have w795422 := congrArg Complex.re key
  have w588651 := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at w795422 w588651
  have w584815 : M.det = m0 * n1 - n0 * m1 := by simp [M, Matrix.det_fin_two_of]
  have hS : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im =
      z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by
    push_cast
    linear_combination (-((m0 : ℝ) + n0 * z'.re)) * w588651 + ((n0 : ℝ) * z'.im) * w795422
  have hpos : 0 < M.det := by
    have w713276 : M.det ≠ 0 := by
      intro h
      rw [h] at w472461
      simp at w472461
      omega
    have w573381 : 0 < z'.im := w287200.1
    have hb : 0 < z.im := w418967.1
    have hnn : (0 : ℝ) ≤ ((m0 * n1 - n0 * m1 : ℤ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      have : ((m0 * n1 - n0 * m1 : ℤ) : ℝ) * z'.im < 0 := mul_neg_of_neg_of_pos hlt w573381
      rw [hS] at this
      have : 0 ≤ z.im * (((m0 : ℝ) + n0 * z'.re) ^ 2 + (n0 * z'.im) ^ 2) := by positivity
      linarith
    rw [w584815] at w713276 ⊢
    have : (0 : ℤ) ≤ m0 * n1 - n0 * m1 := by exact_mod_cast hnn
    omega
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![n1, m1; n0, m0] with w799495
  have w779381 : g.det = M.det := by
    rw [w584815]
    simp [g, Matrix.det_fin_two_of]
    ring
  have w126389 : w626052 g z' z := by
    refine ⟨w779381 ▸ hpos, ?_⟩
    exact (by linear_combination (-1 : ℂ) * key :
      ((n1 : ℤ) : ℂ) * z' + ((m1 : ℤ) : ℂ) = z * (((n0 : ℤ) : ℂ) * z' + ((m0 : ℤ) : ℂ)))
  have hR := w099071.J.w549083 g z' z w287200.1 w126389
  have hcont : w099071.J.v046139 g = 1 := by
    apply hprim
    have dA : ((w099071.J.v046139 g : ℕ) : ℤ) ∣ (((g 0 0).gcd (g 0 1) : ℕ) : ℤ) := Int.gcd_dvd_left _ _
    have w187344 : ((w099071.J.v046139 g : ℕ) : ℤ) ∣ (((g 1 0).gcd (g 1 1) : ℕ) : ℤ) := Int.gcd_dvd_right _ _
    have w705938 := dA.trans (Int.gcd_dvd_left (g 0 0) (g 0 1))
    have w937686 := dA.trans (Int.gcd_dvd_right (g 0 0) (g 0 1))
    have w506672 := w187344.trans (Int.gcd_dvd_left (g 1 0) (g 1 1))
    have w970436 := w187344.trans (Int.gcd_dvd_right (g 1 0) (g 1 1))
    intro i j
    fin_cases i <;> fin_cases j
    · exact w970436
    · exact w506672
    · exact w937686
    · exact w705938
  have hN' : (g.det / ((w099071.J.v046139 g : ℕ) : ℤ) ^ 2).toNat = N := by
    rw [hcont, w779381]
    simp only [Nat.cast_one, one_pow, Int.ediv_one]
    omega
  rw [hN'] at hR
  rw [w099071.J.w714718.1 w046264 w418967.1, ← w484555 P L'' hP, w099071.J.w714718.1 P w287200.1]
  exact w099071.J.w744148 _ _ _ hR

theorem w294173 (hTR : w099071.G.w850929) : w099071.G.w847895 := by
  rintro σ N x y ⟨τ, τ', hτ', rfl, rfl⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have w291209 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, w308160, w239942, hlj⟩ := w352275 (w796585 τ)
  obtain ⟨L, -, hc⟩ := w733392.w556726.w708189 l w308160 w239942
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : w099071.P.w289135 (w733392.w556726.w379089.w951001 1 τ hτ) = w796585 τ := by
    rw [w635622, div_one, w099071.w018188]
  have w005394 : w099071.P.w289135 L = w796585 τ := (w099071.J.w714718.2.1 L l hc).trans hlj
  obtain ⟨s, hs, w068228⟩ := w099071.J.w714718.2.2 _ L (hj0.trans w005394.symm)
  have w544183 : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((w733392.w556726.w379089.w951001 1 τ hτ).lattice : Set ℂ) := by
      rw [w068228]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s w291209
  have w226332 : (N : ℂ) * (s / N) ∈ L.lattice := (w544183 _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have w159613 : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk w368782
    obtain ⟨m, n, e⟩ := (w544183 _).1 w368782
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have w694113 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := w099071.J.w318337.w609855 τ w694113
    have hk' : (k : ℤ) = N * m := by linarith
    have w990699 : (0 : ℤ) < N := by exact_mod_cast hN
    have w881811 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := w733392.w556726.w689455.w849066 L (s / N) N hN w226332
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have w928854 : (w733392.w556726.w379089.w951001 (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (w544183 _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (w544183 _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have w294341 : w099071.P.w289135 L' = w796585 τ' := by
    rw [← w484555 _ _ w928854, w635622, hq, w099071.w018188]
  have w732630 : σ l ≠ 0 := (map_ne_zero σ).mpr w308160
  have hσ1 : σ l ≠ 1 := fun h => w239942 (σ.injective (h.trans σ.map_one.symm))
  obtain ⟨w046264, w271015, hcs⟩ := w733392.w556726.w708189 (σ l) w732630 hσ1
  obtain ⟨-, -, hsurj⟩ := w733392.w556726.w772494.w317708 (σ l) w046264 hcs
  obtain ⟨w'', hw''⟩ := hsurj (w454910 σ l (w474454 L l (s / N)))
  have key : ∀ k : ℕ, (k : ℂ) * w'' ∈ w046264.lattice ↔ (k : ℂ) * (s / N) ∈ L.lattice := by
    intro k
    rw [w378376 (σ l) w046264 hcs, w378376 l L hc]
    change k • w733392.w556726.U.w582343 w046264 (w733392.v150566 (σ l)) (w733392.w651222 (σ l)) w'' = 0 ↔ _
    rw [hw'', ← map_nsmul, map_eq_zero_iff _ (w254377 σ l)]
  obtain ⟨L'', w382636⟩ := w733392.w556726.w689455.w849066 w046264 w'' N hN ((key N).2 w226332)
  obtain ⟨h2, h3⟩ := hTR σ l L w046264 hc hcs (s / N) N hN w226332 L' hL' w'' hw'' L'' w382636
  have hR := w527352 (σ l) w046264 L'' hcs w271015 w'' w382636 N hN ((key N).2 w226332)
    (fun k hk w368782 => w159613 k hk ((key k).1 w368782))
  rwa [w868214 σ L' L'' h2 h3, w294341, w099071.J.w714718.2.1 w046264 (σ l) hcs, w189160, hlj] at hR

end

end w099071.G.w046542

namespace w099071.G

theorem w526063 : w847895 := w046542.w294173 w186251

end w099071.G
