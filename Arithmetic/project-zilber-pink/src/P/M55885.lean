module

public import P.M84051
public import P.M77016

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w353126

theorem w125725 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : w903466.w225675 h ≤ k * r) (hz : w903466.w225675 z = r) (w530770 : k * r ^ 2 - e ≤ w903466.w530770 h z) (w305471 : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ w903466.w530770 u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have hr : 0 ≤ r := hz ▸ w903466.w603083 z
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have cc : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 / k := by simp
  have w994276 := w903466.w366186 z h u
  rw [hz, w903466.w044525 z h, w903466.w044525 z u] at w994276
  have hd : dist h u ≤ δ := by rwa [dist_comm]
  refine ⟨by nlinarith [(abs_le.1 w994276).2, mul_le_mul_of_nonneg_left hd hr], ?_⟩
  have d1 : dist ((k : ℝ≥0)⁻¹ • u) ((k : ℝ≥0)⁻¹ • h) ≤ δ / k := by
    rw [w903466.v039638, cc]
    calc 1 / (k : ℝ) * dist u h = dist u h / k := by ring
      _ ≤ δ / k := by gcongr
  have d2 : dist ((k : ℝ≥0)⁻¹ • h) z ^ 2 ≤ 2 * e / k := by
    have w629070 := w903466.w335579 (k : ℝ≥0)⁻¹ 1 h z
    rw [one_smul, NNReal.coe_one, mul_one] at w629070
    rw [w903466.v758105, w903466.w889675, w629070, hz, cc]
    have a0 : 0 ≤ 1 / (k : ℝ) * w903466.w225675 h := mul_nonneg (by positivity) (w903466.w603083 h)
    have a1 : 1 / (k : ℝ) * w903466.w225675 h ≤ r := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk']
      linarith [mul_comm (k : ℝ) r]
    have a2 := pow_le_pow_left₀ a0 a1 2
    have a3 := mul_le_mul_of_nonneg_left w530770 (show (0 : ℝ) ≤ 1 / k by positivity)
    have w560602 : 1 / (k : ℝ) * (k * r ^ 2 - e) = r ^ 2 - e / k := by field_simp
    linarith [show 2 * e / k = 2 * (e / k) by ring]
  have d3 : dist ((k : ℝ≥0)⁻¹ • h) z ≤ √(2 * e / k) :=
    (le_abs_self _).trans (Real.abs_le_sqrt d2)
  exact (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add d1 d3)

abbrev v272779 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem w994430 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = w837720 K (v272779 N)) (s₁ s₂ : ℤ) : D.v957874 v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  rw [w904492.v999155.v957874, hg]
  simp [w837720, v272779]
  ring

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n k : ℕ}

theorem w620311 (hn : 0 < n) (x : ℤ) : w342176 (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [w342176, ← ZMod.cast_eq_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem w001125 : Function.Injective (w910115 (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem w248558 {ζ : w745122 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : w216828 ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) (w745764 : w369767 fun ω α => E' α ω) (a) :
    w903466.w225675 (ζ E a) = w903466.w225675 (ζ E' a) := by
  have h1 := h.gram E a a hE
  have h2 := h.gram E' a a w745764
  rw [← h2] at h1
  simp only [w903466.w530770, dist_self] at h1
  have n1 : 0 ≤ w903466.w225675 (ζ E a) := dist_nonneg
  have w570428 : 0 ≤ w903466.w225675 (ζ E' a) := dist_nonneg
  nlinarith [sq_nonneg (w903466.w225675 (ζ E a) - w903466.w225675 (ζ E' a)),
    sq_nonneg (w903466.w225675 (ζ E a) + w903466.w225675 (ζ E' a))]

omit [NeZero p] in
theorem w662848 (D : w904492.v999155 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = w837720 _ (v272779 (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.w932892 (s₁, s₂)) :
    D.v892529 (s₁, s₂) = v568159 p (fun v => w910115 (N v : ZMod p)) D.z (w910115 ((s₁ : ZMod p) / s₂)) := by
  have hnd : Function.Injective fun v => w910115 (p := p) (N v : ZMod p) := w001125.comp hN
  rw [← w904492.v999155.w775319 D off, v568159, w080701.w986345 p _ _ _ D (fun v => w910115 (N v : ZMod p))
    (fun w => by simp) (fun v => ?lin) (fun v => (hnd.extend_apply _ _ v).symm)]
  case lin =>
    rw [w904492.v999155.v957874, hg]
    simp [w837720, v272779, w910115, w904492.v749107]
  have hc : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
    exact (map_ne_zero _).2 h₂
  have key := w904492.w519466 D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [w560912.w352774]) (by simp) (w904492.v749107 (w910115 ((s₁ : ZMod p) / s₂))) _ hc
  simp only [Pi.zero_apply, Int.cast_zero, Finset.sum_const_zero, w560912.w352774] at key
  rw [← key]
  congr 1
  simp only [w910115, map_div₀, map_intCast]
  simp [w904492.v749107, Prod.smul_mk, mul_div_cancel₀ _ hc]

end Field

theorem w320967 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) {N : Fin k → ℤ} (hg : ∀ v, E.w858857 v = v272779 (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (w552813 : ∀ E', E.w540751 P E' → E'.w932892 (s₁, s₂) → dist (A.w420401 P (E.v892529 (v385319 (s₁, s₂)))) (E'.v892529 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.w420401 P (E.v892529 (v385319 (s₁, s₂)))) (v568159 (K := AlgebraicClosure (ZMod P)) P (fun v => w910115 (N v : ZMod P))
      (fun v => A.w420401 P (E.z v)) (w910115 ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have w857491 : Pairwise fun v w =>
      ¬((P : ℕ) : ℤ) ∣ E.w858857 v 0 0 * E.w858857 w 0 1 - E.w858857 v 0 1 * E.w858857 w 0 0 := by
    intro v w hvw hd
    apply hvw (hN _)
    rw [hg, hg] at hd
    simp [v272779] at hd
    show ((N v : ℤ) : ZMod P) = N w
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
    rw [show N w - N v = -(-N w + N v) by ring]
    exact dvd_neg.2 hd
  obtain ⟨E', w745764⟩ := E.w492455 P w857491
  have w201905 : ∀ v, E'.g v = w837720 _ (v272779 (N v)) := fun v => by rw [w745764.1 v, hg]
  have off : E'.w932892 ((s₁ : w637941 P), (s₂ : w637941 P)) := by
    refine ⟨fun h0 => h₂ ?_, fun v => ?_⟩
    · have h' : algebraMap (ZMod P) (w637941 P) (s₂ : ZMod P) = 0 := by
        rw [map_intCast]
        simpa using congrArg Prod.snd h0
      exact (map_eq_zero _).1 h'
    · rw [w994430 E' (w201905 v)]
      rw [← map_intCast (algebraMap (ZMod P) (w637941 P))]
      exact (map_ne_zero _).2 (h₁ v)
  have key := w552813 E' w745764 off
  rwa [w662848 (W := A.res P) E' w201905 hN h₂ off, show E'.z = _ from funext w745764.2.1] at key

end w357961.w075803.w353126
