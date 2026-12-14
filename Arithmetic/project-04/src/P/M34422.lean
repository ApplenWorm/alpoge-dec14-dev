module
public import P.M09210

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Real Matrix UpperHalfPlane Function.Periodic

namespace w114051

theorem w939272 (g : ℤ → ℝ) (hg0 : ∀ j, 0 ≤ g j) (hg : Summable g) :
    ∀ k : ℕ, Summable fun v : Fin k → ℤ => ∏ i, g (v i)
  | 0 => Summable.of_finite
  | k + 1 => by
    have h := Summable.mul_of_nonneg hg (w939272 g hg0 hg k) (fun j => hg0 j)
      (fun v => Finset.prod_nonneg fun i _ => hg0 (v i))
    refine (Equiv.summable_iff (Fin.consEquiv fun _ : Fin (k + 1) => ℤ)).mp (h.congr fun w => ?_)
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

theorem w460795 {T : ℝ} (hT : 0 < T) :
    Summable fun v : Fin 3 → ℤ => Real.exp (-π * (T * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  have h1 : Summable fun j : ℤ => Real.exp (-π * (T * (j : ℝ) ^ 2)) := by
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0).congr fun j => ?_
    simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  refine (w939272 _ (fun j => (Real.exp_pos _).le) h1 3).congr fun v => ?_
  rw [← Real.exp_sum]
  congr 1
  simp only [dotProduct]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def w745677 (p : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (τ : ℂ) (x : Fin 3 → ZMod p)
    (v : Fin 3 → ℤ) : ℂ :=
  if (fun i => (v i : ZMod p)) = x then
    κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0

theorem w644819 {p : ℕ} [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ)
    (x : Fin 3 → ZMod p) : w453003 κ τ x = ∑' v, w745677 p κ τ x v := rfl

theorem w610612 (p : ℕ) (hp : p ≠ 0) (τ : ℂ) (N : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * (N : ℂ) / (48 * p))‖ =
      Real.exp (-π * (τ.im / (24 * p) * (N : ℝ))) := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h : 2 * π * Complex.I * τ * (N : ℂ) / (48 * p) =
      (Complex.I * τ) * ((2 * π * N / (48 * p) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Complex.norm_exp, h, Complex.re_mul_ofReal, Complex.I_mul_re]
  congr 1
  field_simp
  ring

theorem w330316 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ) (v : Fin 3 → ℤ) :
    |κ v| ≤ 1 := by
  have h : κ v ^ 2 ≤ 1 := by
    rw [hκ.1 v]
    split_ifs <;> norm_num
  rw [abs_le]
  constructor <;> nlinarith

theorem w658486 {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ)
    (τ : ℂ) (x : Fin 3 → ZMod p) (v : Fin 3 → ℤ) :
    ‖w745677 p κ τ x v‖ ≤ Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  unfold w745677
  split_ifs
  · rw [norm_mul, w610612 p hp]
    have hk : ‖(κ v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast w330316 hκ v
    calc ‖(κ v : ℂ)‖ * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ)))
        ≤ 1 * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = _ := one_mul _
  · simpa using (Real.exp_pos _).le

theorem w640123 {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : w787283 n κ) {τ : ℂ} (hτ : 0 < τ.im) (x : Fin 3 → ZMod p) :
    Summable fun v => ‖w745677 p κ τ x v‖ := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  exact Summable.of_nonneg_of_le (fun v => norm_nonneg _) (w658486 hp hκ τ x)
    (w460795 (by positivity))

def v838020 (n : ℕ) (v : Fin 3 → ℤ) : ℕ := ((v ⬝ᵥ v - 2 * n) / 48).toNat

theorem w403168 (v : Fin 3 → ℤ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem w052037 {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ)
    {v : Fin 3 → ℤ} (w573381 : κ v ≠ 0) : v ⬝ᵥ v = 48 * (v838020 n v : ℤ) + 2 * n := by
  have hsq : κ v ^ 2 ≠ 0 := pow_ne_zero 2 w573381
  rw [hκ.1 v] at hsq
  split_ifs at hsq with hc
  · obtain ⟨c, hc'⟩ := hc.2.symm.dvd
    have h0 := w403168 v
    have hc0 : 0 ≤ c := by omega
    unfold v838020
    rw [hc', Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_of_nonneg hc0]
    omega
  · exact absurd rfl hsq

theorem w762628 {v : Fin 3 → ℤ} {N : ℤ} (h : v ⬝ᵥ v = N) :
    v ∈ Fintype.piFinset fun _ => Finset.Icc (-N) N := by
  rw [Fintype.mem_piFinset]
  intro i
  have hi : v i * v i ≤ N := h ▸ Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (v i)
  have h2 := Int.le_self_sq (-v i)
  rw [Finset.mem_Icc]
  constructor <;> nlinarith

noncomputable def w196306 (p n : ℕ) (x : Fin 3 → ZMod p) (m : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(48 * m + 2 * n : ℤ)) (48 * m + 2 * n)).filter
    fun v => v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x

theorem w850205 {p n : ℕ} {x : Fin 3 → ZMod p} {m : ℕ} {v : Fin 3 → ℤ} :
    v ∈ w196306 p n x m ↔ v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x := by
  unfold w196306
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨w762628 h.1, h⟩⟩

theorem w198863 {p : ℕ} (hp : p ≠ 0) (n m : ℕ) (τ : ℂ) :
    Complex.exp (2 * π * Complex.I * τ * ((48 * m + 2 * n : ℤ) : ℂ) / (48 * p)) /
      qParam (24 * p) τ ^ n = qParam p τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  push_cast
  field_simp
  ring

theorem w426125 {p n : ℕ} (hp : p ≠ 0) (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : w787283 n κ) (τ : ℂ) (x : Fin 3 → ZMod p) (m : ℕ) (v : Fin 3 → ℤ) :
    (v838020 n ⁻¹' {m}).indicator (fun v => w745677 p κ τ x v / qParam (24 * p) τ ^ n) v =
      if v ∈ w196306 p n x m then (κ v : ℂ) * qParam p τ ^ m else 0 := by
  by_cases hs : v ∈ w196306 p n x m
  · simp only [hs, ↓reduceIte]
    obtain ⟨w303175, hx⟩ := w850205.1 hs
    have w795580 : v838020 n v = m := by
      unfold v838020
      rw [w303175]
      omega
    rw [Set.indicator_of_mem (by simpa using w795580)]
    simp only [w745677, hx, ↓reduceIte]
    rw [w303175, mul_div_assoc]
    push_cast
    rw [← w198863 hp n m τ]
    push_cast
    rfl
  · simp only [hs, ↓reduceIte]
    by_cases w795580 : v838020 n v = m
    · rw [Set.indicator_of_mem (by simpa using w795580)]
      by_cases hx : (fun i => (v i : ZMod p)) = x
      · by_cases hk : κ v = 0
        · simp [w745677, hx, hk]
        · exact absurd (w850205.2 ⟨by rw [w052037 hn hκ hk, w795580], hx⟩) hs
      · simp [w745677, hx]
    · exact Set.indicator_of_notMem (by simpa using w795580) _

end w114051

open w114051 in
theorem w452506 : w871788 := by
  intro p n _ κ _ hn hκ x
  have w160491 : n ≤ 19 := by omega
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨fun m => ∑ v ∈ w196306 p n x m, κ v, fun τ => ?_, ?_⟩
  · have hF : Summable fun v => ‖w745677 p κ τ x v / qParam (24 * p) τ ^ n‖ := by
      simpa [norm_div] using
        (w640123 hp hκ τ.im_pos x).div_const ‖qParam (24 * p) (τ : ℂ) ^ n‖
    have w070144 : HasSum (fun v => w745677 p κ τ x v / qParam (24 * p) τ ^ n)
        (w453003 κ τ x / qParam (24 * p) τ ^ n) := by
      rw [w644819]
      exact (summable_norm_iff.mp (w640123 hp hκ τ.im_pos x)).hasSum.div_const _
    have w423081 : ∀ m, ∑' v : ↑(v838020 n ⁻¹' {m}), w745677 p κ τ x v / qParam (24 * p) τ ^ n =
        ((∑ v ∈ w196306 p n x m, κ v : ℤ) : ℂ) * qParam p τ ^ m := by
      intro m
      rw [tsum_subtype (v838020 n ⁻¹' {m})
          (fun v => w745677 p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n),
        tsum_congr (w426125 hp w160491 hκ τ x m),
        tsum_eq_sum (s := w196306 p n x m) (fun v w573381 => by simp [w573381]),
        Finset.sum_ite_mem, Finset.inter_self, ← Finset.sum_mul]
      push_cast
      rfl
    have w973840 : ∀ m, ∑' v : ↑(v838020 n ⁻¹' {m}), ‖w745677 p κ τ x v / qParam (24 * p) τ ^ n‖ =
        ∑ v ∈ w196306 p n x m, ‖(κ v : ℂ) * qParam p τ ^ m‖ := by
      intro m
      rw [tsum_subtype (v838020 n ⁻¹' {m})
        (fun v => ‖w745677 p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n‖)]
      rw [tsum_congr fun v => (norm_indicator_eq_indicator_norm _ v).symm]
      rw [tsum_congr fun v => congrArg norm (w426125 hp w160491 hκ τ x m v)]
      rw [tsum_eq_sum (s := w196306 p n x m) (fun v w573381 => by simp [w573381])]
      exact Finset.sum_congr rfl fun v w573381 => by simp [w573381]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
        (hF.hasSum.tsum_fiberwise (v838020 n)).summable
      rw [w973840 m]
      show ‖((∑ v ∈ w196306 p n x m, κ v : ℤ) : ℂ) * _‖ ≤ _
      push_cast
      rw [Finset.sum_mul]
      exact norm_sum_le _ _
    · convert w070144.tsum_fiberwise (v838020 n) using 1
      funext m
      rw [w423081 m]
  · exact (finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by
      rw [w850205]
      simp).symm

end w439130.v262029.v131027
