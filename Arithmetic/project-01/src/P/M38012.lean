import P.M43609

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 w439130.w966260.v542217

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem w504994 : (1 : w007973 K n ι) ∈ w271546 p (fun _ : ι => n) K 1 0 := by
  simpa using w539713 (p := p) (zero_mem (w271546 p (fun _ : ι => n) K 1 0)) 0

def w685895 (d : w007973 K n ι) (hd : d ≠ 0) (lam : ℝ) : w548559.w560912 (FractionRing (w007973 K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ w271546 p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (w007973 K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using w504994 (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (w007973 K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := w294710 hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem w167551 (d : w007973 K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ w271546 p (fun _ : ι => n) K 1 lam) : Monotone (w685895 (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (w007973 K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := w294710 (w539713 hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem w005240 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    w103750 p K n := by
  intro ι c w385141 hn hD0 w675665 E hE j hj
  have : CharP (FractionRing (w007973 K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (w007973 K n ι))).injective p
  set d : FractionRing (w007973 K n ι) := algebraMap _ _ (w385141.coeff 0) with w760176
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with w977992
  have w639332 : ∀ i < n, w385141.coeff i ∈ w271546 p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := w675665 i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [w977992, pow_succ]; ring] at this
    exact this
  have hc0 : w385141.coeff 0 ∈ w271546 p (fun _ : ι => n) K 1 lam := by simpa using w639332 0 hn
  have hm := w167551 (p := p) (w385141.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (w007973 K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) w385141 with w591429
  have w327966 : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (w385141.coeff i) := fun i => by
    rw [w591429, w548559.w704070, WittVector.map_coeff]
  have w966046 : X.coeff 0 = 1 := by rw [w327966, pow_zero, pow_one, ← w760176, inv_mul_cancel₀ hd]
  have hXR : w548559.w790130 (w685895 (p := p) (w385141.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using w504994 (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [w966046]; simp
    · refine ⟨w385141.coeff 0 ^ (k * p ^ (k + 1)) * w385141.coeff (k + 1), ?_, ?_⟩
      · have := w294710 (w539713 hc0 (k * p ^ (k + 1))) (w639332 (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, w327966,
          ← w760176, map_mul, map_pow, ← w760176, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (w385141.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (w385141.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (w548559.w790130.pow hm hXR (p ^ m - 1)).toI hm
  have w669738 : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [w591429, mul_comm E, mul_assoc, hE, mul_one]
  have w592256 : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := w548559.w189424 (m := m) w966046
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have w982313 : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [w982313, ← mul_assoc, w669738]
  have w074646 : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) w592256
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, w548559.w704070] at this
    exact this
  obtain ⟨B, hB, w969555⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine w606670.2 fun a ha => (w606670.1 hB a ha).trans ?_
    rw [w977992]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [w074646, ← w969555, map_pow, ← w760176,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end w439130.w078010.w044297
