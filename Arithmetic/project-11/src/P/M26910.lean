import P.M78830
import P.M21713
import P.M13706
import P.M71112
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130

section w262670
variable {F : Type} [Field F] [NumberField F]

theorem w460835 (v : FinitePlace F) (x : 𝓞 F) (n : ℕ)
    (h : v (x : F) ≤ ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n)⁻¹) :
    v.maximalIdeal.asIdeal ^ n ∣ Ideal.span {x} := by
  by_cases hx : x = 0
  · subst hx
    rw [Ideal.span_singleton_eq_bot.mpr rfl, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  · have he := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    have hN : (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {x}) with hm
    push_cast at he
    have hpos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m := by positivity
    have w573381 : v (x : F) = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m)⁻¹ := by
      field_simp
      linarith
    have hnm : n ≤ m := by
      by_contra hlt
      push_neg at hlt
      have hlt' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ n)⁻¹ <
          ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m)⁻¹ :=
        inv_strictAnti₀ hpos (pow_lt_pow_right₀ hN hlt)
      linarith
    exact (pow_dvd_pow _ hnm).trans (pow_multiplicity_dvd _ _)

theorem w685437 (v : FinitePlace F) (s : Finset (FinitePlace F)) (k : FinitePlace F → ℕ)
    (h : ∏ v' ∈ s, v'.maximalIdeal.asIdeal ^ k v' ≤ v.maximalIdeal.asIdeal) : v ∈ s := by
  obtain ⟨v', hv', hle⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp h
  have hle' := Ideal.IsPrime.le_of_pow_le hle
  have heq : v'.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal :=
    v'.maximalIdeal.isMaximal.eq_of_le v.maximalIdeal.isPrime.ne_top hle'
  have w920957 : v' = v := (FinitePlace.maximalIdeal_inj v'
      v).mp (IsDedekindDomain.HeightOneSpectrum.ext heq)
  exact w920957 ▸ hv'

theorem w365170 (v : FinitePlace F) (z x W : 𝓞 F) (hz : z ∉ v.maximalIdeal.asIdeal)
    (h : z * x ∈ Ideal.span {W}) : v (x : F) ≤ v (W : F) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have w922698 : v (z : F) = 1 := by
    have h1 := (FinitePlace.norm_eq_one_iff_notMem F v.maximalIdeal z).mpr hz
    rwa [FinitePlace.norm_embedding_eq] at h1
  have hc1 : v (c : F) ≤ 1 := by
    have h1 := FinitePlace.norm_le_one F v.maximalIdeal c
    rwa [FinitePlace.norm_embedding_eq] at h1
  have hcx : ((z : F) * (x : F)) = (c : F) * (W : F) := by exact_mod_cast hc.symm
  have w573381 := congrArg v hcx
  rw [map_mul, map_mul, w922698, one_mul] at w573381
  rw [w573381]
  exact mul_le_of_le_one_left (apply_nonneg v _) hc1

theorem w344309 : Nonempty (FinitePlace F) := by
  have hd : Module.finrank ℤ (𝓞 F) ≠ 0 := by
    rw [RingOfIntegers.rank]
    exact Module.finrank_pos.ne'
  have h2 : ¬ IsUnit (2 : 𝓞 F) := by
    intro hu
    have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
    have e : Algebra.norm ℤ (2 : 𝓞 F) = 2 ^ Module.finrank ℤ (𝓞 F) := by
      simpa using Algebra.norm_algebraMap (S := 𝓞 F) (2 : ℤ)
    rw [e, isUnit_pow_iff hd, Int.isUnit_iff] at h
    omega
  have w713276 : Ideal.span {(2 : 𝓞 F)} ≠ ⊤ := fun h => h2 (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ w713276
  have hbot : P ≠ ⊥ := by
    intro hb
    have w271595 : (2 : 𝓞 F) ∈ P := hle (Ideal.mem_span_singleton_self _)
    rw [hb, Ideal.mem_bot] at w271595
    exact two_ne_zero w271595
  exact ⟨FinitePlace.mk ⟨P, hP.isPrime, hbot⟩⟩

theorem w289750 (x : 𝓞 F) (n : ℕ) : v896959.w168457 (x ^ n) ≤ n * v896959.w168457 x := by
  unfold v896959.w168457
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hle : max 1 (house (x : F) ^ n) ≤ (max 1 (house (x : F))) ^ n :=
    max_le (one_le_pow₀ (le_max_left _ _)) (pow_le_pow_left₀ h0 (le_max_right _ _) n)
  calc Real.log (max 1 (house ((x ^ n : 𝓞 F) : F))) = Real.log (max 1 (house (x : F) ^ n)) := by
        push_cast; rw [house_pow]
    _ ≤ Real.log ((max 1 (house (x : F))) ^ n) := Real.log_le_log (by positivity) hle
    _ = n * Real.log (max 1 (house (x : F))) := Real.log_pow _ _

theorem w193309 (x : 𝓞 F) : 0 ≤ v896959.w168457 x := Real.log_nonneg (le_max_left _ _)

theorem w319334 (x : 𝓞 F) (R : ℝ) (h1 : 1 ≤ R) (h : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤ R) :
    v896959.w168457 x ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 ((canonicalEmbedding.norm_le_iff (x : F) R).mpr h))

end w262670

theorem w523104 (l n s : ℕ) :
    ((l * (n - 1) - s : ℕ) : ℝ) = max 0 ((l : ℝ) * ((n : ℝ) - 1) - s) := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e1 : l * (0 - 1) - s = 0 := by simp
    rw [e1]
    simp only [Nat.cast_zero]
    rw [max_eq_left (by nlinarith)]
  · have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    rcases le_or_gt s (l * (n - 1)) with w721173 | w721173
    · have hsl' : (s : ℝ) ≤ (l : ℝ) * ((n : ℝ) - 1) := by rw [← h1]; exact_mod_cast w721173
      rw [Nat.cast_sub w721173, Nat.cast_mul, h1, max_eq_right (by linarith)]
    · have hsl' : (l : ℝ) * ((n : ℝ) - 1) < s := by rw [← h1]; exact_mod_cast w721173
      rw [Nat.sub_eq_zero_of_le w721173.le, Nat.cast_zero, max_eq_left (by linarith)]

theorem w167582 (N q t : ℕ) (g : w111218 N q (w818331 N t)) : w598375 N q t g ≤ w710829 N q t := by
  have h1 : ∑ i, (g.2 i : ℕ) ≤ N * w818331 N t := by
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, w818331 N t := Finset.sum_le_sum fun i _ => Fin.is_le (g.2 i)
      _ = N * w818331 N t := by simp
  unfold w598375 w710829
  calc w852908 N q t * (∑ i, (g.2 i : ℕ) - 1) - w786239 N q ≤ w852908 N q t * (∑ i, (g.2 i : ℕ) -
         1) := Nat.sub_le _ _
    _ ≤ w852908 N q t * (N * w818331 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h1)
    _ = w852908 N q t * N * w818331 N t := by ring

theorem w381101 (N q t : ℕ) : Fintype.card (w111218 N q (w818331 N t)) = w823957 N q t := by
  simp [w111218, w823957, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]



theorem w619538 {N t : ℕ} (hN : 1 ≤ N) : 2 ≤ w780044 N t := by
  have h1 : 1 ≤ N * (N + 1) * (t + 1) := Nat.mul_pos (Nat.mul_pos hN (by omega)) (by omega)
  unfold w780044
  calc 2 ≤ 24 * 1 := by norm_num
    _ ≤ 24 * (N * (N + 1) * (t + 1)) := Nat.mul_le_mul_left _ h1
    _ = 24 * N * (N + 1) * (t + 1) := by ring

section Types
variable {F : Type} [Field F] [NumberField F]

def w163665 (N q t : ℕ) (hN : 1 ≤ N) (w461042 : FinitePlace F → Fin q) (a : FinitePlace F → Fin N →
    ℕ)
    (v : FinitePlace F) : w111218 N q (w818331 N t) :=
  (w461042 v, fun i => ⟨w709325 (w780044 N t) (a v) i,
    Nat.lt_succ_of_le ((w022040 N (w780044 N t) (a v) (w619538 hN)).1 i)⟩)

def w785212 (N q t : ℕ) (hN : 1 ≤ N) (T : Finset (FinitePlace F)) (w461042 : FinitePlace F → Fin q)
    (a : FinitePlace F → Fin N → ℕ) (g : w111218 N q (w818331 N t)) : Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => w163665 N q t hN w461042 a v = g), v.maximalIdeal.asIdeal ^ w119130
      (w780044 N t) (a v)

end Types

theorem w828762 (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * w710829 N q t + 1 ≤ w951485 N q d t ∧ 3 + 6 * N * w818331 N t * d ≤ w951485 N q d t := by
  have hr : 1 ≤ w818331 N t := by
    unfold w818331
    have := w619538 (N := N) (t := t) (by omega)
    nlinarith
  have hl : 1 ≤ w852908 N q t := by
    show 0 < _
    unfold w852908
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold w786239; omega))
        (by omega)
  have h4 : 4 ≤ w823957 N q t := by
    unfold w823957
    have : 4 ≤ (w818331 N t + 1) ^ N := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
        _ ≤ (w818331 N t + 1) ^ N := Nat.pow_le_pow_left (by omega) N
    nlinarith
  have hgs : w710829 N q t = w852908 N q t * N * w818331 N t := rfl
  have hw : w710829 N q t * w823957 N q t * (8 * d * N + 8) + 4 * N + 4 ≤ w951485 N q d t := by
    unfold w951485; omega
  constructor
  · have : 6 * N * (d + 2) * w710829 N q t ≤ w710829 N q t * w823957 N q t * (8 * d * N + 8) := by
      have h1 : 6 * N * (d + 2) ≤ 4 * (8 * d * N + 8) := by nlinarith
      calc 6 * N * (d + 2) * w710829 N q t ≤ 4 * (8 * d * N +
             8) * w710829 N q t := Nat.mul_le_mul_right _ h1
        _ ≤ w823957 N q t * (8 * d * N + 8) * w710829 N q t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
        _ = w710829 N q t * w823957 N q t * (8 * d * N + 8) := by ring
    omega
  · have hA : 6 * N * w818331 N t * d ≤ N * w818331 N t * (8 * d * N) := by
      have h0 : 6 * (N * w818331 N t * d) ≤ (8 * N) * (N * w818331 N t *
          d) := Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * w818331 N t * d = 6 * (N * w818331 N t * d) := by ring
        _ ≤ (8 * N) * (N * w818331 N t * d) := h0
        _ = N * w818331 N t * (8 * d * N) := by ring
    have hB : 1 ≤ N * w818331 N t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ w852908 N q t * w823957 N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * w818331 N t * d ≤ w710829 N q t * w823957 N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * w818331 N t * d ≤ N * w818331 N t * (8 * d * N) + N * w818331 N t * 8 := by omega
        _ = N * w818331 N t * (8 * d * N + 8) := by ring
        _ ≤ (w852908 N q t * w823957 N q t) * (N * w818331 N t * (8 * d * N +
            8)) := Nat.le_mul_of_pos_left _ hln
        _ = w710829 N q t * w823957 N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

end w403962.w560503
