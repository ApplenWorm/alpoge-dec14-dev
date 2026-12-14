module
public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace w251718

section w687158
variable {K L : Type} [Field K] [Field L]

theorem v120212 (O : ValuationSubring K) (z : K) : O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [← ValuationSubring.valuation_le_one_iff, not_le,
      Valuation.one_lt_val_iff _ (inv_ne_zero hz),
      inv_inv]
    simp [hz]

theorem v756896 (O : ValuationSubring K) (z : K) :
    O.valuation z = 1 ↔ z ∈ O ∧ ¬ O.valuation z < 1 := by
  rw [← ValuationSubring.valuation_le_one_iff, not_lt, le_antisymm_iff]

variable {O : ValuationSubring K} {O' : ValuationSubring L} {g : K →+* L}

theorem w717867 (h : O'.comap g = O) (z : K) : O'.valuation (g z) < 1 ↔ O.valuation z < 1 := by
  rw [v120212, v120212, ← h, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem w007128 (h : O'.comap g = O) (z : K) : O'.valuation (g z) = 1 ↔ O.valuation z = 1 := by
  rw [v756896, v756896, w717867 h, ← h, ValuationSubring.mem_comap]

theorem v263973 (h : O'.comap g = O) (hO : O ≠ ⊤) : O' ≠ ⊤ := by
  rintro rfl
  apply hO
  rw [← h]
  ext z
  simp

theorem w128000 {x y : K} (hx : O.valuation x < 1) (hy : O.valuation y < 1) :
    O.valuation (x - y) < 1 := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem v724632 {x y : K} (hx : x ∈ O) (hy : O.valuation y < 1) : O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).mpr hx)) hy

theorem w468202 (p : K[X]) (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ O) {z : K}
    (hz : p.eval z = 0) :
    z ∈ O := by
  have hl : p ∈ lifts (algebraMap O K) := (lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have hi : IsIntegral O z := ⟨q, hm, by rw [← eval_map, hq, hz]⟩
  obtain ⟨r, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).mp hi
  exact r.2

end w687158

section w647378
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {O : ValuationSubring K}

theorem w770048 {z : K} (hz : v810589 O z) : z ∈ O := by
  have := hz X X_ne_zero
  rw [aeval_X] at this
  rw [← ValuationSubring.valuation_le_one_iff]
  exact this.le

theorem w909433 {z : K} (hz : v810589 O z) (q : ℚ) : (q : K) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have := hz (C q) (C_ne_zero.mpr hq)
    rw [aeval_C, eq_ratCast] at this
    rw [← ValuationSubring.valuation_le_one_iff]
    exact this.le

theorem w212630 {O' : ValuationSubring L} {g : K →+* L} (h : O'.comap g = O) {x : K}
    (hx : v810589 O' (g x)) : v810589 O x := fun p hp => by
  have := hx p hp
  rwa [show aeval (g x) p = g (aeval x p) from aeval_algHom_apply g.toRatAlgHom x p,
    w007128 h] at this

def w566965 (O : ValuationSubring K) (hq : ∀ q : ℚ, (q : K) ∈ O) : Subalgebra ℚ K :=
  { O.toSubring with algebraMap_mem' := fun q => (eq_ratCast (algebraMap ℚ K) q).symm ▸ hq q }

theorem w912809 {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (G : w260135) : aevalAeval (φ x) (φ y) G = φ (aevalAeval x y G) := by
  have : (aevalAeval (φ x) (φ y) : w260135 →ₐ[ℚ] B) = φ.comp (aevalAeval x y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this G)

theorem w713358 (hq : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : x ∈ O) (p : ℚ[X]) : aeval x p ∈ O := by
  have h : aeval x p = (w566965 O hq).val (aeval (⟨x, hx⟩ : w566965 O hq) p) :=
    aeval_algHom_apply (w566965 O hq).val (⟨x, hx⟩ : w566965 O hq) p
  rw [h]
  exact (aeval (⟨x, hx⟩ : w566965 O hq) p).2

theorem w052395 (P : w209440 K) (hq : ∀ q : ℚ, (q : K) ∈ O) (hx : P.x ∈ O) (hy : P.y ∈ O) (G : w260135) :
    P.v688623 G ∈ O := by
  have h : P.v688623 G =
      (w566965 O hq).val (aevalAeval (⟨P.x, hx⟩ : w566965 O hq) ⟨P.y, hy⟩ G) :=
    w912809 (w566965 O hq).val ⟨P.x, hx⟩ ⟨P.y, hy⟩ G
  rw [h]
  exact (aevalAeval (⟨P.x, hx⟩ : w566965 O hq) ⟨P.y, hy⟩ G).2

theorem w563142 {P : w209440 K} {P' : w209440 L} (g : K →+* L) (hx : P'.x = g P.x) (hy : P'.y = g P.y)
    (G : w260135) : P'.v688623 G = g (P.v688623 G) := by
  rw [w209440.v688623, w209440.v688623, hx, hy]
  exact w912809 g.toRatAlgHom P.x P.y G

theorem w601105 (x y : K) (n : ℕ) (p : ℚ[X]) :
    aevalAeval x y (monomial n p : w260135) = aeval x p * y ^ n := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]

theorem w087374 (P : w209440 K) (f : w260135) (q : ℚ) : P.v688623 (f - C (C q)) = P.v688623 f - q := by
  rw [w209440.v688623, w209440.v688623, map_sub, aevalAeval_C, aeval_C, eq_ratCast]

theorem w435509 (P : w209440 K) (f : w260135) : P.v688623 f = (f.map (aeval P.x).toRingHom).eval P.y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [w209440.v688623] at *; rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n p =>
    rw [w209440.v688623, w601105, Polynomial.map_monomial, eval_monomial]
    rfl

theorem w972873 (D : Derivation ℚ K K) (q : ℚ) : D (q : K) = 0 := by
  rw [← eq_ratCast (algebraMap ℚ K) q]
  exact D.map_algebraMap q

theorem w884004 (P : w209440 K) (G : w260135) : P.D₂ (P.v688623 G) = P.v688623 (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [w209440.v688623] at *
    rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n p =>
    rw [w209440.v688623, w209440.v688623, derivative_monomial, w601105, w601105,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, P.dual.2.2.1, P.dual.2.2.2]
    simp only [map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, mul_one]
    ring

theorem w885963 {f : w260135} (hf : f.Monic) (hd : 0 < f.natDegree) (c : ℚ) : (f - C (C c)).Monic :=
  hf.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))

end w647378

section w569116
variable {K : Type} [Field K] [CharZero K]

theorem w482450 (hS : v114827) (P : w209440 K) (O : ValuationSubring K) (f : w260135) (a b : ℚ) (s : K)
    (hf : f.Monic) (hd : 0 < f.natDegree) (hab : a ≠ b) (w387345 : v374654 (f - C (C a)))
    (hx : v810589 O P.x) (hG : O.valuation (P.v688623 f - a) < 1) (h0 : P.v688623 f - a ≠ 0)
    (hs : s ^ 3 * (P.v688623 f - b) = P.v688623 f - a) :
    P.y ∈ O ∧ s ∈ O ∧ P.v688623 (derivative f) ≠ 0 ∧ (P.v688623 (derivative f))⁻¹ ∈ O ∧ s ≠ 0 ∧
      P.v511422 P.x s = P.v688623 (derivative f) * (a - b) / (3 * s ^ 2 * (P.v688623 f - b) ^ 2) := by
  have hq := w909433 hx
  have w538510 := w770048 hx
  have w741284 : P.v688623 f - a ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff]
    exact hG.le
  have w439759 : P.v688623 f ∈ O := by simpa using add_mem w741284 (hq a)
  have w598112 : P.y ∈ O := by
    refine w468202 (f.map (aeval P.x).toRingHom - C (P.v688623 f)) ?_ (fun n => ?_) ?_
    · exact (hf.map _).sub_of_left (degree_C_le.trans_lt
        (by rw [hf.degree_map]; exact natDegree_pos_iff_degree_pos.mp hd))
    · rw [coeff_sub, coeff_map, coeff_C]
      split_ifs
      · exact sub_mem (w713358 hq w538510 _) w439759
      · rw [sub_zero]
        exact w713358 hq w538510 _
    · rw [eval_sub, eval_C, ← w435509, sub_self]
  have w726839 : O.valuation ((a : K) - b) = 1 := by
    have := hx (C (a - b)) (C_ne_zero.mpr (sub_ne_zero.mpr hab))
    rwa [aeval_C, eq_ratCast, Rat.cast_sub] at this
  have w075897 : P.v688623 f - b ≠ 0 ∧ (P.v688623 f - b)⁻¹ ∈ O := by
    have : ¬ O.valuation (P.v688623 f - b) < 1 := fun h => by
      have h2 := w128000 h hG
      rw [show P.v688623 f - b - (P.v688623 f - a) = (a : K) - b by ring, w726839] at h2
      exact lt_irrefl _ h2
    rw [v120212, not_or, not_not] at this
    exact this
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply h0
    rw [← hs]
    ring
  have w290170 : s ∈ O := by
    refine w468202 (X ^ 3 - C (s ^ 3)) (monic_X_pow_sub_C _ (by norm_num)) (fun n => ?_) ?_
    · have h3 : s ^ 3 ∈ O := by
        rw [show s ^ 3 = (P.v688623 f - a) * (P.v688623 f - b)⁻¹ by rw [← hs]; field_simp [w075897.1]]
        exact mul_mem w741284 w075897.2
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp [h3, O.one_mem]
    · rw [eval_sub, eval_pow, eval_X, eval_C, sub_self]
  obtain ⟨w, p, q, hw, hpq⟩ := hS _ (w885963 hf hd a) w387345
  rw [derivative_sub, derivative_C, sub_zero] at hpq
  have e := congrArg P.v688623 hpq
  rw [show P.v688623 (p * (f - C (C a)) + q * derivative f) =
      P.v688623 p * P.v688623 (f - C (C a)) + P.v688623 q * P.v688623 (derivative f) by
        simp only [w209440.v688623, map_add, map_mul],
    w087374, show P.v688623 (C w) = aeval P.x w from aevalAeval_C _ _ _] at e
  have hfy : P.v688623 (derivative f) ≠ 0 ∧ (P.v688623 (derivative f))⁻¹ ∈ O := by
    have : ¬ O.valuation (P.v688623 (derivative f)) < 1 := fun h => by
      have h2 := Valuation.map_add_lt _ (v724632 (w052395 P hq w538510 w598112 p) hG)
        (v724632 (w052395 P hq w538510 w598112 q) h)
      rw [e, hx w hw] at h2
      exact lt_irrefl _ h2
    rw [v120212, not_or, not_not] at this
    exact this
  refine ⟨w598112, w290170, hfy.1, hfy.2, hs0, ?_⟩
  have hD := congrArg P.D₂ hs
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, w884004, w972873, sub_zero,
    smul_eq_mul, nsmul_eq_mul] at hD
  rw [w209440.v511422, P.dual.1, P.dual.2.2.1, one_mul, zero_mul, sub_zero,
    eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero _ hs0)) (pow_ne_zero _ w075897.1))]
  norm_num at hD
  linear_combination (P.v688623 f - b) * hD - P.v688623 (derivative f) * hs

end w569116

theorem w858476 (hS : v114827) (hF : Frame) (hV : w768047) (hH : w414980) : w509112 := by
  intro K _ _ P s f A₁ A₂ B a b hK hf hab hs hsa w718680 h₁ h₂ hB O hO
  have hd : 0 < f.natDegree := by
    have := h₁.1
    rw [natDegree_sub_C] at this
    omega
  by_cases h0 : P.v688623 f - a = 0 ∨ P.v688623 f - b = 0
  · refine ⟨0, O.zero_mem, 0, O.zero_mem, 0, O.zero_mem, ?_⟩
    rcases h0 with h0 | h0 <;> simp [h0]
  rw [not_or] at h0
  obtain ⟨ha0, w055743⟩ := h0
  have hq : ∀ q : ℚ, (q : K) ∈ O := w909433 hO.2.choose_spec
  have hA : P.v688623 (A₁ * A₂ * B) = P.v688623 A₁ * P.v688623 A₂ * P.v688623 B := by simp only [w209440.v688623, map_mul]
  have hab' : (a : K) - b ≠ 0 := by rwa [sub_ne_zero, Ne, Rat.cast_inj]
  by_cases c1 : v810589 O P.x ∧ O.valuation (P.v688623 f - a) < 1
  · obtain ⟨hy, w290170, hfy, w111436, hs0, hj⟩ := w482450 hS P O f a b s hf hd hab hsa c1.1 c1.2 ha0 hs
    have w538510 := w770048 c1.1
    refine ⟨P.x, w538510, s, w290170, 27 * P.v688623 (A₁ * A₂ * B) * (P.v688623 f - b) ^ 3 *
      (P.v688623 (derivative f))⁻¹ ^ 3 * (((a - b)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · refine mul_mem (mul_mem (mul_mem (mul_mem (by simp) (w052395 P hq w538510 hy _))
        (pow_mem (sub_mem (w052395 P hq w538510 hy _) (hq b)) _)) (pow_mem w111436 _)) (pow_mem (hq _) _)
    · rw [hj, ← hs]
      push_cast
      field_simp
      ring
  by_cases c2 : v810589 O P.x ∧ O.valuation (P.v688623 f - b) < 1
  · have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      rw [← hs]
      ring
    have hs' : s⁻¹ ^ 3 * (P.v688623 f - a) = P.v688623 f - b := by
      rw [← hs]
      field_simp
    obtain ⟨hy, w686547, hfy, w111436, w846707, hj⟩ :=
      w482450 hS P O f b a s⁻¹ hf hd hab.symm w718680 c2.1 c2.2 w055743 hs'
    have w538510 := w770048 c2.1
    refine ⟨P.x, w538510, s⁻¹, w686547, 27 * P.v688623 (A₁ * A₂ * B) * (P.v688623 f - a) ^ 2 * (P.v688623 f - b) *
      (P.v688623 (derivative f))⁻¹ ^ 3 * (((b - a)⁻¹ : ℚ) : K) ^ 3, ?_, ?_⟩
    · have w741467 := sub_mem (w052395 P hq w538510 hy f) (hq a)
      have hfb := sub_mem (w052395 P hq w538510 hy f) (hq b)
      refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (by simp) (w052395 P hq w538510 hy _))
        (pow_mem w741467 _)) hfb) (pow_mem w111436 _)) (pow_mem (hq _) _)
    · have hba : (b : K) - a ≠ 0 := fun h => hab' (by linear_combination -h)
      rw [hj, ← hs']
      push_cast
      field_simp
      ring
  obtain ⟨u, hu, v, w573381, P', O', hx', hy', hc, w617340⟩ := hF K P O hK hO
  have w044520 : ∀ g, P'.v688623 g = algebraMap K _ (P.v688623 g) := w563142 (algebraMap K _) hx' hy'
  have hq' : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O' := fun q => by
    rw [← map_ratCast (algebraMap K (AlgebraicClosure K)) q, ← ValuationSubring.mem_comap, hc]
    exact hq q
  have hpos : ∀ (c : ℚ) (A : w260135), v374654 (f - C (C c)) → v570895 (f - C (C c)) A →
      (v810589 O P.x → ¬ O.valuation (P.v688623 f - c) < 1) →
        ∃ e ∈ O, P.v688623 A / (P.v688623 f - c) = e * P.v511422 u v := by
    intro c A w387345 w057948 hnot
    apply w617340
    rw [← w087374 P f c, map_div₀, ← w044520, ← w044520]
    by_cases hxF : v810589 O' P'.x
    · refine hH _ P' O' _ A (w885963 hf hd c) w387345 w057948 (v263973 hc hO.1) hxF ?_
      rw [w044520, w087374, ← not_lt, w717867 hc]
      rw [hx'] at hxF
      exact hnot (w212630 hc hxF)
    · exact hV _ P' O' _ A (w885963 hf hd c) w387345 w057948 hq' hxF
  have n1 : v810589 O P.x → ¬ O.valuation (P.v688623 f - a) < 1 := fun hx h => c1 ⟨hx, h⟩
  obtain ⟨e₁, he₁, E₁⟩ := hpos a A₁ hsa h₁ n1
  obtain ⟨e₂, he₂, E₂⟩ := hpos a A₂ hsa h₂ n1
  obtain ⟨e₃, w567686, E₃⟩ := hpos b B w718680 hB fun hx h => c2 ⟨hx, h⟩
  refine ⟨u, hu, v, w573381, e₁ * e₂ * e₃, mul_mem (mul_mem he₁ he₂) w567686, ?_⟩
  rw [hA, show P.v688623 A₁ * P.v688623 A₂ * P.v688623 B / ((P.v688623 f - a) ^ 2 * (P.v688623 f - b)) =
    P.v688623 A₁ / (P.v688623 f - a) * (P.v688623 A₂ / (P.v688623 f - a)) * (P.v688623 B / (P.v688623 f - b)) by
      rw [div_mul_div_comm, div_mul_div_comm, sq], E₁, E₂, E₃]
  ring

end w251718

theorem w009161 : w251718 := w251718.w858476
end w439130.v648205.w308999
