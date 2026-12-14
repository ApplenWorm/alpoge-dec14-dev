module
public import P.M18382

@[expose] public section

noncomputable section

namespace w439130.w611278

open Polynomial

def w080026 {L' K : Type} [Field L'] [Field K] [Algebra L' K]
    (F : IntermediateField L' K) (O : ValuationSubring K) : Set K :=
  Set.range fun a : O.comap (algebraMap F K) => ((a : F) : K)

def w699096 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∃ (h : F[X]) (ω ϖ w : K) (π : F) (e : ℕ), h.Monic ∧ (∀ i, ((h.coeff i : F) : K) ∈ O) ∧
      ω ∈ O ∧ aeval ω h = 0 ∧ aeval ω (derivative h) ≠ 0 ∧ (aeval ω (derivative h))⁻¹ ∈ O ∧
      (π : K) ∈ O ∧ π ≠ 0 ∧ ϖ ∈ O ∧ ¬ l ∣ e ∧ ϖ ^ e = π * w ∧ w⁻¹ ∈ O ∧
      w ∈ Subring.closure (w080026 F O ∪ {ω}) ∧
      ∀ u ∈ M, u ∈ O → u ∈ Subring.closure (w080026 F O ∪ {ω, ϖ})

def w039321 : Prop :=
  w254701 → w342413 → w334898 →
    w699096

def w251045 : Prop := w699096 → w978468

section Helpers

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem w759722 (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem w878223 (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, w759722 D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem w812089 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem w354153 (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
    (w724715 : (l : K)⁻¹ ∉ O) (hk : ¬ l ∣ k) : (k : K)⁻¹ ∈ O := by
  have w308160 : (l : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at w724715
    exact w724715 O.zero_mem
  by_contra w257862
  have w532320 : (k : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at w257862
    exact w257862 O.zero_mem
  have w013595 := w812089 O w308160 w724715
  have w182117 := w812089 O w532320 w257862
  have hcop : IsCoprime (k : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hk)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * k + (b : K) * l = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : K)) hab
  have hva : O.valuation (a : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O a)
  have hvb : O.valuation (b : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O b)
  have h1 : O.valuation ((a : K) * k) < 1 := by
    rw [map_mul]
    calc O.valuation (a : K) * O.valuation (k : K) ≤ 1 * O.valuation (k : K) :=
          mul_le_mul' hva le_rfl
      _ < 1 := by rwa [one_mul]
  have h2 : O.valuation ((b : K) * l) < 1 := by
    rw [map_mul]
    calc O.valuation (b : K) * O.valuation (l : K) ≤ 1 * O.valuation (l : K) :=
          mul_le_mul' hvb le_rfl
      _ < 1 := by rwa [one_mul]
  have h3 := Valuation.map_add_lt O.valuation h1 h2
  rw [hK, map_one] at h3
  exact lt_irrefl _ h3

private theorem w829576 (D : Derivation L' K K) (x : K) (p : K[X]) :
    D (p.eval x) = (p.sum fun n a => D a * x ^ n) + (derivative p).eval x * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add,
      Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n a b => by rw [map_add, add_mul])]
    ring
  | monomial n a =>
    rw [eval_monomial, derivative_monomial, eval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    ring

private theorem w004068 (O : ValuationSubring K) (D : Derivation L' K K)
    (t : K) {G : Set K} (hG : ∀ g ∈ G, g ∈ O ∧ t * D g ∈ O) {x : K}
    (hx : x ∈ Subring.closure G) : x ∈ O ∧ t * D x ∈ O := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨O.zero_mem, by rw [map_zero, mul_zero]; exact O.zero_mem⟩
  | one => exact ⟨O.one_mem, by rw [Derivation.map_one_eq_zero, mul_zero]; exact O.zero_mem⟩
  | add x y _ _ hx hy =>
    refine ⟨O.add_mem _ _ hx.1 hy.1, ?_⟩
    rw [map_add, mul_add]
    exact O.add_mem _ _ hx.2 hy.2
  | neg x _ hx =>
    refine ⟨O.neg_mem _ hx.1, ?_⟩
    rw [map_neg, mul_neg]
    exact O.neg_mem _ hx.2
  | mul x y _ _ hx hy =>
    refine ⟨O.mul_mem _ _ hx.1 hy.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show t * (x * D y + y * D x) = x * (t * D y) + y * (t * D x) by ring]
    exact O.add_mem _ _ (O.mul_mem _ _ hx.1 hy.2) (O.mul_mem _ _ hy.1 hx.2)

private theorem w176826 (F : IntermediateField L' K) (O : ValuationSubring K)
    (D : Derivation L' K K) (t : K) (hF : w138517 O D F t) {a : K}
    (ha : a ∈ w080026 F O) : a ∈ O ∧ t * D a ∈ O := by
  obtain ⟨b, rfl⟩ := ha
  dsimp only
  have hbO : ((b : F) : K) ∈ O := b.2
  refine ⟨hbO, ?_⟩
  by_cases w055743 : ((b : F) : K) = 0
  · rw [w055743, map_zero, mul_zero]
    exact O.zero_mem
  · have h := hF _ (b : F).2 w055743
    rw [show t * D ((b : F) : K) = ((b : F) : K) * (t * (((b : F) : K)⁻¹ * D ((b : F) : K))) by
      field_simp]
    exact O.mul_mem _ _ hbO h

private theorem w694011 (F : IntermediateField L' K) (O : ValuationSubring K)
    (D : Derivation L' K K) (t : K) (hF : w138517 O D F t) (h : F[X])
    (hh : ∀ i, ((h.coeff i : F) : K) ∈ O) {ω : K} (hω : ω ∈ O) (w432456 : aeval ω h = 0)
    (w579870 : aeval ω (derivative h) ≠ 0) (w924089 : (aeval ω (derivative h))⁻¹ ∈ O) :
    t * D ω ∈ O := by
  set p : K[X] := h.map (algebraMap F K) with hp
  have w000881 : ∀ q : F[X], aeval ω q = (q.map (algebraMap F K)).eval ω := fun q => by
    rw [aeval_def, eval₂_eq_eval_map]
  have hcoeff : ∀ i, t * D (p.coeff i) ∈ O := fun i => by
    rw [hp, coeff_map]
    exact (w176826 F O D t hF ⟨⟨h.coeff i, hh i⟩, rfl⟩).2
  have hD := w829576 D ω p
  rw [← w000881, w432456, map_zero, hp, derivative_map, ← w000881] at hD
  have hsum : t * (p.sum fun n a => D a * ω ^ n) ∈ O := by
    rw [Polynomial.sum, Finset.mul_sum]
    exact O.sum_mem fun i _ => by
      rw [← mul_assoc]
      exact O.mul_mem _ _ (hcoeff i) (O.pow_mem hω i)
  rw [hp] at hsum
  set d := aeval ω (derivative h) with hd
  set S := (h.map (algebraMap F K)).sum fun n a => D a * ω ^ n with hS
  have hdω : d * D ω = -S := by linear_combination -hD
  have key : t * D ω = -(d⁻¹ * (t * S)) := by
    calc t * D ω = d⁻¹ * (t * (d * D ω)) := by
          rw [mul_left_comm t d, ← mul_assoc, inv_mul_cancel₀ w579870, one_mul]
      _ = -(d⁻¹ * (t * S)) := by rw [hdω]; ring
  rw [key]
  exact O.neg_mem _ (O.mul_mem _ _ w924089 hsum)

end Helpers

theorem w534095 : w251045 := by
  intro hP L' K _ _ _ _ l c hl F M O w630093 w257657 w476806 w795580 w924802 w724715 D hDF w696391 hF u w450696 w204069 _
  obtain ⟨h, ω, ϖ, w, π, e, _, hh, w124650, w432456, w579870, w924089, w997113, w452736, w410305, he, hϖ, w322930, hw, hM⟩ :=
    hP L' K l hl F M O w630093 w257657 w476806 w795580 w924802 w724715
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  set t : K := (l : K) ^ c
  have hA : ∀ a ∈ w080026 F O, a ∈ O ∧ t * D a ∈ O :=
    fun a ha => w176826 F O D t hF ha
  have w250329 := w694011 F O D t hF h hh w124650 w432456 w579870 w924089
  have w417284 : ∀ g ∈ w080026 F O ∪ {ω}, g ∈ O ∧ t * D g ∈ O := by
    rintro g (hg | hg)
    · exact hA _ hg
    · rw [Set.mem_singleton_iff.1 hg]
      exact ⟨w124650, w250329⟩
  have w669210 := w004068 O D t w417284 hw
  have w600290 : t * D ϖ ∈ O := by
    by_cases w845218 : ϖ = 0
    · rw [w845218, map_zero, mul_zero]
      exact O.zero_mem
    have he0 : e ≠ 0 := by
      rintro rfl
      exact he (dvd_zero l)
    have w485110 : (π : K) ≠ 0 := fun h0 => w452736 (Subtype.val_injective h0)
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hϖ
      exact pow_ne_zero e w845218 hϖ
    have hsum : (e : K) * (ϖ⁻¹ * D ϖ) = (π : K)⁻¹ * D π + w⁻¹ * D w := by
      rw [← w878223 D w845218, hϖ, w759722 D w485110 hw0]
    have w578394 : (e : K)⁻¹ ∈ O := w354153 O hl w724715 he
    have w185869 : (e : K) ≠ 0 := Nat.cast_ne_zero.2 he0
    have key : t * D ϖ = ϖ * ((e : K)⁻¹ * (t * ((π : K)⁻¹ * D π) + w⁻¹ * (t * D w))) := by
      rw [mul_left_comm w⁻¹, ← mul_add, ← hsum]
      field_simp
    rw [key]
    exact O.mul_mem _ _ w410305 (O.mul_mem _ _ w578394 (O.add_mem _ _ (hF _ π.2 w485110)
      (O.mul_mem _ _ w322930 w669210.2)))
  have w688451 : ∀ g ∈ w080026 F O ∪ {ω, ϖ}, g ∈ O ∧ t * D g ∈ O := by
    rintro g (hg | hg | hg)
    · exact hA _ hg
    · rw [hg]
      exact ⟨w124650, w250329⟩
    · rw [Set.mem_singleton_iff.1 hg]
      exact ⟨w410305, w600290⟩
  exact (w004068 O D t w688451 (hM u w450696 w204069)).2

end w439130.w611278
