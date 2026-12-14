module
public import P.M50325

@[expose] public section

noncomputable section

namespace w439130.w611278

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem w737247 (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem w336476 (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, w737247 D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem w265713 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem w699809 (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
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
  have w013595 := w265713 O w308160 w724715
  have w182117 := w265713 O w532320 w257862
  have hcop : IsCoprime (k : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hk)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * k + (b : K) * l = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : K)) hab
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


def w594727 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] (F M : IntermediateField L' K)
    (O : ValuationSubring K) (w630093 : F ≤ M), IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) →
    FiniteDimensional F (IntermediateField.extendScalars w630093) →
    ∀ z : IntermediateField.extendScalars w630093, (z : K) ∈ O ↔ ((Algebra.norm F z : F) : K) ∈ O

def w978468 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    w138517 O D F ((l : K) ^ c) →
    ∀ u ∈ M, u ∈ O → u⁻¹ ∈ O → (l : K) ^ c * D u ∈ O

def w813422 : Prop := w254701 → w594727

def w642135 : Prop :=
  w594727 → w978468 → w929475


private theorem w797254 (hN : w594727) (F M : IntermediateField L' K)
    (O : ValuationSubring K) (w630093 : F ≤ M) (w257657 : IsDiscreteValuationRing (O.comap (algebraMap F K)))
    (w476806 : HenselianLocalRing (O.comap (algebraMap F K)))
    (hfin : IntermediateField.relfinrank F M ≠ 0) {y : K} (hy : y ∈ M) (hy0 : y ≠ 0) :
    ∃ a ∈ F, a ≠ 0 ∧ y ^ IntermediateField.relfinrank F M * a⁻¹ ∈ O ∧
      a * (y ^ IntermediateField.relfinrank F M)⁻¹ ∈ O := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le w630093] at hfin ⊢
  have hfd : FiniteDimensional F (IntermediateField.extendScalars w630093) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  set y' : IntermediateField.extendScalars w630093 := ⟨y, (IntermediateField.mem_extendScalars w630093).2 hy⟩
  have w782155 : y' ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have : Module.Free F (IntermediateField.extendScalars w630093) := Module.Free.of_divisionRing _ _
  have w595136 : Algebra.norm F y' ≠ 0 := (Algebra.norm_ne_zero_iff).2 w782155
  set n := Module.finrank F (IntermediateField.extendScalars w630093)
  set u' : IntermediateField.extendScalars w630093 := y' ^ n * algebraMap F _ (Algebra.norm F y')⁻¹
  have w070485 : Algebra.norm F u' = 1 := by
    rw [map_mul, map_pow, Algebra.norm_algebraMap, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ w595136)]
  have hu : (u' : K) = y ^ n * ((Algebra.norm F y' : F) : K)⁻¹ := rfl
  refine ⟨(Algebra.norm F y' : F), (Algebra.norm F y').2, ?_, ?_, ?_⟩
  · exact fun h => w595136 (Subtype.val_injective h)
  · rw [← hu, hN L' K F M O w630093 w257657 w476806 hfd, w070485]
    exact O.one_mem
  · have hinv : ((u'⁻¹ : IntermediateField.extendScalars w630093) : K) =
        ((Algebra.norm F y' : F) : K) * (y ^ n)⁻¹ := by
      rw [IntermediateField.coe_inv, hu, mul_inv, inv_inv, mul_comm]
    have w343311 : u' ≠ 0 := mul_ne_zero (pow_ne_zero _ w782155) ((map_ne_zero _).2 (inv_ne_zero w595136))
    have w141814 : Algebra.norm F u'⁻¹ = 1 := by
      calc Algebra.norm F u'⁻¹ = Algebra.norm F u'⁻¹ * Algebra.norm F u' := by rw [w070485, mul_one]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ w343311, map_one]
    rw [← hinv, hN L' K F M O w630093 w257657 w476806 hfd, w141814]
    exact O.one_mem


theorem w972711 : w642135 := by
  intro hN hU L' K _ _ _ _ l c hl F M O w630093 w257657 w476806 w795580 w924802 w724715 D hDF w696391 hF y hy hy0
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  have hfin : IntermediateField.relfinrank F M ≠ 0 := fun h => w795580 (h ▸ dvd_zero l)
  obtain ⟨a, haF, ha0, hu1, hu2⟩ :=
    w797254 hN F M O w630093 w257657 w476806 hfin hy hy0
  set n := IntermediateField.relfinrank F M with hn
  set u := y ^ n * a⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero n hy0) (inv_ne_zero ha0)
  have w450696 : u ∈ M := M.mul_mem (pow_mem hy n) (M.inv_mem (w630093 haF))
  have w469982 : u⁻¹ ∈ O := by rwa [hu, mul_inv, inv_inv, mul_comm]
  have w286368 : y ^ n = a * u := by rw [hu]; field_simp
  have hsum : (n : K) * (y⁻¹ * D y) = a⁻¹ * D a + u⁻¹ * D u := by
    rw [← w336476 D hy0, w286368, w737247 D ha0 hu0]
  have w269657 : (n : K)⁻¹ ∈ O := w699809 O hl w724715 w795580
  have w941284 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hfin
  have key : (l : K) ^ c * (y⁻¹ * D y) =
      (n : K)⁻¹ * ((l : K) ^ c * (a⁻¹ * D a) + u⁻¹ * ((l : K) ^ c * D u)) := by
    rw [mul_left_comm u⁻¹, ← mul_add, ← hsum]
    field_simp
  rw [key]
  exact O.mul_mem _ _ w269657 (O.add_mem _ _ (hF a haF ha0) (O.mul_mem _ _ w469982
    (hU L' K l c hl F M O w630093 w257657 w476806 w795580 w924802 w724715 D hDF w696391 hF u w450696 hu1 w469982)))


end w439130.w611278
