import P.M76444

noncomputable section

open scoped NNReal

namespace w439130.w893729.v425721

namespace w410252

def w493595 (n : ℕ∞) : ℝ≥0 := if n = ⊤ then 0 else 2⁻¹ ^ n.toNat

lemma w995709 (m n : ℕ∞) : w493595 (m + n) = w493595 m * w493595 n := by
  induction m using ENat.recTopCoe with
  | top => simp [w493595]
  | coe m =>
    induction n using ENat.recTopCoe with
    | top => simp [w493595]
    | coe n =>
      simp only [w493595, ← Nat.cast_add, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast,
        pow_add]

lemma w627412 : Antitone w493595 := by
  intro m n h
  induction n using ENat.recTopCoe with
  | top => simp [w493595]
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [w493595, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by exact_mod_cast h)

lemma w809721 (n : ℕ∞) : w493595 n ≤ 1 := by
  simpa [w493595] using w627412 (zero_le : (0 : ℕ∞) ≤ n)

lemma w309035 {n : ℕ∞} (hn : n ≠ ⊤) : 0 < w493595 n := by
  simp [w493595, hn]

lemma w496337 {m n : ℕ∞} (h : m < n) (hn : n ≠ ⊤) : w493595 n < w493595 m := by
  induction n using ENat.recTopCoe with
  | top => exact absurd rfl hn
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => simp at h
    | coe m =>
      simp only [w493595, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
      exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by exact_mod_cast h)

def w327564 {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) : Valuation R ℝ≥0 where
  toFun a := w493595 (emultiplicity p a)
  map_zero' := by simp [w493595, emultiplicity_zero_right]
  map_one' := by simp [w493595, emultiplicity_of_one_right hp.not_isUnit]
  map_mul' a b := by simp only [emultiplicity_mul hp, w995709]
  map_add_le_max' a b := by
    refine (w627412 min_le_emultiplicity_add).trans ?_
    rcases le_total (emultiplicity p a) (emultiplicity p b) with h | h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_max_right _ _

lemma w900988 {R : Type} [CommRing R] [IsDomain R] {p : R} (hp : Prime p) (a : R) :
    w327564 hp a = w493595 (emultiplicity p a) := rfl

end w410252

open w410252 in
theorem w924221 : w983802 := by
  intro R M _ _ _ _ _ _ c hc
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨p, hp, hlt⟩ : ∃ p : R, Prime p ∧ emultiplicity p a < emultiplicity p b := by
    by_contra! h
    obtain ⟨d, rfl⟩ := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le w055743).2 h
    refine hc ⟨d, ?_⟩
    rw [map_mul, mul_div_cancel_left₀]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hfin : ∀ s : R, s ≠ 0 → emultiplicity p s ≠ ⊤ := fun s hs =>
    (emultiplicity_lt_top.2 (FiniteMultiplicity.of_not_isUnit hp.not_isUnit hs)).ne
  have hS : nonZeroDivisors R ≤ (w327564 hp).supp.primeCompl := by
    intro s hs
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, w900988]
    exact (w309035 (hfin s (nonZeroDivisors.ne_zero hs))).ne'
  refine ⟨(w327564 hp).extendToLocalization hS M, fun x => ?_, ?_⟩
  · rw [Valuation.extendToLocalization_apply_map_apply, w900988]
    exact w809721 _
  · rw [map_div₀, Valuation.extendToLocalization_apply_map_apply,
      Valuation.extendToLocalization_apply_map_apply, w900988, w900988,
      one_lt_div (w309035 (hfin b w055743))]
    exact w496337 hlt (hfin b w055743)

end w439130.w893729.v425721
