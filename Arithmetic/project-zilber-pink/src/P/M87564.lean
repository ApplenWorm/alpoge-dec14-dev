module
public import P.M95510
public import P.M51302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w787320

theorem w646080 (T : Finset Nat.Primes) {m : ℕ} (hm : m ≠ 0)
    (hT : ∀ P ∈ T, (P : ℕ) ∣ m) : ∑ P ∈ T, Real.log (P : ℕ) ≤ Real.log m := by
  classical
  have w728137 : ∏ P ∈ T, (P : ℕ) ∣ m := by
    have h := Finset.prod_primes_dvd (s := T.map ⟨Subtype.val, Subtype.val_injective⟩) m
      (fun a ha => by
        obtain ⟨P, -, rfl⟩ := Finset.mem_map.1 ha
        exact P.2.prime)
      (fun a ha => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 ha
        exact hT P hP)
    calc ∏ P ∈ T, (P : ℕ) = ∏ p ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩, p :=
          (Finset.prod_map T ⟨Subtype.val, Subtype.val_injective⟩ fun x => x).symm
      _ ∣ m := h
  have hle : ∏ P ∈ T, (P : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) w728137
  have hpos : ∀ P ∈ T, ((P : ℕ) : ℝ) ≠ 0 := fun P _ => by exact_mod_cast P.2.ne_zero
  rw [← Real.log_prod hpos]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
  · exact_mod_cast hle

theorem w530422 (P : Nat.Primes) (k : ℕ) (x : ZMod ((P : ℕ) ^ k)) (hx : ¬ IsUnit x) :
    (P : ℕ) ∣ x.val := by
  have : NeZero ((P : ℕ) ^ k) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
  by_contra hd
  exact hx (Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd P.2).2 hd)))

theorem w845856 {L : Type} [Field L] [NumberField L] {a : 𝓞 L} {Hn : ℝ} (hH : NumberField.house (a : L) ≤ Hn) :
    ((Algebra.norm ℤ a).natAbs : ℝ) ≤ Hn ^ Module.finrank ℚ L := by
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  have w713276 : Nonempty (L →+* ℂ) := by
    rw [← Fintype.card_pos_iff, NumberField.Embeddings.card]
    exact hd
  obtain ⟨σ⟩ := w713276
  have h1 := NumberField.norm_norm_le_norm_mul_house_pow (a : L) σ
  have h2 : ‖σ (a : L)‖ ≤ NumberField.house (a : L) := NumberField.norm_embedding_le_house _ σ
  have h0 : 0 ≤ NumberField.house (a : L) := NumberField.house_nonneg _
  have h3 : ((Algebra.norm ℤ a).natAbs : ℝ) = ‖Algebra.norm ℚ (a : L)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast, Nat.cast_natAbs,
      Int.cast_abs]
  rw [h3]
  calc ‖Algebra.norm ℚ (a : L)‖ ≤ ‖σ (a : L)‖ * NumberField.house (a : L) ^ (Module.finrank ℚ L - 1) := h1
    _ ≤ NumberField.house (a : L) * NumberField.house (a : L) ^ (Module.finrank ℚ L - 1) := by gcongr
    _ = NumberField.house (a : L) ^ Module.finrank ℚ L := by
      rw [← pow_succ']
      congr 1
      omega
    _ ≤ Hn ^ Module.finrank ℚ L := by gcongr

end w787320

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

section w383377
variable {P : Nat.Primes} (hP : P ∈ w.w467740)
include hP

theorem w191849 (n : ℕ) (a : 𝓞 L) : w.w293067 P n a = w.w834790 P hP n a := by
  simp [w293067, hP]

theorem w305434 (n : ℕ) (a b : 𝓞 L) : w.w293067 P n (a * b) = w.w293067 P n a * w.w293067 P n b := by
  rw [w.w191849 hP, w.w191849 hP, w.w191849 hP, map_mul]

theorem w231350 (n : ℕ) : w.w293067 P n 1 = 1 := by
  rw [w.w191849 hP, map_one]

theorem w061684 (n : ℕ) (k : ℤ) : w.w293067 P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.w191849 hP, map_intCast]

theorem w541811 (n k : ℕ) : w.w293067 P n (k : 𝓞 L) = (k : ZMod ((P : ℕ) ^ n)) := by
  rw [w.w191849 hP, map_natCast]

theorem w680422 {j n : ℕ} (hj : j ≤ n) (a : 𝓞 L) :
    ZMod.castHom (pow_dvd_pow (P : ℕ) hj) (ZMod ((P : ℕ) ^ j)) (w.w293067 P n a) = w.w293067 P j a := by
  rw [w.w191849 hP, w.w191849 hP]
  induction n, hj using Nat.le_induction with
  | base => rw [ZMod.castHom_apply, ZMod.cast_id]
  | succ m hjm ih =>
    have : NeZero ((P : ℕ) ^ (m + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h1 : (P : ℕ) ^ j ∣ (P : ℕ) ^ m := pow_dvd_pow _ hjm
    have h2 : (P : ℕ) ^ m ∣ (P : ℕ) ^ (m + 1) := pow_dvd_pow _ (Nat.le_succ m)
    rw [← ZMod.castHom_comp h1 h2, RingHom.comp_apply, ZMod.castHom_apply (h := h2), ← ZMod.natCast_val,
      w.w088361 P hP m a]
    exact ih

theorem w084876 (β : L ≃ₐ[ℚ] L) (n : ℕ) : ∃ j, IsUnit (w.w293067 P n (w.v072991 β j)) := by
  classical
  by_contra w713276
  push Not at w713276
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ : Nonempty w.D := (w.v072991 β).index_nonempty
    apply w713276 j
    have : NeZero ((P : ℕ) ^ 0) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [← ZMod.natCast_zmod_val (w.w293067 P 0 (w.v072991 β j)), ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_one_right _ : Nat.Coprime _ 1)
  · have key : ∀ j, w.w293067 P 1 (w.v072991 β j) = 0 := by
      intro j
      have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      rw [← w.w680422 hP (j := 1) hn, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff,
        pow_one]
      exact w787320.w530422 P n _ (w713276 j)
    have h1 : w.w293067 P 1 (1 : 𝓞 L) = 0 := by
      rw [← (w.v072991 β).sum_repr 1, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, key j, zsmul_zero]
    have : Fact (1 < (P : ℕ) ^ 1) := ⟨by rw [pow_one]; exact P.2.one_lt⟩
    exact one_ne_zero ((w.w231350 hP 1).symm.trans h1)

theorem v420115 (a : 𝓞 L) : w.ι P hP a = 0 ↔ w.w293067 P 1 a = 0 := by
  have : NeZero ((P : ℕ) ^ 1) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [w.w850014 P hP a, w.w191849 hP, CharP.cast_eq_zero_iff (w637941 P) (P : ℕ)]
  constructor
  · intro h
    have hlt : (w.w834790 P hP 1 a).val < (P : ℕ) := by simpa using ZMod.val_lt (w.w834790 P hP 1 a)
    exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h hlt)
  · intro h
    simp [h]

theorem w687231 : Ideal.absNorm (RingHom.ker (w.w834790 P hP 1)) = (P : ℕ) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (w.w834790 P hP 1))).toEquiv,
    Nat.card_zmod, pow_one]

theorem w250257 {a : 𝓞 L} (h : w.w293067 P 1 a = 0) : ((P : ℕ) : ℤ) ∣ Algebra.norm ℤ a := by
  have hmem : a ∈ RingHom.ker (w.w834790 P hP 1) := by
    rw [RingHom.mem_ker, ← w.w191849 hP]
    exact h
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  rw [w.w687231 hP, Ideal.absNorm_span_singleton] at hd
  exact Int.natCast_dvd.2 hd

end w383377

theorem w122200 {ω : v052466} (hω : w.w231743 ω) {a : 𝓞 L} (ha : a ≠ 0) {Hn : ℝ}
    (hH : NumberField.house (a : L) ≤ Hn) (h1 : 1 ≤ Hn) :
    ω.w953472 ((Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ) fun P => ∀ hP : P ∈ w.w467740, w.ι P hP a ≠ 0 := by
  classical
  unfold v052466.w953472
  suffices key : ∀ T : Finset Nat.Primes, (∀ P ∈ T, P ∈ ω.S ∧ ¬ ∀ hP : P ∈ w.w467740, w.ι P hP a ≠ 0) →
      ∑ P ∈ T, ω.w P ≤ (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ by
    convert key (ω.S.filter fun P => ¬ ∀ hP : P ∈ w.w467740, w.ι P hP a ≠ 0) fun P hP => Finset.mem_filter.1 hP
  intro T w789912
  have w595136 : (Algebra.norm ℤ a).natAbs ≠ 0 := by
    rw [Ne, Int.natAbs_eq_zero, Algebra.norm_eq_zero_iff]
    exact ha
  have hdvd : ∀ P ∈ T, (P : ℕ) ∣ (Algebra.norm ℤ a).natAbs := by
    intro P w790002
    obtain ⟨-, w373821⟩ := w789912 P w790002
    push Not at w373821
    obtain ⟨hP, h0⟩ := w373821
    exact Int.natCast_dvd.1 (w.w250257 hP ((w.v420115 hP a).1 h0))
  have w463900 := w787320.w646080 T w595136 hdvd
  have hcard : Fintype.card w.D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
  have hpos : (0 : ℝ) < ((Algebra.norm ℤ a).natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero w595136
  have w587115 : Real.log ((Algebra.norm ℤ a).natAbs : ℝ) ≤ (Fintype.card w.D : ℝ) * Real.log Hn := by
    rw [hcard, ← Real.log_pow]
    exact Real.log_le_log hpos (w787320.w845856 hH)
  calc ∑ P ∈ T, ω.w P ≤ ∑ P ∈ T, Real.log (P : ℕ) / ω.Λ :=
        Finset.sum_le_sum fun P hP => ω.w719171 P (w789912 P hP).1
    _ = (∑ P ∈ T, Real.log (P : ℕ)) / ω.Λ := by rw [Finset.sum_div]
    _ ≤ (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ := by
      apply div_le_div_of_nonneg_right _ ω.w077387.le
      exact w463900.trans w587115

end w178017

end w883580.Field.v690086
