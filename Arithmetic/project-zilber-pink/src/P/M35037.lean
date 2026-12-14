import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w725849
open Ideal (span)
variable {p : ℕ} {O : Type} [CommRing O] {φ : O →+* O}
theorem w858303 [IsLocalRing O] (hp : p.Prime) (h : ¬ IsUnit (p : O)) {c : ℕ} (hc : c < p) : IsUnit (c.factorial : O) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := O) ((Nat.Prime.coprime_iff_not_dvd hp).2 (mt hp.dvd_factorial.1 hc.not_ge))
  exact isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u => h (isUnit_of_mul_isUnit_right u))
theorem w652169 {F : Type} [Field F] [CharZero F] (A : Subring ℚ) (h : A →+* F) (q : A) : h q = (q.1 : F) := by
  have e : q * (q.1.den : A) = (q.1.num : A) := Subtype.ext (by simp)
  have := congrArg h e
  rw [map_mul, map_natCast, map_intCast] at this
  rw [Rat.cast_def, ← this, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 q.1.den_nz)]
variable (P : IsRegular (p : O) ∧ IsAdicComplete (span {(p : O)}) O) (M : (span {(p : O)}).IsMaximal)
include M
theorem v885041 : ¬ IsUnit (p : O) := fun u => M.ne_top (Ideal.span_singleton_eq_top.2 u)
theorem w944729 (hp : p.Prime) (a : O) (h : (p : O) ∣ a ^ p - a) : ∃ z : ℤ, (p : O) ∣ a - z := by
  have := Fact.mk hp
  let := Ideal.Quotient.field (span {(p : O)})
  have : CharP (O ⧸ span {(p : O)}) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _)]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  obtain ⟨z, hz⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := Ideal.Quotient.mk (span {(p : O)}) a)).2
    (by rw [← map_pow]; exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)))
  exact ⟨z, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (by rw [← hz, map_intCast]))⟩
include P
theorem w841299 {b : O} (h : ¬ (p : O) ∣ b) : IsUnit b := by
  have := P.2
  obtain ⟨y, i, hi, e⟩ := M.exists_inv (mt Ideal.mem_span_singleton.1 h)
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ hi) (-1)
  rw [show i * -1 + 1 = y * b by linear_combination -e] at this
  exact isUnit_of_mul_isUnit_right this
theorem v236714 {a : O} (h : a ≠ 0) : ∃ (k : ℕ) (u : Oˣ), a = p ^ k * u := by
  have := P.2
  obtain ⟨k, hk⟩ : ∃ k, ¬ (p : O) ^ k ∣ a := not_forall.1 fun f => h (IsHausdorff.haus' (I := span {(p : O)}) a fun k => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact f k)
  induction k with
  | zero => simp at hk
  | succ k ih =>
    by_cases c : (p : O) ^ k ∣ a
    · obtain ⟨b, rfl⟩ := c
      exact ⟨k, (w841299 P M fun d => hk (pow_succ (p : O) k ▸ mul_dvd_mul_left _ d)).unit, rfl⟩
    · exact ih c
variable (hp : p.Prime) (L : ∀ f, φ f - f ^ p ∈ span {(p : O)})
include hp L
theorem w110703 (k : ℕ) : ∀ a : O, (p : O) ^ k ∣ φ a - a → ∃ z : ℤ, (p : O) ^ k ∣ a - z := by
  induction k with
  | zero => exact fun _ _ => ⟨0, by simp⟩
  | succ k ih =>
    rintro a ⟨c, hc⟩
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (L a)
    obtain ⟨z, b, e⟩ := w944729 M hp a ⟨p ^ k * c - d, by linear_combination hc - hd⟩
    have e' := congrArg φ e
    rw [map_sub, map_mul, map_intCast, map_natCast] at e'
    obtain ⟨y, d, hd⟩ := ih b ⟨c, P.1.left (by dsimp only; linear_combination hc - e' + e)⟩
    exact ⟨z + p * y, d, by push_cast; linear_combination e + p * hd⟩
theorem w348245 : ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : O →+* F) (ψ : F →+* F) (V : ValuationSubring F) (ϖ : Fˣ),
    Function.Injective f ∧ (∀ a, ψ (f a) = f (φ a)) ∧ (∀ a, a ∈ V ↔ ∃ b, f b = a) ∧ ϖ.1 = p ∧
    (∀ a : Fˣ, ∃ (r : ℤ) (u : Oˣ), a = ϖ ^ r * Units.map f.toMonoidHom u) ∧ ∀ a b, ψ a - a = f b → ∃ (q : ℚ) (b : O), a = f b + q := by
  have : Nontrivial O := not_subsingleton_iff_nontrivial.1 fun _ => v885041 M (isUnit_of_subsingleton _)
  have w510753 : ∀ (k : ℕ) {u : O}, IsUnit u → IsRegular ((p : O) ^ k * u) := fun k _ u => (P.1.pow k).mul u.isRegular
  have : NoZeroDivisors O := ⟨fun {a b} h => or_iff_not_imp_left.2 fun c => by
    obtain ⟨k, u, rfl⟩ := v236714 P M c
    exact (w510753 k u.isUnit).left (by simpa using h)⟩
  have : IsDomain O := NoZeroDivisors.to_isDomain O
  have : CharZero O := by
    obtain ⟨q, hq⟩ := CharP.exists O
    rcases CharP.char_is_prime_or_zero O q with h | rfl
    · by_cases e : q = p
      · exact absurd (e ▸ CharP.cast_eq_zero O q) P.1.ne_zero
      · obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := O) ((Nat.coprime_primes h hp).2 e)
        rw [CharP.cast_eq_zero, mul_zero, zero_add] at e
        exact absurd (IsUnit.of_mul_eq_one_right b e) (v885041 M)
    · exact CharP.charP_to_charZero O
  obtain ⟨F, _, _, _⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra O F), IsFractionRing O F := ⟨FractionRing O, _, _, inferInstance⟩
  let f := algebraMap O F
  have w379032 : Function.Injective f := IsFractionRing.injective O F
  have := charZero_of_injective_algebraMap w379032
  have pi : Function.Injective (f.comp φ) := (injective_iff_map_eq_zero _).2 fun a h => by_contra fun c => by
    obtain ⟨k, u, rfl⟩ := v236714 P M c
    have : φ _ = 0 := w379032 (h.trans f.map_zero.symm)
    rw [map_mul, map_pow, map_natCast] at this
    exact (w510753 k (u.isUnit.map φ)).ne_zero this
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have den : ∀ a : F, ∃ (k : ℕ) (b : O), a * p ^ k = f b := fun a => by
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := O) a
    obtain ⟨k, u, rfl⟩ := v236714 P M (nonZeroDivisors.ne_zero hy)
    refine ⟨k, x * u⁻¹.1, ?_⟩
    have := (u.isUnit.map f).ne_zero
    rw [map_mul, map_mul, map_pow, map_natCast, map_units_inv]
    field_simp
    exact mul_comm _ _
  have w249014 : ∀ a : Fˣ, ∃ (r : ℤ) (u : Oˣ), a = Units.mk0 _ p0 ^ r * Units.map f.toMonoidHom u := fun a => by
    obtain ⟨k, b, e⟩ := den a
    obtain ⟨j, u, rfl⟩ := v236714 P M (a := b) fun c => mul_ne_zero a.ne_zero (pow_ne_zero k p0) (by rw [e, c, map_zero])
    refine ⟨j - k, u, Units.ext ?_⟩
    rw [map_mul, map_pow, map_natCast] at e
    simp [zpow_sub₀ p0]
    field_simp
    exact e
  have w857491 : ∀ (k : ℕ) (u : Oˣ), (Units.mk0 _ p0 ^ (k : ℤ) * Units.map f.toMonoidHom u).1 ∈ f.range := fun k u => ⟨p ^ k * u, by simp⟩
  refine ⟨F, inferInstance, inferInstance, f, IsFractionRing.lift pi, .ofSubring f.range fun a => ?_, Units.mk0 _ p0, w379032,
    fun a => IsFractionRing.lift_algebraMap pi a, fun a => Iff.rfl, rfl, w249014, fun a b h => ?_⟩
  · by_cases c : a = 0
    · exact .inl (c ▸ zero_mem _)
    obtain ⟨r, u, e⟩ := w249014 (Units.mk0 a c)
    obtain ⟨k, rfl | rfl⟩ := r.eq_nat_or_neg
    · exact .inl (by have := w857491 k u; rwa [← e] at this)
    · exact .inr (by
        have := w857491 k u⁻¹
        rwa [show Units.mk0 _ p0 ^ (k : ℤ) * Units.map f.toMonoidHom u⁻¹ = (Units.mk0 a c)⁻¹ by rw [e, mul_inv, zpow_neg, inv_inv, map_inv],
          Units.val_inv_eq_inv_val] at this)
  · obtain ⟨k, d, e⟩ := den a
    have e' := congrArg (IsFractionRing.lift pi) e
    rw [map_mul, map_pow, map_natCast, IsFractionRing.lift_algebraMap, RingHom.comp_apply] at e'
    obtain ⟨z, y, hy⟩ := w110703 P M hp L k d ⟨b, w379032 (by
      rw [map_sub, map_mul, map_pow, map_natCast]; linear_combination (p : F) ^ k * h - e' + e)⟩
    have := congrArg f hy
    rw [map_sub, map_mul, map_pow, map_natCast, map_intCast] at this
    refine ⟨z / p ^ k, y, ?_⟩
    push_cast
    field_simp
    linear_combination e + this
end w581521.w725849
