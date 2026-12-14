import Mathlib

set_option autoImplicit false
noncomputable section
namespace w258468.w177945.w149251
variable {K M : Type} [Field K] [Field M]

theorem ext (s : K →+* M) (O : ValuationSubring K) : ∃ O' : ValuationSubring M, ∀ x, s x ∈ O' ↔ x ∈ O := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (s.comp O.subtype)
  refine ⟨A, fun x => ⟨fun hx => by_contra fun hn => ?_, fun hx => h ⟨x, hx⟩⟩⟩
  have hi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hn
  have x0 : x ≠ 0 := fun e => hn (e ▸ O.zero_mem)
  have hu : IsUnit ((s.comp O.subtype).codRestrict A.toSubring h ⟨x⁻¹, hi⟩) :=
    isUnit_iff_exists_inv.2 ⟨⟨s x, hx⟩, Subtype.ext (by
      show s x⁻¹ * s x = 1
      rw [← map_mul, inv_mul_cancel₀ x0, map_one])⟩
  obtain ⟨y, hy⟩ := (hl.map_nonunit _ hu).exists_right_inv
  have h1 : x⁻¹ * (y : K) = 1 := congrArg Subtype.val hy
  exact hn ((inv_mul_eq_one₀ x0).1 h1 ▸ y.2)

theorem v171196 (O : ValuationSubring K) (x : K) {y : K} (h : y ≠ 0) : O.valuation x ≤ O.valuation y ↔ x / y ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]

theorem v602423 (s : K →+* M) {O : ValuationSubring K} {O' : ValuationSubring M} (h : ∀ x, s x ∈ O' ↔ x ∈ O) :
    ∃ e : O.ValueGroup →*₀ O'.ValueGroup, (∀ x, e (O.valuation x) = O'.valuation (s x)) ∧ (∀ a b, e a ≤ e b ↔ a ≤ b) ∧
      (∀ a b, e (max a b) = max (e a) (e b)) ∧
      ∀ (ι : Type) (T : Finset ι) (f : ι → K), e (T.sup fun i => O.valuation (f i)) = T.sup fun i => O'.valuation (s (f i)) := by
  have le : ∀ x y, O'.valuation (s x) ≤ O'.valuation (s y) ↔ O.valuation x ≤ O.valuation y := fun x y => by
    by_cases w253539 : y = 0
    · simp [w253539]
    · rw [v171196 O x w253539, v171196 O' _ ((map_ne_zero s).2 w253539), ← map_div₀, h]
  choose r hr using O.valuation_surjective
  have ev : ∀ x, O'.valuation (s (r (O.valuation x))) = O'.valuation (s x) := fun x =>
    le_antisymm ((le _ _).2 (hr _).le) ((le _ _).2 (hr _).ge)
  let e : O.ValueGroup →*₀ O'.ValueGroup :=
    { toFun := fun γ => O'.valuation (s (r γ))
      map_zero' := by simpa using ev 0
      map_one' := by simpa using ev 1
      map_mul' := fun a b => by
        have := ev (r a * r b)
        rwa [map_mul O.valuation, hr, hr, map_mul, map_mul] at this }
  have l : ∀ a b, e a ≤ e b ↔ a ≤ b := fun a b => (le _ _).trans (by rw [hr, hr])
  have m : Monotone e := fun a b => (l a b).2
  refine ⟨e, ev, l, fun a b => m.map_max, fun ι T f => ?_⟩
  classical
  induction T using Finset.induction_on with
  | empty => exact map_zero e
  | insert i T _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih, ← ev]
    exact m.map_max

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem v321794 {a a' b H : Γ} {n n' m : ℕ} (h : a ≠ 0) (h' : a' ≠ 0) (h'' : b ≠ 0) (e : b * H ^ m = a * H ^ n * (a' * H ^ n')) :
    b / (a * a') * H ^ m ≤ H ^ (n + n') ∧ a * a' / b * H ^ (n + n') ≤ H ^ m := by
  have e' : b * H ^ m = a * a' * H ^ (n + n') := by rw [e, pow_add, mul_mul_mul_comm]
  constructor
  · rw [div_mul_eq_mul_div, e', mul_div_cancel_left₀ _ (mul_ne_zero h h')]
  · rw [div_mul_eq_mul_div, ← e', mul_div_cancel_left₀ _ h'']

theorem v113116 {ι : Type} [Fintype ι] {p f g : ι → Γ} {a a' b H : Γ} {n n' : ℕ} (h' : a' ≠ 0) (H0 : H ≠ 0)
    (l : ∀ s, p s * f s ≤ g s) (f670928 : ∏ s, p s = b) (w160708 : ∏ s, f s = a * H ^ n) (eg : ∏ s, g s = a' * H ^ n') :
    b * a / a' * H ^ n ≤ H ^ n' ∧ (n ≤ n' → ∀ s, p s ≠ 0 → b * a / a' / p s * g s ≤ f s * H ^ (n' - n)) := by
  classical
  have e : ∏ s, p s * f s = b * a * H ^ n := by rw [Finset.prod_mul_distrib, f670928, w160708, mul_assoc]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_iff.2 h'), ← e, mul_comm, ← eg]
    exact Finset.prod_le_prod' fun s _ => l s
  intro hn s p0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)] at e eg
  have r : ∏ t ∈ Finset.univ.erase s, p t * f t ≤ ∏ t ∈ Finset.univ.erase s, g t := Finset.prod_le_prod' fun t _ => l t
  generalize ∏ t ∈ Finset.univ.erase s, p t * f t = R at e r
  generalize ∏ t ∈ Finset.univ.erase s, g t = R' at eg r
  rw [Nat.add_sub_cancel_left, div_div, div_mul_eq_mul_div, div_le_iff₀ (zero_lt_iff.2 (mul_ne_zero h' p0))]
  refine le_of_mul_le_mul_right ?_ (zero_lt_iff.2 (pow_ne_zero n H0))
  calc b * a * g s * H ^ n = p s * f s * g s * R := by rw [mul_right_comm, ← e, mul_right_comm]
    _ ≤ p s * f s * g s * R' := mul_le_mul_right r _
    _ = f s * H ^ m * (a' * p s) * H ^ n := by rw [mul_assoc, eg, pow_add]; ac_rfl

end w258468.w177945.w149251
