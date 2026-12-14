import P.M68012

set_option autoImplicit false
noncomputable section
namespace w810138.w292825
open Matrix Complex w810138.w047994
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open w810138.w527224 w810138.w557246

theorem w128906 {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ} (lp : l.Prime) (hc : Fintype.card κ ≤ l)
    {H : Matrix κ κ (ZMod l)} (hH : IsUnit H) : ∃ m : ℕ, ¬ l ∣ m ∧ H ^ (m * l) = 1 := by
  have := Fact.mk lp
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨1, lp.not_dvd_one, Subsingleton.elim _ _⟩
  obtain ⟨H, rfl⟩ := hH
  obtain ⟨r, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos H).ne' l lp.ne_one
  have e1 : ((H : Matrix κ κ (ZMod l)) ^ m - 1) ^ l ^ r = 0 := by
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, ← pow_mul, mul_comm, ← e,
      ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]
  have e2 := Matrix.aeval_self_charpoly ((H : Matrix κ κ (ZMod l)) ^ m - 1)
  rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨_, e1⟩).eq_zero, map_pow,
    Polynomial.aeval_X] at e2
  have w694113 := pow_eq_zero_of_le hc e2
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← pow_mul, sub_eq_zero] at w694113
  exact ⟨m, hm, w694113⟩

def w886607 (K : ℕ) (h : v460876 g ℤ) : Prop := w217070 K (hᵀ * J (Fin g) ℤ * h) (J (Fin g) ℤ)
def w145145 (K : ℕ) (v : w662671 g ℤ) (h : v460876 g ℤ) : Prop :=
  ∀ A B, w217070 K (h * A) (B * h) → w217070 K (h * v987712 v A) (v987712 v B * h)

theorem w064147 {K : ℕ} {h : v460876 g ℤ} (s : w886607 K h) : ∃ h', w293067 K h' * w293067 K h = 1 ∧ w293067 K h * w293067 K h' = 1 := by
  have : w293067 K (-(J (Fin g) ℤ * hᵀ * J (Fin g) ℤ)) * w293067 K h = 1 := by
    rw [← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul, ← mul_assoc hᵀ, w047994.w343131.1 s, ← map_mul,
      J_squared, map_neg, neg_neg, map_one]
  exact ⟨_, this, mul_eq_one_comm.1 this⟩
theorem w568830 {K : ℕ} {h : v460876 g ℤ} (s : w886607 K h) (n : ℕ) : w886607 K (h ^ n) := by
  induction n with
  | zero => simpa [w886607] using w696348 K _
  | succ n ih =>
    have := w944662 (w904567 (w904567 (w696348 K hᵀ) ih) (w696348 K h)) s
    rw [w886607, pow_succ, transpose_mul]
    simpa only [mul_assoc] using this
theorem w253688 {K : ℕ} {v : w662671 g ℤ} {h h' : v460876 g ℤ} (c : w217070 K h h') (m : w145145 K v h) : w145145 K v h' := by
  simp only [w145145, w047994.w343131, map_mul] at *
  rwa [← c]
theorem w880567 {K : ℕ} {v : w662671 g ℤ} {h : v460876 g ℤ} (s : w886607 K h) (m : w145145 K v h) (n : ℕ) : w145145 K v (h ^ n) := by
  obtain ⟨h', w674330, w399631⟩ := w064147 s
  induction n with
  | zero => intro A B c; simp only [pow_zero, one_mul, mul_one] at *; exact w845297 v c
  | succ n ih =>
    intro A B c
    have a := m A (h * A * h')
    have b := ih (h * A * h') B
    simp only [w047994.w343131, map_mul, pow_succ] at a b c ⊢
    rw [mul_assoc, a (by rw [mul_assoc _ (w293067 K h'), w674330, mul_one]), ← mul_assoc, b, mul_assoc]
    rw [← mul_assoc, ← mul_assoc, c, mul_assoc, mul_assoc, w399631, mul_one]
theorem w311449 (v : w662671 g ℤ) (A B : v460876 g ℤ) (e : ℤ) : v987712 v (A + e • B) = v987712 v A + e • v987712 v B := by
  ext i j
  simp only [v987712, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem w868788 (x A : v460876 g ℤ) : v987712 (w411305 x) A = x * A - A * x := by
  have k : ∀ a b : v460876 g ℤ, v987712 (kroneckerMap (· * ·) a bᵀ) A = a * A * b := fun a b => by
    ext i j
    simp only [v987712, of_apply, kroneckerMap_apply, transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have w456038 := k x 1
  have w475049 := k 1 x
  rw [transpose_one, mul_one] at w456038
  rw [one_mul] at w475049
  rw [← w456038, ← w475049]
  ext i j
  simp only [v987712, w411305, of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem v957874 {l : ℕ} (w702372 : 0 < l) {P Q X Y : v460876 g ℤ} (c : w217070 (2 * l * l) P Q)
    (e : P - Q = (2 * l : ℤ) • X + (2 * l : ℤ) • (2 * l : ℤ) • Y) : w385141 l X := fun i j => by
  have := c i j
  rw [e, ← smul_add, Matrix.smul_apply, smul_eq_mul] at this
  push_cast at this
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) this
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact (dvd_add_left ⟨2 * Y i j, by ring⟩).1 this
theorem w833642 {l : ℕ} (w702372 : 0 < l) {v : w662671 g ℤ} {N : v460876 g ℤ} (s : w886607 (2 * l * l) (1 + (2 * l : ℤ) • N))
    (m : w145145 (2 * l * l) v (1 + (2 * l : ℤ) • N)) : w685173 l v N := by
  refine ⟨v957874 w702372 s (Y := Nᵀ * J (Fin g) ℤ * N) ?_, w955015 fun A => ?_⟩
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add]
    module
  · have := m A (A + (2 * l : ℤ) • (N * A - A * N)) fun i j => by
      rw [show (1 + (2 * l : ℤ) • N) * A - (A + (2 * l : ℤ) • (N * A - A * N)) * (1 + (2 * l : ℤ) • N) =
        (2 * l : ℤ) • (2 * l : ℤ) • -((N * A - A * N) * N) by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg]
          module]
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact ⟨2 * (-((N * A - A * N) * N)) i j, by push_cast; ring⟩
    rw [w889865, w889865, w868788, w868788]
    refine v957874 w702372 this (Y := -(v987712 v (N * A - A * N) * N)) ?_
    rw [w311449]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg,
      smul_sub]
    module

theorem w790258 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : w521768 O σ) {b : ℂ} (a : IsAlgebraic ℚ b) (m : b ∈ O)
    (n : ℕ) : IsAlgebraic ℚ (σ^[n] b) ∧ O.valuation (σ^[n] b - b) < 1 := by
  induction n with
  | zero => exact ⟨a, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.algHom σ.toRingHom.toRatAlgHom, ?_⟩
    have := O.valuation.map_add_lt (h _ ih.1 (by
      simpa using add_mem ((O.valuation_le_one_iff _).1 ih.2.le) m)) ih.2
    rwa [sub_add_sub_cancel] at this
theorem w580361 {σ : ℂ ≃+* ℂ} {μ r : ℂ} (h : σ μ = μ) (e : σ r = μ * r) (n : ℕ) : σ^[n] r = μ ^ n * r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, h, e]; ring

theorem w050328 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : w521768 O σ) {l : ℕ} (lp : l.Prime)
    (w161593 : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D c : ℕ} {q : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (w674619 : IsAlgebraic ℚ U) (hω : ω ^ l = 1) (hi : ω ^ i ≠ 1) (ht : σ t = ω ^ i * t) (hU : σ^[n] U = ω ^ q * U)
    (w109557 : 0 < D) (w573381 : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd w109557.ne' l lp.ne_one
  have w855738 : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t w855738
  have w575353 : r ≠ 0 := by rintro rfl; exact t0 (zero_pow w855738.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ r = μ * r := ⟨σ r / r, (div_mul_cancel₀ _ w575353).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have w066881 : μ ^ l ^ (e + 1) = 1 := by rw [pow_succ, pow_mul, m1, ← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have w310890 : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at w066881
  have w341183 : O.valuation ((l ^ (e + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, w161593, one_pow]
  have v1 : O.valuation (U ^ s / r ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq (by simp [w575353]), ← pow_left_inj₀ zero_le' zero_le' w855738.ne', map_pow, map_pow,
      ← pow_mul, mul_comm, w573381, map_pow, ← pow_mul, ← pow_mul, mul_comm]
  have w674330 := (w790258 h ((w674619.pow s).mul ((ta.of_pow w855738).pow c).inv)
    ((O.valuation_le_one_iff _).1 (div_eq_mul_inv (U ^ s) _ ▸ v1.le)) n).2
  have hm : σ^[n] (U ^ s * (r ^ c)⁻¹) = σ^[n] U ^ s * (σ^[n] r ^ c)⁻¹ := by
    clear hU w674330
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_mul, map_inv₀, map_pow]
  rw [hm, hU, w580361 (w504587 h w341183 w066881) hμ, show (ω ^ q * U) ^ s * ((μ ^ n * r) ^ c)⁻¹ - U ^ s * (r ^ c)⁻¹ =
    ((ω ^ q) ^ s / (μ ^ n) ^ c - 1) * (U ^ s / r ^ c) by rw [mul_pow, mul_pow]; field_simp, map_mul, v1,
    mul_one] at w674330
  have w399631 := w233758 O.valuation w341183 (by
    rw [div_pow, pow_right_comm (μ ^ n), pow_right_comm μ, w066881, pow_right_comm (ω ^ q), ← zpow_natCast (ω ^ q),
      ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pow_succ' l, pow_mul, hω]
    simp) w674330
  rw [div_eq_one_iff_eq (by simp [w310890])] at w399631
  have pr : IsPrimitiveRoot μ (l ^ (e + 1)) := orderOf_eq_prime_pow (m1 ▸ hi) w066881 ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ w310890, div_eq_one_iff_eq (zpow_ne_zero _ w310890), Nat.cast_mul, mul_assoc ((l ^ e : ℕ) : ℤ),
      _root_.zpow_mul _ ((l ^ e : ℕ) : ℤ), zpow_natCast, m1, mul_assoc, mul_comm, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast,
      zpow_natCast, zpow_natCast, ← w399631]
    simp only [← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

end w810138.w292825
