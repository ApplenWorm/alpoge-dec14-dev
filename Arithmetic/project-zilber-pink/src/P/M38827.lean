import P.M24247
import P.M91952
import P.M84747
import P.M36237

set_option autoImplicit false
noncomputable section
namespace w581521.N.w334136
open MvPowerSeries w810138.w250134
open Finsupp (degree single)

macro "pb" : tactic => `(tactic| repeat' with_reducible first
  | exact w497977.const _ | exact w497977.v011996 | apply w497977.add | apply w497977.mul | apply w497977.pow)
def w224615 (k : IntermediateField ℚ ℂ) (D : ℕ) (a : ℂ) : Prop := a ∈ k ∧ IsIntegral ℤ (D * a) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ a‖ ≤ D
variable {k : IntermediateField ℚ ℂ} {D D' m e n M : ℕ} {a b : ℂ}
theorem w703345 (m : ℕ) : IsIntegral ℤ (m : ℂ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := m)
theorem w224615.mul (h : w224615 k D a) (h' : w224615 k D' b) : w224615 k (D * D') (a * b) :=
  ⟨mul_mem h.1 h'.1, by rw [Nat.cast_mul, mul_mul_mul_comm]; exact h.2.1.mul h'.2.1, fun τ => by
    rw [map_mul, norm_mul, Nat.cast_mul]
    exact mul_le_mul (h.2.2 τ) (h'.2.2 τ) (norm_nonneg _) (Nat.cast_nonneg _)⟩
theorem w486835 (h : m ≤ D) : w224615 k D m := ⟨natCast_mem _ _, (w703345 D).mul (w703345 m), fun τ => by simpa using h⟩
theorem w592270 : w224615 k D 0 := by simpa using w486835 (k := k) D.zero_le
theorem w043612 (h : 0 < D) : w224615 k D 1 := by simpa using w486835 (k := k) h
theorem w224615.up (h : w224615 k D a) (hd : D ∣ D') (h0 : 0 < D') : w224615 k D' a := by
  obtain ⟨c, rfl⟩ := hd
  simpa using h.mul (w043612 (Nat.pos_of_mul_pos_left h0))
theorem w224615.le (h : w224615 k (D ^ e) a) (h0 : 0 < D) (he : e ≤ m) : w224615 k (D ^ m) a := h.up (pow_dvd_pow D he) (by positivity)
theorem w224615.v480196 (h : w224615 k D a) : w224615 k D (-a) :=
  ⟨neg_mem h.1, by rw [mul_neg]; exact h.2.1.neg, fun τ => by rw [map_neg, norm_neg]; exact h.2.2 τ⟩
theorem w224615.pow (h : w224615 k D a) (j : ℕ) : w224615 k (D ^ j) (a ^ j) := by
  induction j with
  | zero => exact pow_zero a ▸ w043612 one_pos
  | succ j ih => exact pow_succ a j ▸ ih.mul h
theorem w769672 {J : Type} {s : Finset J} {f : J → ℂ} (h : ∀ j ∈ s, w224615 k D (f j)) (hs : s.card ≤ m) : w224615 k (D * m) (∑ j ∈ s, f j) :=
  ⟨sum_mem fun j hj => (h j hj).1, by
    rw [Nat.cast_mul, mul_right_comm, Finset.mul_sum]
    exact (IsIntegral.sum _ fun j hj => (h j hj).2.1).mul (w703345 m), fun τ => by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => (h j hj).2.2 τ).trans ?_)
    rw [nsmul_eq_mul, mul_comm]
    exact_mod_cast Nat.mul_le_mul_left D hs⟩
theorem w224615.add (h : w224615 k D a) (h' : w224615 k D b) (hm : 2 ≤ m) : w224615 k (D * m) (a + b) := by
  simpa using w769672 (s := Finset.univ) (f := ![a, b]) (fun j _ => Fin.forall_fin_two (p := fun j => w224615 k D (![a, b] j)).2 ⟨h, h'⟩ j) hm
theorem w689697 {S : Set ℂ} (h : w117227 k S (2 ^ e)) : ∃ D, 0 < D ∧ D ≤ 2 ^ (2 * e) ∧ ∀ a ∈ S, w224615 k D a := by
  obtain ⟨d, d0, d1, h⟩ := h
  refine ⟨d * 2 ^ e, by positivity, ?_, fun a ha => ⟨(h a ha).1, ?_, fun τ => ((h a ha).2.2 τ).trans ?_⟩⟩
  · rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (by exact_mod_cast d1)
  · rw [Nat.cast_mul, mul_right_comm]
    exact (h a ha).2.1.mul (w703345 _)
  · exact_mod_cast Nat.le_mul_of_pos_left _ d0
theorem w519644 {S : Set ℂ} (h0 : 0 < D) (h1 : D ≤ 2 ^ e) (h : ∀ a ∈ S, w224615 k D a) : w117227 k S (2 ^ e) :=
  have : (D : ℝ) ≤ 2 ^ e := by exact_mod_cast h1
  ⟨D, h0, this, fun a ha => ⟨(h a ha).1, (h a ha).2.1, fun τ => ((h a ha).2.2 τ).trans this⟩⟩
theorem rec {ι J : Type} (hD : 2 ≤ D) (A : ι → Prop) (r : ι → ℕ) (a : ι → ℂ) (h : ∀ i, A i → ∃ (s : Finset J) (b : ℂ) (c : J → ℂ)
    (g : J → ι), s.card ≤ D ∧ w224615 k (D ^ e) b ∧ a i = b + ∑ j ∈ s, c j * a (g j) ∧
      ∀ j ∈ s, c j = 0 ∨ w224615 k (D ^ e) (c j) ∧ A (g j) ∧ r (g j) < r i) (N : ℕ) :
    ∀ i, A i → r i < N → w224615 k (D ^ ((e + 2) * N)) (a i) := by
  induction N with
  | zero => exact fun i _ h => absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro i hi hr
    obtain ⟨s, b, c, g, h1, h2, h3, h4⟩ := h i hi
    have := w769672 (k := k) (D := D ^ (e + (e + 2) * N)) (f := fun j => c j * a (g j)) (fun j hj => (h4 j hj).elim
      (fun z => by simpa [z] using w592270) fun z => pow_add D _ _ ▸ z.1.mul (ih _ z.2.1 (by omega))) h1
    rw [h3, show (e + 2) * (N + 1) = e + (e + 2) * N + 1 + 1 by ring]
    exact (h2.le (by omega) (by omega)).add this hD
theorem solve {J : Type} {s : Finset J} {c y : J → ℂ} (h0 : a ≠ 0) (h : b * a = ∑ j ∈ s, y j * c j) :
    b = 0 + ∑ j ∈ s, c j * a⁻¹ * y j := by
  rw [zero_add, ← mul_inv_cancel_right₀ h0 b, h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring
section
variable [FiniteDimensional ℚ k]
theorem w361913 : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
theorem w224615.v308409 (h : w224615 k D a) (h0 : 0 < D) : ∃ D', 0 < D' ∧ D' ≤ D ^ (4 * Module.finrank ℚ k + 1) ∧ w224615 k D' a⁻¹ := by
  classical
  by_cases a0 : a = 0
  · exact ⟨1, one_pos, Nat.one_le_pow _ _ h0, by simpa [a0] using w592270⟩
  let b : k := ⟨D * a, mul_mem (natCast_mem _ _) h.1⟩
  have w109557 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have w747348 : IsIntegral ℤ b := (isIntegral_algHom_iff (k.val.restrictScalars ℤ) k.val.injective).1 h.2.1
  have w583709 : ∀ s : Finset (k →ₐ[ℚ] ℂ), ‖∏ σ ∈ s, σ b‖ ≤ D ^ (2 * Module.finrank ℚ k) := fun s => by
    have D1 : (1 : ℝ) ≤ D := by exact_mod_cast h0
    rw [norm_prod, pow_mul, ← AlgHom.card ℚ k ℂ]
    refine (Finset.prod_le_prod₀ (g := fun _ => (D : ℝ) ^ 2) (fun _ _ => norm_nonneg _) fun σ _ => ?_).trans
      ((Finset.prod_const _).trans_le (pow_le_pow_right₀ (one_le_pow₀ D1) s.card_le_univ))
    obtain ⟨τ, hτ⟩ := (w810138.F.w094303 k.toSubfield w361913).1 σ.toRingHom
    exact (congrArg norm (hτ b)).ge.trans ((((w486835 le_rfl).mul h).2.2 τ).trans_eq (by push_cast; ring))
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ w747348)
  have w314287 : N ≠ 0 := fun e => mul_ne_zero w109557 a0 (congrArg Subtype.val (Algebra.norm_eq_zero_iff.1 (hN.symm.trans (by simp [e]))))
  have w966260 : (N : ℂ) = ∏ σ : k →ₐ[ℚ] ℂ, σ b := by rw [← Algebra.norm_eq_prod_embeddings, ← hN]; simp
  have N2 : ∀ τ : ℂ ≃+* ℂ, ∃ s : Finset (k →ₐ[ℚ] ℂ), N * τ a⁻¹ = D * ∏ σ ∈ s, σ b := fun τ => ⟨Finset.univ.erase
      (τ.toRingHom.toRatAlgHom.comp k.val), by
    rw [w966260, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (τ.toRingHom.toRatAlgHom.comp k.val)), mul_right_comm]
    exact congrArg₂ (· * ·) (show τ (D * a) * τ a⁻¹ = D by rw [← map_mul, mul_inv_cancel_right₀ a0, map_natCast]) rfl⟩
  have w447294 : ‖(N : ℂ)‖ = N.natAbs := by rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  have w677466 : (1 : ℝ) ≤ N.natAbs := by exact_mod_cast Int.natAbs_pos.2 w314287
  refine ⟨D ^ (2 * Module.finrank ℚ k + 1) * N.natAbs, Nat.mul_pos (by positivity) (Int.natAbs_pos.2 w314287), ?_, inv_mem h.1, ?_,
    fun τ => ?_⟩
  · refine (Nat.mul_le_mul_left _ (show _ ≤ D ^ (2 * Module.finrank ℚ k) from ?_)).trans_eq (by ring)
    exact_mod_cast w447294.ge.trans (w966260 ▸ w583709 _)
  · obtain ⟨s, hs⟩ := N2 (.refl ℂ)
    have : IsIntegral ℤ (N * a⁻¹) := hs.symm ▸ (w703345 D).mul (IsIntegral.prod _ fun σ _ => map_isIntegral_int σ w747348)
    rw [Nat.cast_mul, mul_assoc, Nat.cast_natAbs]
    rcases abs_choice N with e | e <;> rw [e]
    · exact (w703345 _).mul this
    · rw [Int.cast_neg, neg_mul]
      exact (w703345 _).mul this.neg
  · obtain ⟨s, hs⟩ := N2 τ
    have := congrArg norm hs
    rw [norm_mul, norm_mul, w447294, Complex.norm_natCast] at this
    rw [Nat.cast_mul, Nat.cast_pow, pow_succ']
    exact ((le_mul_of_one_le_left (norm_nonneg _) w677466).trans (this.trans_le (mul_le_mul_of_nonneg_left (w583709 s) (by positivity)))).trans
      (le_mul_of_one_le_right (by positivity) w677466)
theorem w225001 {J : Type} (s : Finset J) {f : J → ℂ} (h0 : 0 < D) (h : ∀ j ∈ s, w224615 k (D ^ e) (f j)) (hs : s.card ≤ m) :
    ∃ D', D ∣ D' ∧ 0 < D' ∧ D' ≤ D ^ (e * (4 * Module.finrank ℚ k + 1) * m + 1) ∧ ∀ j ∈ s, w224615 k D' (f j)⁻¹ := by
  choose! d d0 d1 d2 using fun j hj => (h j hj).v308409 (by positivity)
  have := Nat.mul_pos (Finset.prod_pos d0) h0
  refine ⟨_, Dvd.intro_left _ rfl, this, Nat.mul_le_mul_right D ((Finset.prod_le_pow_card _ _ _ d1).trans ?_),
    fun j hj => (d2 j hj).up ((Finset.dvd_prod_of_mem d hj).mul_right D) this⟩
  rw [← pow_mul, ← pow_mul, ← mul_assoc]
  exact Nat.pow_le_pow_right h0 (Nat.mul_le_mul_left _ hs)
theorem w115031 (s : Finset ℂ) (h : ∀ a ∈ s, a ∈ k) : ∃ D, 0 < D ∧ ∀ a ∈ s, w224615 k D a := by
  have : ∀ a ∈ s, ∃ D, 0 < D ∧ w224615 k D a := fun a ha => by
    obtain ⟨d, d0, d1⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
      ((Algebra.IsAlgebraic.isAlgebraic (⟨a, h a ha⟩ : k)).algHom k.val)).exists_integral_multiple
    obtain ⟨B, hB⟩ := Finite.exists_le fun σ : k →ₐ[ℚ] ℂ => ⌈‖σ ⟨a, h a ha⟩‖⌉₊
    have d2 := Int.natAbs_pos.2 d0
    refine ⟨(B + 1) * (d.natAbs * d.natAbs), by positivity, h a ha, ?_, fun τ =>
      (Nat.ceil_le.1 (hB (τ.toRingHom.toRatAlgHom.comp k.val))).trans (Nat.cast_le.2 ?_)⟩
    · rw [Nat.cast_mul, mul_assoc, ← Int.cast_natCast (_ * _), Int.natAbs_mul_self, ← zsmul_eq_mul, mul_smul]
      exact (w703345 _).mul (d1.smul d)
    · exact B.le_succ.trans (Nat.le_mul_of_pos_right _ (by positivity))
  choose! d d0 d1 using this
  exact ⟨_, Finset.prod_pos d0, fun a ha => (d1 a ha).up (Finset.dvd_prod_of_mem d ha) (Finset.prod_pos d0)⟩
end

abbrev v071449 (n : ℕ) := MvPowerSeries (Fin n) ℂ
def w279451 (n M : ℕ) : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le M).toFinset
theorem w299174 {ν : Fin n →₀ ℕ} : ν ∈ w279451 n M ↔ degree ν ≤ M := Set.Finite.mem_toFinset _
theorem w789014 : (w279451 n M).card ≤ (M + 1) ^ n := by
  simpa using Finset.card_le_card_of_injOn (s := w279451 n M) (t := Fintype.piFinset fun _ : Fin n => Finset.range (M + 1)) (fun ν => ⇑ν)
    (fun ν h => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Finsupp.le_degree i ν).trans (w299174.1 h))))) DFunLike.coe_injective.injOn
def w632181 (k : IntermediateField ℚ ℂ) (M D : ℕ) (f : v071449 n) : Prop := ∀ ν, degree ν ≤ M → w224615 k D (coeff ν f)
theorem w632181.mul {f g : v071449 n} (h : w632181 k M D f) (h' : w632181 k M D' g) (hm : (M + 1) ^ n ≤ m) : w632181 k M (D * D' * m) (f * g) := fun ν hν => by
  have : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal ν, degree p.1 + degree p.2 ≤ M := fun p hp => by rwa [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
  rw [coeff_mul]
  exact w769672 (fun p hp => (h _ (le_self_add.trans (this p hp))).mul (h' _ (le_add_self.trans (this p hp))))
    ((Finset.card_le_card_of_injOn Prod.fst (fun p hp => Finset.mem_coe.2 (w299174.2 (le_self_add.trans (this p hp))))
      fun p hp q hq e => Prod.ext e (add_left_cancel (a := q.1) (((congrArg (· + p.2) e).symm.trans
        (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hq).symm))).trans
          (w789014.trans hm))
theorem v777704 {P : (Fin n →₀ ℕ) → Prop} (h0 : P 0) (h1 : ∀ ν i, P ν → P (ν + single i 1)) (ν : Fin n →₀ ℕ) : P ν :=
  Finsupp.induction ν h0 fun i m f _ _ h => Nat.rec (motive := fun m => P (single i m + f)) (by simpa using h)
    (fun m ih => by rw [Finsupp.single_add i m 1, add_right_comm]; exact h1 _ _ ih) m
abbrev v454453 {R : Type} [CommMonoid R] (z : Fin n → R) (ν : Fin n →₀ ℕ) : R := ν.prod fun j m => z j ^ m
theorem w585104 {R : Type} [CommMonoid R] (z : Fin n → R) (ν : Fin n →₀ ℕ) (i : Fin n) : v454453 z (ν + single i 1) = v454453 z ν * z i := by
  simp [v454453, Finsupp.prod_add_index', pow_add]
theorem w717339 (ν : Fin n →₀ ℕ) (i : Fin n) : degree (ν + single i 1) = degree ν + 1 := by simp
theorem w561143 {μ : Fin n → ℂ} (h : ∀ i, w224615 k D (μ i)) : ∀ ν, w224615 k (D ^ degree ν) (v454453 μ ν) :=
  v777704 (by simpa using w043612 one_pos) fun ν i ih => by rw [w585104, w717339]; exact ih.mul (h i)
theorem w450837 {z : Fin n → v071449 n} (h : ∀ i, w632181 k M D (z i)) (hD : (M + 1) ^ n ≤ D) : ∀ ν, w632181 k M (D ^ (2 * degree ν)) (v454453 z ν) :=
  v777704 (fun ν _ => by
    rw [v454453, Finsupp.prod_zero_index, coeff_one]
    split_ifs
    exacts [w043612 (by simp), w592270]) fun ν i ih => by rw [w585104, w717339]; exact ih.mul (h i) hD
variable {ψ : Fin n → v071449 n}
theorem w536570 (h : ∀ i, (ψ i).constantCoeff = 0) : ∀ ν, ((degree ν : ℕ) : ℕ∞) ≤ (v454453 ψ ν).order := v777704 (by simp) fun ν i ih => by
  rw [w585104, w717339, Nat.cast_succ]
  exact (add_le_add ih (one_le_order_iff_constCoeff_eq_zero.2 (h i))).trans le_order_mul
theorem lead {Λ : Fin n → ℂ} (h : ∀ i, (ψ i).constantCoeff = 0) (h' : ∀ i, 2 ≤ (ψ i - Λ i • X i).order) {ν l : Fin n →₀ ℕ}
    (hl : degree l ≤ degree ν) : coeff l (v454453 ψ ν) = if l = ν then v454453 Λ ν else 0 := by
  have : ∀ ν, ((degree ν : ℕ) + 1 : ℕ∞) ≤ (v454453 ψ ν - v454453 Λ ν • v454453 X ν).order := v777704 (by simp) fun ν i ih => by
    rw [w585104, w585104, w585104, w717339, Nat.cast_succ, ← smul_mul_smul_comm, ← sub_add_sub_cancel _ (v454453 Λ ν • v454453 X ν * ψ i),
      ← sub_mul, ← mul_sub]
    refine (le_min ((add_le_add ih (one_le_order_iff_constCoeff_eq_zero.2 (h i))).trans le_order_mul) ?_).trans min_order_le_add
    exact ((add_assoc _ _ _).trans_le (add_le_add ((w536570 constantCoeff_X ν).trans le_order_smul) (h' i))).trans le_order_mul
  have := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hl) (this ν) : ((degree l : ℕ) : ℕ∞) < _)
  rw [map_sub, sub_eq_zero, map_smul, show v454453 X ν = _ from (monomial_one_eq ν).symm, coeff_monomial] at this
  simpa using this
theorem exp (h : ∀ i, (ψ i).constantCoeff = 0) (f : v071449 n) {ν : Fin n →₀ ℕ} (hν : degree ν ≤ M) :
    coeff ν (f.subst ψ) = ∑ μ ∈ w279451 n M, coeff μ f * coeff ν (v454453 ψ μ) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero h)]
  exact finsum_eq_sum_of_support_subset _ fun μ hμ => Finset.mem_coe.2 (w299174.2 (le_trans (Nat.cast_le.1
    ((w536570 h μ).trans (order_le (right_ne_zero_of_mul hμ)))) hν))

theorem v957874 : w013658 := by
  intro n k _ φ z Λ c₀ h1 h2 h3 h4 h5
  have z0 : ∀ i ν, degree ν < 2 → coeff ν (z i) = coeff ν (X i : v071449 n) := fun i ν h =>
    sub_eq_zero.1 ((map_sub _ _ _).symm.trans (coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast h) (h3 i))))
  have w617143 : ∀ i, (z i).constantCoeff = 0 := fun i => (z0 i 0 (by simp)).trans (constantCoeff_X i)
  have f1 : ∀ i, 2 ≤ (φ i - Λ i • X i).order := fun i => nat_le_order (n := 2) fun ν h => by
    have := exp h2 (z i - X i) (Nat.le_of_lt_succ h)
    rw [subst_sub (hasSubst_of_constantCoeff_zero h2), subst_X (hasSubst_of_constantCoeff_zero h2), h4, map_sub, map_smul, z0 i ν h,
      Finset.sum_eq_zero fun μ hμ => by rw [map_sub, z0 i μ (Nat.lt_succ_of_le (w299174.1 hμ)), sub_self, zero_mul]] at this
    rw [map_sub, map_smul, ← neg_sub, this, neg_zero]
  obtain ⟨c, hc⟩ : w497977 fun M => (2 * (M + 2) ^ c₀ + 2 * M + (M + 1) ^ (n + 1)) * ((M + 1) * (4 * Module.finrank ℚ k + 1) *
    (n * (M + 1) ^ n) + 1) * ((2 * M + 1 + 2) * (M + 1)) * ((3 * M + 2) * (M + 1)) := by pb
  refine ⟨c, fun ψ μ H M₀ w911673 h7 w376869 => ?_⟩
  have m1 : M₀ ≤ M₀ + H + 2 ∧ H ≤ M₀ + H + 2 ∧ 2 ≤ M₀ + H + 2 := by omega
  generalize M₀ + H + 2 = M at m1
  obtain ⟨D₁, a1, a2, a3⟩ := w689697 (h1 M)
  obtain ⟨D₂, w747348, w583709, w462446⟩ := w689697 w911673
  obtain ⟨D₃, d1, d2, d3, w485701⟩ : ∃ D, (M + 1) ^ (n + 1) ≤ D ∧ D ≤ 2 ^ (2 * (M + 2) ^ c₀ + 2 * M + (M + 1) ^ (n + 1)) ∧
      (∀ i, w632181 k M D (φ i)) ∧ ∀ i, w224615 k D (μ i) := ⟨D₁ * D₂ * (M + 1) ^ (n + 1), Nat.le_mul_of_pos_left _ (by positivity), by
    rw [pow_add 2, pow_add 2]
    exact Nat.mul_le_mul (Nat.mul_le_mul a2 (w583709.trans (Nat.pow_le_pow_right two_pos (by omega)))) Nat.lt_two_pow_self.le,
    fun i ν h => (a3 _ ⟨i, ν, h, rfl⟩).up ⟨_, mul_assoc _ _ _⟩ (by positivity),
    fun i => (w462446 _ ⟨i, rfl⟩).up ((Dvd.intro_left _ rfl).mul_right _) (by positivity)⟩
  have w531433 : 2 ≤ D₃ := (m1.2.2.trans M.le_succ).trans ((Nat.le_self_pow n.succ_ne_zero _).trans d1)
  have w644158 : ∀ i, w224615 k D₃ (Λ i) := fun i => by
    have := lead h2 f1 (le_refl (degree (single i 1)))
    simp only [v454453, pow_zero, Finsupp.prod_single_index, pow_one, if_true] at this
    exact this ▸ d3 i _ (by simp; omega)
  have w933416 : ∀ p ∈ Finset.univ ×ˢ w279451 n M, w224615 k (D₃ ^ (M + 1)) (Λ p.1 + -v454453 Λ p.2) := fun p hp =>
    ((w644158 _).up (dvd_pow_self _ (by omega)) (by positivity)).add
      ((w561143 w644158 _).v480196.le (by omega) (w299174.1 (Finset.mem_product.1 hp).2)) w531433
  obtain ⟨D, e1, e2, w694113, w033666⟩ := w225001 (m := n * (M + 1) ^ n) _ (by omega) w933416
    ((Finset.card_product _ _).trans_le (Nat.mul_le_mul (by simp) w789014))
  have w574061 : (M + 1) ^ n ≤ D ∧ 2 ≤ D := ⟨(Nat.pow_le_pow_right M.succ_pos n.le_succ).trans (d1.trans (Nat.le_of_dvd e2 e1)),
    w531433.trans (Nat.le_of_dvd e2 e1)⟩
  have s1 : ∀ i, w632181 k M (D ^ ((2 * M + 1 + 2) * (M + 1))) (z i) := fun i ν hν => by
    refine rec (J := Fin n →₀ ℕ) w574061.2 (degree · ≤ M) degree (coeff · (z i)) (fun ν hν => ?_) _ ν hν (Nat.lt_succ_of_le hν)
    rcases lt_or_ge (degree ν) 2 with h | h
    · refine ⟨∅, coeff ν (z i), 0, id, by simp, ?_, by simp, by simp⟩
      rw [z0 i ν h, coeff_X]
      split_ifs
      exacts [w043612 (by positivity), w592270]
    refine ⟨(w279451 n M).erase ν, 0, fun l => coeff ν (v454453 φ l) * (Λ i + -v454453 Λ ν)⁻¹, id,
      Finset.card_erase_le.trans (w789014.trans w574061.1), w592270, ?_, fun l hl => ?_⟩
    · have := exp h2 (z i) hν
      rw [h4, map_smul, ← Finset.add_sum_erase _ _ (w299174.2 hν), lead h2 f1 le_rfl, if_pos rfl, smul_eq_mul] at this
      exact solve (y := (coeff · (z i))) (add_neg_eq_zero.not.2 (h5 i ν h).symm) (by linear_combination this)
    · have l1 := w299174.1 (Finset.mem_erase.1 hl).2
      exact (le_or_gt (degree ν) (degree l)).imp (fun c => by simp only [lead h2 f1 c, if_neg (Finset.mem_erase.1 hl).1.symm, zero_mul])
        fun c => ⟨((w450837 (fun i ν h => (d3 i ν h).up e1 e2) w574061.1 l ν hν).le e2 (by omega)).mul
          (w033666 (i, ν) (Finset.mem_product.2 ⟨Finset.mem_univ i, w299174.2 hν⟩)), l1, c⟩
  have g1 : D ∣ D ^ ((2 * M + 1 + 2) * (M + 1)) := dvd_pow_self _ (by positivity)
  have g2 : 0 < D ^ ((2 * M + 1 + 2) * (M + 1)) := by positivity
  have w731638 : (D ^ ((2 * M + 1 + 2) * (M + 1))) ^ ((3 * M + 2) * (M + 1)) ≤ 2 ^ M ^ c := by
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2.2))
    simp only [pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (w694113.trans (Nat.pow_le_pow_left d2 _)) _) _
  generalize D ^ ((2 * M + 1 + 2) * (M + 1)) = E at s1 g1 g2 w731638
  have w969539 : (M + 1) ^ n ≤ E := w574061.1.trans (Nat.le_of_dvd g2 g1)
  have w120277 : ∀ κ, (v454453 z κ).subst ψ = v454453 μ κ • v454453 z κ := v777704 ((congrFun (coe_substAlgHom
    (hasSubst_of_constantCoeff_zero h7)).symm 1).trans ((map_one _).trans (one_smul ℂ _).symm)) fun κ i ih => by
      rw [w585104, w585104, subst_mul (hasSubst_of_constantCoeff_zero h7), ih, w376869, smul_mul_smul_comm]
  have w393090 : ∀ {κ l}, degree l ≤ degree κ → coeff l (v454453 z κ) = if l = κ then 1 else 0 := fun h => by
    simpa [v454453, Finsupp.prod] using lead (Λ := 1) w617143 (by simpa using h3) h
  have s2 : ∀ ν, degree ν ≤ M → ∀ κ, degree κ ≤ M → w224615 k (E ^ ((3 * M + 2) * (M + 1))) (coeff ν (v454453 ψ κ)) := fun ν hν κ hκ => by
    refine rec (w574061.2.trans (Nat.le_of_dvd g2 g1)) (degree · ≤ M) (M - degree ·) (fun κ => coeff ν (v454453 ψ κ)) (fun κ hκ =>
      ⟨(w279451 n M).erase κ, v454453 μ κ * coeff ν (v454453 z κ), fun l => -coeff l (v454453 z κ), id, Finset.card_erase_le.trans (w789014.trans w969539),
        ?_, ?_, fun l hl => ?_⟩) _ κ hκ (Nat.lt_succ_of_le (Nat.sub_le _ _))
    · exact (pow_add E _ _ ▸ (w561143 (fun i => (w485701 i).up (e1.trans g1) g2) κ).mul (w450837 s1 w969539 κ ν hν)).le g2 (by omega)
    · have := exp h7 (v454453 z κ) hν
      rw [w120277, map_smul, ← Finset.add_sum_erase _ _ (w299174.2 hκ), w393090 le_rfl, if_pos rfl, smul_eq_mul] at this
      simp only [neg_mul, Finset.sum_neg_distrib, id]
      linear_combination -this
    · have l1 := w299174.1 (Finset.mem_erase.1 hl).2
      exact (le_or_gt (degree l) (degree κ)).imp (fun c => by simp only [w393090 c, if_neg (Finset.mem_erase.1 hl).1, neg_zero])
        fun c => ⟨(w450837 s1 w969539 κ l l1).v480196.le g2 (by omega), l1, show M - degree l < M - degree κ by omega⟩
  refine w519644 (by positivity) w731638 fun a ⟨i, ν, hν, e⟩ => ?_
  simpa [e] using s2 ν (hν.trans m1.1) (single i 1) (by simp; omega)

end w581521.N.w334136
