import P.M83427
import P.M39928
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.E.w032595
open Polynomial
open W (w134706)
open w692049 (w793557)

variable {k : w870640} [FiniteDimensional ℚ k] {B : ℝ} {x : ℂ}

theorem w457160 (m : x ∈ k) (h : w134706 B x) (ι : k →+* ℂ) : w134706 B (ι ⟨x, m⟩) := by
  have c : Countable k := Countable.of_equiv _ (Module.finBasis ℚ k).equivFun.toEquiv.symm
  obtain ⟨σ, e⟩ := (w810138.F.w094303 k.toSubfield c).1 ι
  rw [← e ⟨x, m⟩]
  exact ⟨map_isIntegral_int σ h.1, fun τ => h.2 (σ.trans τ)⟩

theorem w225675 (m : x ∈ k) (h : w134706 B x) (x0 : x ≠ 0) : ∃ (N : ℤ) (y : ℂ), N ≠ 0 ∧ x * y = N ∧ w134706 ((Module.finrank ℚ k - 1) * B) y ∧
    Real.log |(N : ℝ)| ≤ Module.finrank ℚ k * B := by
  classical
  have hy := W.w249835.v227210 (Finset.univ.erase k.val) (fun σ : k →ₐ[ℚ] ℂ => σ ⟨x, m⟩) (fun _ => B) fun σ _ => w457160 m h σ.toRingHom
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AlgHom.card, nsmul_eq_mul,
    Nat.cast_pred Module.finrank_pos] at hy
  have e := (Finset.mul_prod_erase Finset.univ (fun σ : k →ₐ[ℚ] ℂ => σ ⟨x, m⟩) (Finset.mem_univ k.val)).trans
    (Algebra.norm_eq_prod_embeddings ℚ ℂ (⟨x, m⟩ : k)).symm
  have h2 := W.w249835.mul h hy
  replace e : x * _ = _ := e
  rw [e] at h2
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).1 h2.1)
  have w314287 : N ≠ 0 := by
    rintro rfl
    exact x0 (congrArg Subtype.val (Algebra.norm_eq_zero_iff.1 (hN.symm.trans (map_zero _))))
  rw [← hN] at e h2
  refine ⟨N, _, w314287, e.trans (by simp), hy, (Real.log_le_iff_le_exp (abs_pos.2 (Int.cast_ne_zero.2 w314287))).2 ?_⟩
  have := h2.2 (RingEquiv.refl ℂ)
  rw [show B + ((Module.finrank ℚ k : ℝ) - 1) * B = Module.finrank ℚ k * B by ring] at this
  simpa using this

theorem w301269 (m : x ∈ k) (h : w134706 B x) (w858269 : 0 ≤ B) : aeval x (derivative (minpoly ℤ x)) ≠ 0 ∧ aeval x (derivative (minpoly ℤ x)) ∈ k ∧
    w134706 (Module.finrank ℚ k * (B + 1)) (aeval x (derivative (minpoly ℤ x))) := by
  classical
  haveI : NumberField k := ⟨⟩
  have iq : IsIntegral ℚ (⟨x, m⟩ : k) := IsIntegral.of_finite ℚ _
  have e0 : minpoly ℚ x = minpoly ℚ (⟨x, m⟩ : k) := minpoly.algebraMap_eq (algebraMap k ℂ).injective (⟨x, m⟩ : k)
  have e : aeval x (derivative (minpoly ℤ x)) = aeval x (derivative (minpoly ℚ (⟨x, m⟩ : k))) := by
    rw [← e0, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h.1, derivative_map, aeval_map_algebraMap]
  have r : aeval x (minpoly ℚ (⟨x, m⟩ : k)) = 0 := e0 ▸ minpoly.aeval ℚ x
  rw [e]
  refine ⟨(minpoly.irreducible iq).separable.aeval_derivative_ne_zero r, ?_, ?_⟩
  · rw [show aeval x _ = _ from aeval_algebraMap_apply ℂ (⟨x, m⟩ : k) _]
    exact SetLike.coe_mem _
  · have e2 := eval_multiset_prod_X_sub_C_derivative (mem_aroots.2 ⟨minpoly.ne_zero iq, r⟩)
    rw [aroots_def, prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((minpoly.monic iq).map _) IsAlgClosed.card_roots_eq_natDegree,
      derivative_map, eval_map_algebraMap, ← aroots_def] at e2
    rw [e2]
    have w456038 : ∀ s : Multiset ℂ, (∀ a ∈ s, w134706 B a) → w134706 (s.card * (B + 1)) (s.map fun a => x - a).prod := fun s => by
      induction s using Multiset.induction_on with
      | empty => intro _; simpa using W.w249835.v122109
      | cons a s ih =>
        intro hs
        have ha := hs a (Multiset.mem_cons_self _ _)
        have h1 : w134706 (B + 1) (x - a) := ⟨h.1.sub ha.1, fun σ => by
          rw [map_sub, Real.exp_add]
          have := Real.add_one_le_exp 1
          nlinarith [norm_sub_le (σ x) (σ a), h.2 σ, ha.2 σ, Real.exp_pos B]⟩
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        exact W.w249835.mono (W.w249835.mul h1 (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))) (by push_cast; linarith)
    refine W.w249835.mono (w456038 _ fun a ha => ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by linarith))
    · obtain ⟨ι, rfl⟩ := (NumberField.Embeddings.range_eval_eq_rootSet_minpoly k ℂ (⟨x, m⟩ : k)).ge
        (mem_rootSet.2 (mem_aroots.1 (Multiset.mem_of_mem_erase ha)))
      exact w457160 m h ι
    · exact Multiset.card_erase_le.trans ((card_roots' _).trans (natDegree_map_le.trans (minpoly.natDegree_le _)))

variable {p : ℕ} (v : w793557 p)
def v129527 : ValuationSubring ℂ where
  carrier := {a | v.ν a ≤ 1}
  mul_mem' a b := (map_mul v.ν _ _).trans_le (mul_le_one₀ a (apply_nonneg _ _) b)
  one_mem' := (map_one v.ν).le
  add_mem' a b := (v.w173738 _ _).trans (max_le a b)
  zero_mem' := (map_zero v.ν).trans_le zero_le_one
  neg_mem' a := (v.ν.map_neg _).trans_le a
  mem_or_inv_mem' a := (le_total (v.ν a) 1).imp_right fun h => (map_inv₀ v.ν _).trans_le (inv_le_one_of_one_le₀ h)

theorem w265827 {a : ℂ} (h : IsIntegral ℤ a) : v.ν a ≤ 1 := by
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := v129527 v))
  exact b.2

theorem w620971 (a : v129527 v) : IsLocalRing.residue (v129527 v) a = 0 ↔ v.ν a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, e⟩ := h.exists_right_inv
    have e1 : v.ν (a.1 * b.1) = 1 := (congrArg (fun z : v129527 v => v.ν z.1) e).trans (map_one _)
    rw [map_mul] at e1
    exact e1.symm.trans_le (mul_le_of_le_one_right (apply_nonneg _ _) b.2)
  · exact IsUnit.of_mul_eq_one ⟨a.1⁻¹, (map_inv₀ v.ν _).trans_le (inv_le_one_of_one_le₀ h)⟩
      (Subtype.ext (mul_inv_cancel₀ (v.ν.ne_zero_iff.1 (zero_lt_one.trans_le h).ne')))

theorem w532367 : CharP (IsLocalRing.ResidueField (v129527 v)) p := (CharP.charP_iff_prime_eq_zero v.hp.1).2 (by
  rw [← map_natCast (IsLocalRing.residue (v129527 v)), w620971]
  exact v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))

theorem v791575 {a b : ℂ} {N : ℤ} (h : IsIntegral ℤ a) (h' : IsIntegral ℤ b) (e : a * b = N) (d : ¬ (p : ℤ) ∣ N) : v.ν a = 1 := by
  haveI := w532367 v
  have e1 : ¬ v.ν (N : ℂ) < 1 := fun l => d ((CharP.intCast_eq_zero_iff (IsLocalRing.ResidueField (v129527 v)) p N).1 (by
    rw [← map_intCast (IsLocalRing.residue (v129527 v)), w620971]; exact l))
  rw [← e, map_mul] at e1
  exact le_antisymm (w265827 v h) ((not_lt.1 e1).trans (mul_le_of_le_one_right (apply_nonneg _ _) (w265827 v h')))

theorem w305471 {a : ℂ} (h : v.ν a ≤ 1) (f : v.σ a = a) : ∃ z : ℤ, v.ν (a - z) < 1 := by
  haveI := w532367 v
  haveI := Fact.mk v.hp.1
  have e := (w620971 v (⟨a, h⟩ - ⟨a, h⟩ ^ p)).2 (by have := (v.fr a).2 h; rwa [f] at this)
  rw [map_sub, map_pow, sub_eq_zero] at e
  obtain ⟨z, hz⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 e.symm)
  exact ⟨z, (w620971 v (⟨a, h⟩ - z)).1 (by rw [map_sub, map_intCast, hz, sub_self])⟩

theorem v939934 {a b : ℂ} (h : v.ν a = 1) (d : v.ν (a - b) < 1) : v.ν b = 1 := by
  have h1 := v.w173738 (a - b) b
  have h2 := v.w173738 a (-(a - b))
  rw [sub_add_cancel, h] at h1
  rw [v.ν.map_neg, h, show a + -(a - b) = b by ring] at h2
  exact le_antisymm (h2.trans (max_le le_rfl d.le)) ((le_max_iff.1 h1).resolve_left d.not_ge)

theorem w628094 {a : ℂ} (h : v.ν a ≤ 1) (f : v.σ a = a) {g : ℤ[X]} (r : aeval a g = 0) (u : v.ν (aeval a (derivative g)) = 1)
    {ε : ℝ} (e : 0 < ε) : ∃ q : ℚ, v.ν (a - q) < ε := by
  have st : ∀ q : ℚ, v.ν (a - q) < 1 → ∃ q' : ℚ, v.ν (a - q') ≤ v.ν (a - q) ^ 2 := fun q d => by
    have m : (q : ℂ) ∈ v129527 v := by simpa using sub_mem (show a ∈ v129527 v from h) (show a - q ∈ v129527 v from d.le)
    obtain ⟨c, hc⟩ := (g.map (algebraMap ℤ (v129527 v))).binomExpansion ⟨q, m⟩ ⟨a - q, d.le⟩
    obtain ⟨c', hc'⟩ := sub_dvd_eval_sub (⟨a, h⟩ : v129527 v) ⟨q, m⟩ (g.derivative.map (algebraMap ℤ (v129527 v)))
    replace hc := congrArg (algebraMap (v129527 v) ℂ) hc
    replace hc' := congrArg (algebraMap (v129527 v) ℂ) hc'
    simp only [derivative_map, eval_map_algebraMap, ← aeval_algebraMap_apply, map_add, map_sub, map_mul, map_pow,
      ValuationSubring.algebraMap_apply, add_sub_cancel, r] at hc hc'
    have u' : v.ν (aeval (q : ℂ) (derivative g)) = 1 := v939934 v u (by
      rw [hc', map_mul]; exact (mul_le_of_le_one_right (apply_nonneg _ _) c'.2).trans_lt d)
    have z := v.ν.ne_zero_iff.1 (u'.trans_ne one_ne_zero)
    have cs : ∀ g : ℤ[X], ((aeval q g : ℚ) : ℂ) = aeval (q : ℂ) g := fun g => (aeval_algebraMap_apply ℂ q g).symm
    refine ⟨q - aeval q g / aeval q (derivative g), ?_⟩
    have : a - ((q - aeval q g / aeval q (derivative g) : ℚ) : ℂ) = -(c.1 * (a - q) ^ 2) / aeval (q : ℂ) (derivative g) := by
      rw [Rat.cast_sub, Rat.cast_div, cs, cs, eq_div_iff z, sub_mul, sub_mul, div_mul_cancel₀ _ z]
      linear_combination -hc
    rw [this, map_div₀, u', div_one, v.ν.map_neg, map_mul, map_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) c.2
  obtain ⟨z, hz⟩ := w305471 v h f
  have d0 := apply_nonneg v.ν (a - z)
  have it : ∀ j : ℕ, ∃ q : ℚ, v.ν (a - q) ≤ v.ν (a - z) ^ (j + 1) := fun j => by
    induction j with
    | zero => exact ⟨z, by simp⟩
    | succ j ih =>
      obtain ⟨q, d⟩ := ih
      obtain ⟨q', d'⟩ := st q (d.trans_lt (pow_lt_one₀ d0 hz j.succ_ne_zero))
      refine ⟨q', d'.trans ((pow_le_pow_left₀ (apply_nonneg _ _) d 2).trans ?_)⟩
      rw [← pow_mul]
      exact pow_le_pow_of_le_one d0 hz.le (by omega)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one e hz
  obtain ⟨q, d⟩ := it j
  exact ⟨q, (d.trans (pow_le_pow_of_le_one d0 hz.le j.le_succ)).trans_lt hj⟩

omit v in
theorem v122109 (m : x ∈ k) (h : w134706 B x) (w858269 : 0 ≤ B) : ∃ N : ℕ, 0 < N ∧ Real.log N ≤ (Module.finrank ℚ k + B + 2) ^ 4 ∧
    ∀ p (v : w793557 p), ¬ p ∣ N → v.σ x = x → (x ≠ 0 → v.ν x = 1) ∧ ∀ ε > 0, ∃ q : ℚ, v.ν (x - q) < ε := by
  by_cases x0 : x = 0
  · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; positivity, fun p v _ _ => ⟨fun z => absurd x0 z, fun ε e =>
      ⟨0, by simpa [x0] using e⟩⟩⟩
  obtain ⟨d0, w293545, w117276⟩ := w301269 m h w858269
  obtain ⟨N, y, w314287, e, hy, b⟩ := w225675 (mul_mem m w293545) (W.w249835.mul h w117276) (mul_ne_zero x0 d0)
  refine ⟨N.natAbs, Int.natAbs_pos.2 w314287, ?_, fun p v d f => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine b.trans ?_
    have := (Module.finrank ℚ k).cast_nonneg (α := ℝ)
    generalize (Module.finrank ℚ k : ℝ) = d at this
    calc _ ≤ (d + B + 2) * ((d + B + 2) * (d + B + 2)) * 1 := by
          rw [mul_one]; exact mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
      _ ≤ (d + B + 2) * ((d + B + 2) * (d + B + 2)) * (d + B + 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · rw [← Int.natCast_dvd] at d
    exact ⟨fun _ => v791575 v h.1 (w117276.1.mul hy.1) ((mul_assoc _ _ _).symm.trans e) d, fun ε e' => w628094 v (w265827 v h.1) f
      (minpoly.aeval ℤ x) (v791575 v w117276.1 (h.1.mul hy.1) ((mul_left_comm _ _ _).trans ((mul_assoc _ _ _).symm.trans e)) d) e'⟩

omit v in
theorem v392561 (S : w911996) : w101002 S := fun D => ⟨(S.C D).r 3 + 4, fun y k η ⟨hy, fd, _, _⟩ ⟨w512593, s, s0, hs⟩ => by
  choose N w314287 b hN using fun i => v122109 (hs i).1 (hs i).2 w512593
  have w457948 := ((S.C D).base 3 three_pos dvd_rfl).1.model
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => w314287 i, ?_, fun p v d f => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (w314287 i).ne', pow_add]
    refine (Finset.sum_le_sum fun i _ => b i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ zero_le_two (le_add_of_nonneg_left (by positivity)) _))
      (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  replace hN := fun i => hN i p v (fun z => d (z.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) (f _ (hs i).1)
  have n1 : ∀ i, (S.C D).θ 3 y i ≠ 0 → v.ν ((S.C D).θ 3 y i) = (v.ν s)⁻¹ := fun i z =>
    eq_inv_of_mul_eq_one_right ((map_mul _ _ _).symm.trans ((hN i).1 (mul_ne_zero s0 z)))
  obtain ⟨i₀, z₀⟩ := Function.ne_iff.1 (w457948.ne y hy)
  have w570428 : w692049.v558972 (S.C D) v y = (v.ν s)⁻¹ := le_antisymm (Real.iSup_le (fun i => by
      by_cases z : (S.C D).θ 3 y i = 0
      · rw [z, map_zero]; positivity
      · exact (n1 i z).le) (by positivity))
    ((n1 i₀ z₀).symm.trans_le (le_ciSup (f := fun i => v.ν ((S.C D).θ 3 y i)) (Set.finite_range _).bddAbove i₀))
  obtain ⟨T, w377402, hT⟩ := w457948.w344779 y hy
  refine ⟨hy, ⟨T, w377402, ?_⟩, fun i j ε e => ?_⟩
  · rw [map_prod, w570428, Finset.prod_congr rfl fun i m => n1 i (Finset.prod_ne_zero_iff.1 hT i m), Finset.prod_const]
  by_cases z : (S.C D).θ 3 y j = 0
  · exact ⟨0, by simpa [z] using e⟩
  rw [← mul_div_mul_left _ _ s0]
  have u := (hN j).1 (mul_ne_zero s0 z)
  have le := w265827 v (hs i).2.1
  obtain ⟨q, d⟩ := (hN i).2 ε e
  obtain ⟨q', d'⟩ := (hN j).2 _ (lt_min e one_pos)
  generalize s * (S.C D).θ 3 y i = a at d le
  generalize s * (S.C D).θ 3 y j = b at d' u
  have u' := v939934 v u (d'.trans_le (min_le_right _ _))
  have w277002 := v.ν.ne_zero_iff.1 (u.trans_ne one_ne_zero)
  have q0 := v.ν.ne_zero_iff.1 (u'.trans_ne one_ne_zero)
  refine ⟨q / q', ?_⟩
  rw [Rat.cast_div, div_sub_div _ _ w277002 q0, map_div₀, map_mul, u, u', mul_one, div_one,
    show a * q' - b * q = b * (a - q) + -(a * (b - q')) by ring]
  refine (v.w173738 _ _).trans_lt (max_lt ?_ ?_)
  · rwa [map_mul, u, one_mul]
  · rw [v.ν.map_neg, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) le).trans_lt (d'.trans_le (min_le_left _ _))⟩

end w581521.E.w032595
