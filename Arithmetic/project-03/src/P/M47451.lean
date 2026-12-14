module
public import P.M32450
import P.M82382

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {κ : Type} [Fintype κ] {N n m : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] {L : w390194 κ k}
  {t : w130153 κ N k} {x y : K}

omit [Fintype κ] in
private theorem w390194.w201723 (L : w390194 κ k) (x : K) :
    L.v724479 x = algebraMap k K L.w609053 * (aeval x L.π - algebraMap k K L.b) := by
  rw [w390194.v724479, w390194.w393044, map_mul, map_sub, aeval_C, aeval_C]

omit [Fintype κ] in
private theorem w390194.w169095.w911279 (hL : L.w169095 n m) (x : K) :
    aeval x L.π = aeval (L.v724479 x) (C L.ρ * X + C L.b) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, w390194.w201723, ← mul_assoc, ← map_mul, hL.unit,
    map_one, one_mul, sub_add_cancel]

omit [Fintype κ] in
theorem w390194.w169095.w977362 (hL : L.w169095 n m) (x : K) : k⟮L.v724479 x⟯ = k⟮aeval x L.π⟯ := by
  refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
  · rw [w390194.w201723]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (sub_mem (mem_adjoin_simple_self k _) (IntermediateField.algebraMap_mem _ _))
  · rw [hL.w911279, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ _)

omit [Fintype κ] in
theorem w390194.w169095.w021219 (hL : L.w169095 n m) (hm : 0 < m) (h : w309741 x y L.G) :
    Transcendental k (L.v724479 x) := by
  have H := h.w795593 hm hL.w209693
  rw [hL.w911279 x] at H
  exact (transcendental_aeval_iff.1 H).1

omit [Fintype κ] in
theorem w390194.w169095.w653394 (hL : L.w169095 n m) (hn : 0 < n) (hm : 0 < m)
    (h : w309741 x y L.G) : finrank k⟮L.v724479 x⟯ K = n * m := by
  rw [hL.w977362 x]
  exact h.w361461 hL.w116226 hn hm hL.w209693

private theorem w098291 {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

omit [Fintype κ] in
private theorem w390194.w921093 (h : w309741 x y L.G) (hD : aeval (L.v724479 x) L.D ≠ 0) {e : ℕ}
    {χ : k[X][Y]} (hχ : w829881 e χ) (c : κ) :
    L.G ∣ ∑ j ∈ Finset.range (e + 1), C ((χ.coeff j).comp L.w393044) * L.num c ^ j *
      C (L.D.comp L.w393044) ^ (L.wt c * (e - j)) ↔ aevalAeval (L.v724479 x) (L.v080867 x y c) χ = 0 := by
  have w721131 : aeval x L.w393044 = L.v724479 x := rfl
  rw [← h.w316870]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' χ (Nat.lt_succ_of_le hχ.2)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_comp, w721131]
  suffices hs : (∑ j ∈ Finset.range (e + 1), aeval (L.v724479 x) (χ.coeff j) * aevalAeval x y (L.num c) ^ j *
      aeval (L.v724479 x) L.D ^ (L.wt c * (e - j))) = aeval (L.v724479 x) L.D ^ (L.wt c * e) *
      ∑ j ∈ Finset.range (e + 1), aeval (L.v724479 x) (χ.coeff j) * L.v080867 x y c ^ j by
    rw [hs, mul_eq_zero, or_iff_right (pow_ne_zero _ hD)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have w862095 : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hw : L.wt c * e = L.wt c * (e - j) + L.wt c * j := by rw [← mul_add, Nat.sub_add_cancel w862095]
  have w319989 : aeval (L.v724479 x) L.D ^ (L.wt c * j) ≠ 0 := pow_ne_zero _ hD
  rw [w390194.v080867, div_pow, ← pow_mul, hw, pow_add]
  field_simp

private theorem w390194.w756395 (x y : K) (γ : κ → Fin N) :
    ∏ c, L.v080867 x y c ^ (γ c : ℕ) = aevalAeval x y (∏ c, L.num c ^ (γ c : ℕ)) /
      aeval (L.v724479 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
  simp only [w390194.v080867, div_pow, ← pow_mul, Finset.prod_div_distrib, map_prod, map_pow,
    Finset.prod_pow_eq_pow_sum]

private theorem w390194.w246820 (hL : L.w169095 n m) (hn : 0 < n) (hm : 0 < m)
    (h : w309741 x y L.G) (γ : κ → Fin N) :
    algebraMap k⟮L.v724479 x⟯ K (Algebra.trace k⟮L.v724479 x⟯ K (∏ c, L.v080867 x y c ^ (γ c : ℕ))) =
      (aeval (L.v724479 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)))⁻¹ *
        aeval (L.v724479 x) ((w109326 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)) := by
  have hd : algebraMap k⟮L.v724479 x⟯ K (aeval (AdjoinSimple.gen k (L.v724479 x)) L.D ^ (∑ c, L.wt c * (γ c : ℕ))) =
      aeval (L.v724479 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
    rw [map_pow, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  conv_lhs => rw [L.w756395, div_eq_inv_mul, ← hd, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul,
    map_mul, map_inv₀, hd]
  rw [w098291 (hL.w977362 x), h.w104493 hL.w116226 hn hm hL.w209693, aeval_comp,
    ← hL.w911279]

private theorem w390194.w377744 (hL : L.w169095 n m) (hn : 0 < n) (hm : 0 < m) (h : w309741 x y L.G)
    (hD : aeval (L.v724479 x) L.D ≠ 0) (hT : Transcendental k (L.v724479 x)) (τ : k[X]) (γ : κ → Fin N) :
    τ * L.D ^ (∑ c, L.wt c * (γ c : ℕ)) =
        (w109326 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b) ↔
      Algebra.trace k⟮L.v724479 x⟯ K (∏ c, L.v080867 x y c ^ (γ c : ℕ)) =
        aeval (AdjoinSimple.gen k (L.v724479 x)) τ := by
  rw [← (algebraMap k⟮L.v724479 x⟯ K).injective.eq_iff, L.w246820 hL hn hm h γ,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD),
    ← map_pow, ← map_mul, (transcendental_iff_injective.1 hT).eq_iff]
  exact ⟨fun e => by rw [← e, mul_comm], fun e => by rw [e, mul_comm]⟩

theorem w130153.w960162 (hL : L.w169095 n m) (hn : 0 < n) (hm : 0 < m) (h : w309741 x y L.G)
    (hD : L.D ≠ 0) :
    t.w009652 L n m ↔ (∀ c, w829881 (n * m) (t.χ c)) ∧ t.w165908 (L.v724479 x) (L.v080867 x y) := by
  have hT := hL.w021219 hm h
  have w252782 : aeval (L.v724479 x) L.D ≠ 0 := fun h0 => hD (transcendental_iff.1 hT _ h0)
  constructor
  · intro hc
    exact ⟨hc.monic, fun c => (L.w921093 h w252782 (hc.monic c) c).1 (hc.eqn c),
      fun γ => (L.w377744 hL hn hm h w252782 hT (t.τ γ) γ).1 (hc.trace γ)⟩
  · rintro ⟨w295639, hh⟩
    exact ⟨w295639, fun c => (L.w921093 h w252782 (w295639 c) c).2 (hh.eqn c),
      fun γ => (L.w377744 hL hn hm h w252782 hT (t.τ γ) γ).2 (hh.trace γ)⟩

end w439130.w250134
