module

public import P.M33387
public import P.M58280

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}

private lemma w089283 : w900210 p ^ p = 1 := by
  apply Subtype.ext
  have h : (p • (1 : ZMod p)) = 0 := by simp
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
  rw [← AddChar.map_nsmul_eq_pow, h, AddChar.map_zero_eq_one]

private lemma w031493 (n : ℕ) : w900210 p ^ n = w900210 p ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, w089283, one_pow, one_mul]

private lemma w605221 (σ : w012249 p ≃+* w012249 p) {s : ZMod p}
    (hσ : σ (w900210 p) = w900210 p ^ s.val) (b : ZMod p) :
    σ (w900210 p ^ b.val) = w900210 p ^ (s * b).val := by
  rw [map_pow, hσ, ← pow_mul, ZMod.val_mul, ← w031493]

private lemma w778826.w565285 {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p}
    {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p} (H : w778826 t N₀ m₀ c F)
    (hψ : ψ.w231743 t) {s : ZMod p} (hs : s ≠ 0) (a : ℤ) (b : ZMod p) (d : ℤ) :
    w205162 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (s * b) d =
      w205162 c ψ a b d := by
  have hconj := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2
  let u : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s], by
    simp [Matrix.one_fin_two, inv_mul_cancel₀ hs], by simp [Matrix.one_fin_two, mul_inv_cancel₀ hs]⟩
  have w631905 : w805648 a (s * b) d = !![1, 0; 0, s⁻¹] * w805648 a b d * !![1, 0; 0, s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w805648] <;> field_simp
  rw [w205162, w205162, w631905]
  exact hconj u _ _

private lemma w778826.w712308 {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p}
    {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p} (H : w778826 t N₀ m₀ c F)
    (hψ : ψ.w231743 t) (σ : w012249 p ≃+* w012249 p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (w900210 p) = w900210 p ^ s.val) :
    MvPowerSeries.map σ.toRingHom (w806003 c ψ m₀) =
      w806003 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ := by
  simp only [w806003, map_prod]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.mulLeft₀ s hs) _ _ fun b => ?_
  have hb : s * b = 0 ↔ b = 0 := by simp [hs]
  simp only [Equiv.mulLeft₀_apply, hb, H.w565285 hψ hs]
  split_ifs
  · exact map_one _
  · rw [← w605221 σ hσ b]
    simp [MvPowerSeries.map_X, MvPowerSeries.map_C]

theorem w778826.w546712 (H : w778826 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.w231743 t)
    {A : ℕ}
    (σ : w012249 p ≃+* w012249 p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (w900210 p) = w900210 p ^ s.val) {S S' : MvPowerSeries (Fin 2) (w012249 p)}
    (hS : w192343 A (w189312 c ψ m₀ N₀) S)
    (hS' : w192343 A (w189312 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀) S') :
    MvPowerSeries.map σ.toRingHom S = S' := by
  have hbdd : ∃ k : ℕ, ∀ φ : v167553 p, φ.w231743 t → ∀ i, w378477 i c φ m₀ N₀ ≤ (A + k : ℕ) := by
    obtain ⟨B, hB⟩ := (Set.finite_range
      fun x : v167553 p × Fin 2 => w378477 x.2 c x.1 m₀ N₀).bddAbove
    refine ⟨B.toNat, fun φ _ i => ?_⟩
    have h := hB ⟨(φ, i), rfl⟩
    simp only at h
    omega
  obtain ⟨k, hk⟩ := hbdd
  obtain ⟨G, hG, w811323⟩ := H.w586096 ht hk
  have hψ' : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : v167553 p).w231743 t := hψ.conj hs
  have h₁ := (hS.v961153 k).v633342 (hG ψ hψ)
  have h₂ := (hS'.v961153 k).v633342 (hG _ hψ')
  have h₃ := congrArg (MvPowerSeries.map σ.toRingHom) h₁
  rw [map_mul, map_mul, H.w712308 hψ σ hs hσ, w811323 σ s hs hσ ψ hψ, ← h₂,
    MvPowerSeries.map_monomial, map_one] at h₃
  ext1 e
  have h₄ := congrArg
    (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 k + e)) h₃
  simpa only [MvPowerSeries.coeff_add_monomial_mul, one_mul] using h₄

end w461327.E
