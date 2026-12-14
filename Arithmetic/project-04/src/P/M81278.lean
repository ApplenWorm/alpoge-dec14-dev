module
public import P.M45464
public import P.M58280

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p}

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

private lemma w778826.w565285 {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
    {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p} (H : w778826 t N₀ m₀ c F)
    (hψ : ψ.det = t) {s : ZMod p} (hs : s ≠ 0) (a : ℤ) (b : ZMod p) (d : ℤ) :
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

private lemma w778826.w712308 {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
    {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p} (H : w778826 t N₀ m₀ c F)
    (hψ : ψ.det = t) (σ : w012249 p ≃+* w012249 p) {s : ZMod p} (hs : s ≠ 0)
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

theorem w778826.w546712 (H : w778826 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    {A : ℕ}
    (σ : w012249 p ≃+* w012249 p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (w900210 p) = w900210 p ^ s.val) {S S' : MvPowerSeries (Fin 2) (w012249 p)}
    (hS : w192343 A (w189312 c ψ m₀ N₀) S)
    (hS' : w192343 A (w189312 c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀) S') :
    MvPowerSeries.map σ.toRingHom S = S' := by
  have hbdd : ∃ k : ℕ, ∀ φ : w892617 p, φ.det = t → ∀ i, w378477 i c φ m₀ N₀ ≤ (A + k : ℕ) := by
    obtain ⟨B, hB⟩ := (Set.finite_range
      fun x : w892617 p × Fin 2 => w378477 x.2 c x.1 m₀ N₀).bddAbove
    refine ⟨B.toNat, fun φ _ i => ?_⟩
    have h := hB ⟨(φ, i), rfl⟩
    simp only at h
    omega
  obtain ⟨k, hk⟩ := hbdd
  obtain ⟨G, hG, w811323⟩ := H.w586096 ht hk
  have hψ' : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]).det = t := by
    rw [Matrix.det_mul, Matrix.det_mul, hψ, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
    field_simp
    ring
  have h₁ := (hS.v961153 k).v633342 (hG ψ hψ)
  have h₂ := (hS'.v961153 k).v633342 (hG _ hψ')
  have h₃ := congrArg (MvPowerSeries.map σ.toRingHom) h₁
  rw [map_mul, map_mul, H.w712308 hψ σ hs hσ, w811323 σ s hs hσ ψ hψ, ← h₂,
    MvPowerSeries.map_monomial, map_one] at h₃
  ext1 e
  have h₄ := congrArg
    (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 k + e)) h₃
  simpa only [MvPowerSeries.coeff_add_monomial_mul, one_mul] using h₄

end w387988
