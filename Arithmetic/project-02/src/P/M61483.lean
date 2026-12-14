import P.M98866

noncomputable section

namespace w439130.w893729.v425721

open Filter
open scoped NNReal

def w691979 {k : Type} [Field k] (β : Valuation k ℝ≥0) : AbsoluteValue k ℝ where
  toFun a := β a
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ β a + β b := (β.map_add a b).trans (max_le le_self_add le_add_self)
    exact_mod_cast h

theorem w650715 {k : Type} [Field k] (β : Valuation k ℝ≥0) : ⇑(w691979 β) = fun a => (β a : ℝ) := rfl

theorem w251884 {k : Type} [Field k] (β : Valuation k ℝ≥0) : IsNonarchimedean (w691979 β) := fun a b => by
  have h := β.map_add a b
  simp only [w650715]
  exact_mod_cast h

section Mat

variable {k J : Type} [Field k] {r : ℕ} (v : k → ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ)

def w225675 (a : Fin r → k) : ℝ := ⨆ j, v (∑ i, a i * A i j) * ω j

def top : ℝ := ⨆ p : Fin r × J, v (A p.1 p.2) * ω p.2

def w085440 : ℝ := ⨆ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j)

def v887172 : ℝ := max 1 (top v A ω) ^ r * max 1 (w085440 v A ω)⁻¹

def w955998 (p : Fin r → k) : ℝ := (⨆ x : (Fin r → J) × Fin r,
  v ((A.submatrix id x.1).updateCol x.2 p).det * ∏ j ∈ Finset.univ.erase x.2, ω (x.1 j)) / w085440 v A ω

end Mat

structure v359570 (K : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : K → k
  v : AbsoluteValue k ℝ

attribute [instance] v359570.field

variable {K : Type} [Field K]

variable (K) in
def gen : Filter (v359570 K) := ⨅ p : K × K,
  Filter.principal {τ | τ.φ (p.1 + p.2) = τ.φ p.1 + τ.φ p.2 ∧ τ.φ (p.1 * p.2) = τ.φ p.1 * τ.φ p.2 ∧ τ.φ 1 = 1}

theorem w142993 : w722995 (gen K) fun τ : v359570 K => τ.φ :=
  ⟨fun a b => mem_iInf_of_mem (a, b) fun _ h => h.1, fun a b => mem_iInf_of_mem (a, b) fun _ h => h.2.1,
    mem_iInf_of_mem (0, 0) fun _ h => h.2.2⟩

theorem w369218 {I k : Type} [Field k] {U : Filter I} {φ : I → K → k} (h : w722995 U (B := fun _ => k) φ)
    {p : v359570 K → Prop} (hp : ∀ᶠ τ in gen K, p τ) : ∀ᶠ i in U, ∀ v, p ⟨k, φ i, v⟩ := by
  have ht : Tendsto (fun x : I × AbsoluteValue k ℝ => (⟨k, φ x.1, x.2⟩ : v359570 K)) (U ×ˢ ⊤) (gen K) :=
    tendsto_iInf.mpr fun q => tendsto_principal.mpr
      (tendsto_fst.eventually ((h.add q.1 q.2).and ((h.mul q.1 q.2).and h.one)))
  have := ht.eventually hp
  rw [← principal_univ, eventually_prod_principal_iff] at this
  exact this.mono fun i hi v => hi v trivial

theorem w322333 {k : Type} [Field k] (φ : K →+* k) {p : v359570 K → Prop} (hp : ∀ᶠ τ in gen K, p τ)
    (v : AbsoluteValue k ℝ) : p ⟨k, φ, v⟩ :=
  (w369218 (w722995.w125895 (pure ()) (B := fun _ => k) fun _ => φ) hp :) v

def v359570.v479243 (τ : v359570 K) (S : Finset K) : ℝ := ⨆ a : S, τ.v (τ.φ a)

variable (A : Subfield K)

def w851393 (f : ∀ τ : v359570 K, τ.k) : Prop := ∃ a ∈ A, ∀ᶠ τ in gen K, f τ = τ.φ a

def v174850 (f : v359570 K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ T, t ≠ 0) ∧
  ∀ᶠ τ in gen K, f τ = τ.v479243 S / τ.v479243 T

def w540363 (f : v359570 K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ S, t ≠ 0) ∧
  (∃ t ∈ T, t ≠ 0) ∧ ∀ᶠ τ in gen K, f τ = Real.log (τ.v479243 S) - Real.log (τ.v479243 T)

end w439130.w893729.v425721
