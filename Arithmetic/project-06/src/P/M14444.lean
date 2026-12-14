module
public import P.M70882

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

abbrev w892617 (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

abbrev w708722 (p : ℕ) := w892617 p → ℤ → w892617 p → ℤ

variable {p : ℕ} [Fact p.Prime]

noncomputable def w900210 (p : ℕ) [Fact p.Prime] : w012249 p :=
  ⟨ZMod.stdAddChar (1 : ZMod p), Subring.subset_closure (Set.mem_singleton _)⟩

def w805648 (a : ℤ) (b : ZMod p) (d : ℤ) : w892617 p :=
  !![(a : ZMod p), b; 0, (d : ZMod p)]

def w205162 (c : w708722 p) (ψ : w892617 p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (w805648 a b d)

noncomputable def w603106 (c : w708722 p) (ψ : w892617 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ w205162 c ψ a b d

noncomputable def w687274 (c : w708722 p) (ψ : w892617 p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (w205162 c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def w693188 (k : Fin 2) (c : w708722 p) (ψ : w892617 p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then w805648 (x.1 + 1 : ℕ) x.2 0
      else w805648 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def w070543 (k : Fin 2) (c : w708722 p) (ψ : w892617 p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * w205162 c ψ a b d

noncomputable def w177813 (c : w708722 p) (ψ : w892617 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-w070543 0 c ψ m₀) * qParam p τ₂ ^ (-w070543 1 c ψ m₀) *
    w603106 c ψ m₀ τ₁ τ₂ * Complex.exp (w687274 c ψ τ₁ τ₂)

noncomputable def w025190 (c : w708722 p) (ψ : w892617 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-w070543 1 c ψ m₀) * w603106 c ψ m₀ τ₁ τ₂ *
    Complex.exp (w687274 c ψ τ₁ τ₂ + w693188 0 c ψ τ₁)

noncomputable def w510283 (k : Fin 2) (ψ : w892617 p) (τ : ℍ) : ℂ :=
  if ψ 1 0 = 0 then ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  else ModularForm.discriminant
    (ofComplex (((τ : ℂ) + ((if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val : ℂ)) / p))

def w277434 (ψ : w892617 p) : ℕ := if ψ 1 0 = 0 then p ^ 2 else 1

def w520912 (c : w708722 p) (ψ : w892617 p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def w189312 (c : w708722 p) (ψ : w892617 p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * w177813 c ψ m₀ τ₁ τ₂ ^ 24 *
    (w510283 0 ψ τ₁ * w510283 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀ /
    (w949631 τ₁ - w949631 τ₂) ^ w520912 c ψ m₀

def w274780 (c : w708722 p) (ψ : w892617 p) (m₀ N₀ : ℕ) : ℤ :=
  N₀ * ((w277434 ψ : ℤ) + p) - 24 * w070543 0 c ψ m₀

def w378477 (k : Fin 2) (c : w708722 p) (ψ : w892617 p) (m₀ N₀ : ℕ) : ℤ :=
  24 * w070543 k c ψ m₀ - N₀ * ((w277434 ψ : ℤ) - p) - p * w520912 c ψ m₀

noncomputable def w806003 (c : w708722 p) (ψ : w892617 p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (w012249 p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (w900210 p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * w205162 c ψ a b d).toNat

noncomputable def w793129 (F : w892617 p → w892617 p → ℍ → ℂ) (ψ Y : w892617 p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

def w192343 (A : ℕ) (R : ℍ → ℍ → ℂ) (S : MvPowerSeries (Fin 2) (w012249 p)) : Prop :=
  ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → w949631 τ₁ ≠ w949631 τ₂ →
    HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e S : w012249 p) : ℂ) *
      qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) ((qParam p τ₁ * qParam p τ₂) ^ A * R τ₁ τ₂)

open Classical in
noncomputable def w335448 (c : w708722 p) (ψ : w892617 p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

open Classical in
noncomputable def w121813 (c : w708722 p) (t : ZMod p) (Y : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : w892617 p => ψ.det = t), w335448 c ψ Y.adjugate

structure w699184 (c : w708722 p) (m₀ N₀ : ℕ) (t : ZMod p) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → w012249 p) (n : ℕ) (m : w892617 p → Fin r → Fin r → w012249 p)
    (R : w892617 p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N₀ / 50000 ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * (N₀ / 50000)
  expansion : ∀ i, w935909 p A (b i) fun k => β i k
  w201653 : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : w012249 p ≃+* w012249 p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  w635701 : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  w013419 : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, w109447 ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : w012249 p) (G : MvPowerSeries (Fin 2) (w012249 p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^
            (N₀ / 50000))
  agree : ∀ ψ, ψ.det = t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → w949631 τ₁ ≠ w949631 τ₂ →
    R ψ τ₁ τ₂ = w189312 c ψ m₀ N₀ τ₁ τ₂
  w524586 : ∀ ψ, ψ.det = t → A = (w378477 0 c ψ m₀ N₀).toNat
  shape : ∀ ψ, ψ.det = t → ∃ G : MvPowerSeries (Fin 2) (w012249 p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * w806003 c ψ m₀)

end w387988
