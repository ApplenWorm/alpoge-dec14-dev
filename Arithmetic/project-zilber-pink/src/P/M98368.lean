import Mathlib
import P.M22590
import P.M62824
import P.M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P

open Filter Topology UpperHalfPlane Metric ModularForm
open scoped MatrixGroups

noncomputable section

abbrev w400965 : Type := Germ (𝓝 (0 : ℂ)) ℂ

def v129527 : Subring w400965 where
  carrier := {f | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g : w400965) = f}
  mul_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, hg.mul hh, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, hg.add hh, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, hg.neg, rfl⟩

def v129527.const (c : ℂ) : v129527 := ⟨((fun _ => c : ℂ → ℂ) : w400965), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

def ev : v129527 →+* ℂ := Germ.valueRingHom.comp v129527.subtype

def w055576 : v129527 := ⟨((fun t => t : ℂ → ℂ) : w400965), ⟨fun t => t, analyticAt_id, rfl⟩⟩

theorem w322321 (e : ℕ+) : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (e : ℕ))) :=
    (continuous_pow (e : ℕ)).tendsto 0
  rwa [zero_pow (PNat.ne_zero e)] at h

def w426589 (e : ℕ+) : w400965 →+* w400965 where
  toFun f := f.compTendsto (fun t : ℂ => t ^ (e : ℕ)) (w322321 e)
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def w444202 (e : ℕ+) : v129527 →+* v129527 :=
  ((w426589 e).comp v129527.subtype).codRestrict v129527 (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (w322321 e)).symm)

def v688623 (f : v129527) : ℂ → ℂ := Quotient.out (f : w400965)

theorem w559492 (f : v129527) : ((v688623 f : ℂ → ℂ) : w400965) = f := Quotient.out_eq _

theorem w689626 (f : v129527) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ v688623 f =ᶠ[𝓝 0] g := by
  obtain ⟨g, hg, hgf⟩ := f.2
  refine ⟨g, hg, Germ.coe_eq.mp ?_⟩
  rw [w559492, hgf]

def w264126 (F : Polynomial v129527) (s : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.C (v688623 (F.coeff j) s) * Polynomial.X ^ j

theorem w046667 (c : ℂ) : ev (v129527.const c) = c := rfl

theorem w921244 : ev w055576 = 0 := rfl

theorem w155939 (e : ℕ+) (f : v129527) : ev (w444202 e f) = ev f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  show (g ∘ fun t : ℂ => t ^ (e : ℕ)) 0 = g 0
  simp [PNat.ne_zero e]

theorem w462943 (e : ℕ+) : w444202 e w055576 = w055576 ^ (e : ℕ) := by
  apply Subtype.ext
  show ((((fun t : ℂ => t) ∘ fun t : ℂ => t ^ (e : ℕ)) : ℂ → ℂ) : w400965) =
    ((fun t : ℂ => t : ℂ → ℂ) : w400965) ^ (e : ℕ)
  rw [← Germ.coe_pow]
  rfl

theorem v834731 {n : ℕ} (z : Fin n → ℂ) : v089970 (fun _ => 1) z = z := by
  funext k
  simp [v089970, w091073]

theorem w660975 : w055576 ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : w400965) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : w400965) :=
    congrArg Subtype.val h
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h1)
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ht' (Set.mem_singleton_iff.mpr ht)

def w926984 : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (fun τ => discriminant τ / E₄ τ ^ 3)

def w585370 : Prop :=
  (DifferentiableOn ℂ w478872 v017302 ∧
      DifferentiableOn ℂ (fun z => discriminant (UpperHalfPlane.ofComplex z)) v017302) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), w796585 (γ • τ) = w796585 τ ∧
      discriminant (γ • τ) =
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ) ∧
    (∀ w253539 : ℝ, 0 < w253539 → ∃ C : ℝ, ∀ τ : ℍ, w253539 ≤ τ.im →
      ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im)) ∧
    AnalyticAt ℂ w926984 0 ∧ w926984 0 = 0 ∧
    ∃ w279962 C : ℝ, ∀ z : ℂ, w279962 ≤ z.im →
      w478872 z * w926984 (w221971 z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖w478872 z‖

def w153466 : Prop := Function.Surjective w796585

def w289135 (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

def w692307 : Prop :=
  ∀ L L' : PeriodPair, L.g₂ = L'.g₂ → L.g₃ = L'.g₃ → L.lattice = L'.lattice

def w732384 : Prop :=
  (∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im → w289135 L = w478872 (L.ω₂ / L.ω₁)) ∧
    (∀ (L : PeriodPair) (l : ℂ), w733392.w556726.w069397 L (w733392.v150566 l) = w733392.f l →
      w289135 L = (w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ) ∧
    ∀ L L' : PeriodPair, w289135 L = w289135 L' →
      ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ)

def w740084 : Prop := ∀ τ τ' : ℍ, w796585 τ = w796585 τ' → ∃ γ : SL(2, ℤ), τ' = γ • τ

def w710860 : Prop := w692307 ∧ w732384 ∧ w740084

def v132881 : Prop :=
  (∀ (e e' : ℕ+) (f : v129527), w444202 e (w444202 e' f) = w444202 (e * e') f) ∧
    (∀ f : v129527, f ≠ 0 → ∃ (k : ℕ) (u : v129527), IsUnit u ∧ f = w055576 ^ k * u) ∧
    (∀ u : v129527, IsUnit u → ∃ g : v129527, (u : w400965) = Germ.map Complex.exp (g : w400965)) ∧
    IsDomain v129527

def w047994 : Prop :=
  ∀ (F : Polynomial v129527) (w253539 : ℂ), (F.map ev).rootMultiplicity w253539 = 1 →
    ∃ y : v129527, ev y = w253539 ∧ F.IsRoot y

def w842116 : Prop :=
  ∀ (F : Polynomial v129527) (w253539 : ℂ), F.map ev ≠ 0 → (F.map ev).IsRoot w253539 →
    ∃ (e : ℕ+) (y : v129527), ev y = w253539 ∧ (F.map (w444202 e)).IsRoot y

def w226324 : Prop :=
  ∀ F : Polynomial v129527, F.Monic →
    ∃ (e : ℕ+) (m : Multiset v129527),
      F.map (w444202 e) = (m.map fun a => Polynomial.X - Polynomial.C a).prod

def w155249 : Prop :=
  ∀ F : Polynomial v129527, F ≠ 0 →
    ∃ (e : ℕ+) (m : Multiset v129527), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
      (w264126 F (s ^ (e : ℕ))).IsRoot w →
        ∃ y ∈ m, w = v688623 y s / v688623 F.leadingCoeff (s ^ (e : ℕ))

def w260135 : Prop := w842116 ∧ w226324 ∧ w155249

def w551113 : Prop :=
  ∀ h y : v129527, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : v129527), ev ψ = 0 ∧ (fun s => v688623 h (v688623 ψ s)) =ᶠ[𝓝 0] v688623 (w444202 m y)

def w342470 : Prop :=
  ∀ a b : v129527, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : v129527),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ w279962 : ℝ, ∀ u : ℂ, w279962 ≤ u.im →
      v688623 a (w221971 u ^ ((e * m : ℕ+) : ℕ)) / v688623 b (w221971 u ^ ((e * m : ℕ+) : ℕ)) =
        w478872 ((e' : ℂ) * u + v688623 φ (w221971 u))

def w645496 : Prop := w551113 ∧ w342470

def w420963 : Prop :=
  ∀ (n : ℕ) (V : w569116 n) (i : Fin n), i ∈ V.S → ∀ z0 ∈ v017302,
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ 𝓑 : Set (w558414 n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ v017302) → w289926 z ∈ V.V → 0 < ‖z i - z0‖ → ‖z i - z0‖ < ρ →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ), γ i = 1 ∧ z = v089970 γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ v017302, β.β u i = w

def w625609 : Prop :=
  ∀ (n : ℕ) (V : w569116 n) (i : Fin n), i ∈ V.S →
    ∃ Y : ℝ, ∃ 𝓑 : Set (w558414 n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V ∧ 0 < β.e i) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ v017302) → w289926 z ∈ V.V → Y < (z i).im →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ),
          γ i ∈ Subgroup.zpowers ModularGroup.T ∧ z = v089970 γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, Y < w.im → ∃ u ∈ v017302, β.β u i = w

def w239012 : Prop := w420963 ∧ w625609

def w210908 : Prop :=
  ∀ (n : ℕ) (V : w569116 n), V.S.Nonempty →
    ∃ 𝓑 : Set (w558414 n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      ∃ w105420 : Set (Fin n → ℂ), w105420.Finite ∧ V.V ⊆ w105420 ∪ ⋃ β ∈ 𝓑, w289926 '' (β.β '' R)

def w325752 : Prop := v132881 ∧ w047994 ∧ w260135 ∧ w645496 ∧ w239012 ∧ w210908

def w479225 : Prop := w585370 → w153466 → w710860 → w325752

end

end w099071.P
