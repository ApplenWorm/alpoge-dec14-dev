module
public import P.M16806

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open w439130.w056416

def w794249 (M : ℕ) : ℂ := exp (2 * Real.pi * I / (8 * M ^ 2))

def w666587 (g M : ℕ) : Subalgebra ℚ (w034115 g) :=
  sInf {S | algebraMap ℂ (w034115 g) (w794249 M) ∈ S ∧ (∀ c, w252331 M c ∈ S) ∧ (∀ E, w829896 M E ∈ S) ∧
    ∀ F ∈ S, ∀ (f : Frame g M) (i : w594081 g),
      w637918 (Function.update (fun s => w252331 M (f s)) i F) ∈ S}

def w319653 {M : ℕ} (a b : w935068 g M) : Prop :=
  ∀ j, (a.1 j : ℕ) % 2 = (b.1 j : ℕ) % 2 ∧ (a.2 j : ℕ) % 2 = (b.2 j : ℕ) % 2

structure w398124 (g M : ℕ) where
  map : (w594081 g → ℂ) → w594081 g → ℂ
  contDiffOn : ContDiffOn ℂ ∞ map (w144373 g)
  mapsTo : Set.MapsTo map (w144373 g) (w144373 g)
  surjOn : Set.SurjOn map (w144373 g) (w144373 g)
  act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ
  factor : Matrix (Fin g) (Fin g) ℂ → ℂ
  w987717 : ∀ x : w144373 g, w144437 (map x) = act (w144437 x.1)
  map_none : ∀ x : w144373 g, map x none = x.1 none * factor (w144437 x.1)
  w340695 : ∀ τ, w137641 τ → factor τ ≠ 0
  perm : Equiv.Perm (w935068 g M)
  w132652 : Equiv.Perm (w935068 g 2)
  exponent : w935068 g M → ℕ
  w118836 : ℕ
  w270132 : ℕ
  w261735 : ∀ a s, w804087 a s → w804087 (perm a) (w132652 s)
  w610866 : ∀ a b, w319653 a b → w319653 (perm a) (perm b)
  w334906 : ∀ τ, w137641 τ → ∀ a,
    w667951 M τ a = w794249 M ^ exponent a * factor τ * w667951 M (act τ) (perm a)
  w944563 : ∀ τ, w137641 τ → ∀ E : Fin g → w935068 g M,
    w652013 M τ E = w794249 M ^ (w270132 + ∑ i, exponent (E i)) * factor τ ^ (g + 2) *
      w652013 M (act τ) (perm ∘ E)
  w775861 : ∀ x : w144373 g, LinearMap.det (fderiv ℂ map x : (w594081 g → ℂ) →ₗ[ℂ] w594081 g → ℂ) =
    w794249 M ^ w118836 * factor (w144437 x.1) ^ (2 * g + 3)

def w398124.v576004 {M : ℕ} (Γ : w398124 g M) : w034115 g →ₐ[ℂ] w034115 g :=
  w999892.v576004 Γ.map Γ.contDiffOn Γ.mapsTo

def w669896 (g M : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ Γ : w398124 g M, w149763 c (Γ.act τ)

def w005582 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → w669896 g M c

end w439130.w611278
