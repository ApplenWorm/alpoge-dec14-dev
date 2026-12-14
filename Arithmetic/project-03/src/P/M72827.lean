module
public import P.M01925

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Filter Asymptotics Topology

variable {g : ℕ}

def w748910 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M) :
    Set (Fin g → ℂ) :=
  {z | w304546 M τ z b ≠ 0}

def w225383 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b c : w935068 g M) :
    w748910 M τ b → ℂ :=
  fun z => w304546 M τ z c / w304546 M τ z b

def w558961 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M) :
    Subalgebra ℂ (w748910 M τ b → ℂ) :=
  Algebra.adjoin ℂ (Set.range (w225383 M τ b))

def w093732 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (z₀ : w748910 M τ b) : Ideal (w558961 M τ b) :=
  RingHom.ker ((Pi.evalRingHom (fun _ : w748910 M τ b => ℂ) z₀).comp
    (w558961 M τ b).val.toRingHom)

instance w657815 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : w935068 g M) (z₀ : w748910 M τ b) : (w093732 M τ b z₀).IsPrime :=
  RingHom.ker_isPrime _

abbrev w674193 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (z₀ : w748910 M τ b) : Type :=
  Localization.AtPrime (w093732 M τ b z₀)

def w615121 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (z₀ : w748910 M τ b) (I : Fin g → w935068 g M) (j : Fin g) :
    w558961 M τ b :=
  ⟨w225383 M τ b (I j), Algebra.subset_adjoin ⟨I j, rfl⟩⟩ -
    algebraMap ℂ (w558961 M τ b) (w225383 M τ b (I j) z₀)

def w856286 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (I : Fin g → w935068 g M) (z : Fin g → ℂ) : ℂ :=
  (Matrix.of fun j k : Fin g => fderiv ℂ
    (fun w => w304546 M τ w (I j) / w304546 M τ w b) z (Pi.single k 1)).det

def w631651 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ (b c : w935068 g M) (k : Fin g),
      ∃ P : MvPolynomial (w935068 g M) ℂ, ∀ z, w304546 M τ z b ≠ 0 →
        fderiv ℂ (fun w => w304546 M τ w c / w304546 M τ w b) z (Pi.single k 1) =
          eval (fun a => w304546 M τ z a / w304546 M τ z b) P

def w417181 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ b : w935068 g M,
      Algebra.trdeg ℂ (w558961 M τ b) ≤ Fintype.card (Fin g)

def w789195 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (z₀ : w748910 M τ b) (I : Fin g → w935068 g M) : Prop :=
  IsLocalRing.maximalIdeal (w674193 M τ b z₀) =
    Ideal.span (Set.range fun j => algebraMap (w558961 M τ b) (w674193 M τ b z₀)
      (w615121 M τ b z₀ I j))

def w643512 : Prop :=
  w631651 → w417181 →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ (b : w935068 g M)
        (z₀ : w748910 M τ b) (I : Fin g → w935068 g M),
        w856286 M τ b I z₀ ≠ 0 → w789195 M τ b z₀ I

def w580515 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (z₀ : w748910 M τ b) : Prop :=
  (∀ (k : ℕ) (a : w558961 M τ b),
    (fun z : w748910 M τ b => (a : w748910 M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : w748910 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k) →
    algebraMap (w558961 M τ b) (w674193 M τ b z₀) a ∈
      IsLocalRing.maximalIdeal (w674193 M τ b z₀) ^ k) ∧
  ∀ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ → ∀ k : ℕ, ∃ a : w558961 M τ b,
    (fun z : w748910 M τ b => H z - (a : w748910 M τ b → ℂ) z) =O[𝓝 z₀]
      (fun z : w748910 M τ b => ‖(z : Fin g → ℂ) - z₀‖ ^ k)

def w343945 : Prop :=
  w944295 → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ (b : w935068 g M) (z₀ : w748910 M τ b) (I : Fin g → w935068 g M),
      w856286 M τ b I z₀ ≠ 0 → w789195 M τ b z₀ I →
        w580515 M τ b z₀

def w913970 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (z₀ : w748910 M τ b) : Prop :=
  ∀ s t : w558961 M τ b,
    (∃ H : (Fin g → ℂ) → ℂ, AnalyticAt ℂ H z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (s : w748910 M τ b → ℂ) z = (t : w748910 M τ b → ℂ) z * H z) →
    ∃ u v : w558961 M τ b, (u : w748910 M τ b → ℂ) z₀ ≠ 0 ∧ s * u = t * v

def w285403 : Prop :=
  w944295 → ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ (b : w935068 g M) (z₀ : w748910 M τ b),
      w580515 M τ b z₀ → w913970 M τ b z₀

def w195963 : Prop :=
  w944295 → w796956 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ (b : w935068 g M)
        (z₀ : w748910 M τ b), w913970 M τ b z₀) →
    w695167

end w439130.w611278
