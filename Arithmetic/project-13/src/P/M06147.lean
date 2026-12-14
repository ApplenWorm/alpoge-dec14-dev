import P.M10859
import P.M19410
import P.M46618

section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 NumberField Module w351061 w439130.V.v748001 w439130.V.v756704
  w439130.V.v621234
open w439130.w966260.Core (v827334 w647678)
open w439130.w966260.v542217 (w007973 v483322)
open w439130.w966260.w738162 (w875186)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def w029875 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, v992012 (G (N + E)) τ ∧
    w754724 E τ

def w923546 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)
    (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → w420545 g 𝒜 → v992012 g τ →
    ∃ ℬ, w420545 (G g) ℬ ∧ v696127 𝒜 M τ ℬ

def w080762 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.v961944 I → w754724 E τ → v696127 𝒜 M τ ℬ →
    w649349 ℬ I d e δ C r ρ → w649349 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def w221508 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : v827334 γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), w072041 𝓜 I → w233324 𝓜 I → w674945 g 𝓜 →
      ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → w094771 I c → ∃ ρ :
        w300491 p Φ (v129527 (w007973 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J,
          ((ρ f).coeff j).coeff J ∈ w271546 p _ K 1 (N * v957260 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : w300491 p (Fin s) A) (Θ : WittVector p A)
          (v : w300491 p Φ A),
        w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : v174850 fun _ : Fin s => n, t ≤ v957260 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (w223361 : WittVector p A) (v' : w300491 p Φ A),
          w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) w223361 v' ∧ ∀ f,
              w647678 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x =>
                (ε x.1.1).coeff x.1.2) (ρ f)))

end w439130.V.w618655.v477383
