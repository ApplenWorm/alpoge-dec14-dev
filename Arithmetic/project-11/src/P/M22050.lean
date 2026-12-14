import P.M04338

section

noncomputable section
namespace w403962.w820376.w057328
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module _root_.w351061
open w357961.w080701 (w702044)
open Fintype (card)

structure v995985 (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))

def w864373 {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ)
    (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)

namespace v995985
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : v995985 Φ η ψ ζ)

def w464261 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := w864373 v u (𝒞.β f)

def v493246 {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S :=
  (𝒞.z f i).elim 0 (w864373 v u)

def v074912 [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g

def w734346 {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.w464261 v u f.1 ^ b * v f.2 ^ D

def w553362 {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) :
    ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.v493246 v u f.1) fun o => o.elim 1 v * v (inv f.2)
end v995985

section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : w759676.w972680 γ s Φ Unit) (𝒞 : v995985 Φ
    η ψ ζ) (p : ℕ)
  [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (w702044 p))

def w281707 {S : Type} [CommRing S] [Algebra (w702044 p) S] (T : w300491 p (Fin s) S) (Θ : WittVector p S)
    (v : w300491 p Φ S) :
    Prop := w957938.w320435 𝓜
        (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T Θ v

def w037331 (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (w702044 p) Ω] T Θ (v : w300491 p Φ Ω),
  w281707 𝓜 p c T Θ v → Function.Injective (ev (w702044 p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ w271546 p (fun _ : Φ => n) (w702044 p) 1 k, ev (w702044 p) _ v Q ≠ 0 ∧ ∀ f,
      ∃ R ∈ w271546 p (fun _ : ζ => n) (w702044 p) 1 k,
          ∀ (Ω' : Type) [Field Ω'] [Algebra (w702044 p) Ω'] [Algebra Ω Ω'] [IsScalarTower (w702044 p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (w702044 p) _ v Q) =
          w011551 (𝒞.w464261 (w300491.map (algebraMap Ω Ω') v) u f) R
              (𝒞.v493246 (w300491.map (algebraMap Ω Ω') v) u f)

def w884518 (b D k : ℕ) (P : w759676.w330045 (w702044 p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ w271546 p (fun _ : ζ ⊕ Option Φ => n) (w702044 p) 1 k,
      ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] T Θ
    (v : w300491 p Φ S) (u : η → (WittVector p S)ˣ), w281707 𝓜 p c T Θ v →
      ev (w702044 p) _ v P = w011551 (𝒞.w734346 b D v u f) R (𝒞.w553362 𝓜.inv v u f)

def w000643 (P : w759676.w330045 (w702044 p) n Φ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (w702044 p) Ω] T Θ (v : w300491 p Φ Ω),
  w281707 𝓜 p c T Θ v → Function.Injective (ev (w702044 p) (fun _ : Fin s => n) T) →
      ev (w702044 p) _ v P ≠ 0

def w076653 (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → w759676.w330045 (w702044 p) n (Fin s)) (P : Fin m →
      w759676.w330045 (w702044 p) n Φ)
    (h : MvPolynomial (Fin s) (w702044 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ w271546 p _ _ 1 e ∧ w884518 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S), w281707 𝓜 p c T Θ v →
      ev (w702044 p) _ T (w199037 p (fun _ : Fin s => n) _ h) = ∑ i,
          ev (w702044 p) _ T (A i) * ev (w702044 p) _ v (P i)
end AtPrime

def v225906 (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : w759676.w972680 γ s Φ Unit)
    (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := w472808 𝓜 I ∧ w402444 𝓜 I ∧ w003258.w069064 g 𝓜

variable (a : ℕ) (G : ℕ → ℕ)

def w219302 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 :
    w759676.w972680 γ s Φ Unit) I
  (n g : ℕ), v225906 g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (w702044 p)), w215010 I c →
      ∀ P ∈ w271546 p
          (fun _ : Φ => n) (w702044 p) 1 g, ∃ A : Fin 𝓜.W.natDegree →
              w759676.w330045 (w702044 p) n (Fin s),
          (∀ j, A j ∈ w271546 p _ _ 1 (G g)) ∧
              ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S),
        w281707 𝓜 p c T Θ v →
        (w002467 (fun g => WittVector.map (algebraMap (w702044 p) S) (c g)) T 𝓜.dl).coeff
          0 ^ (E * p ^ (n - 1)) * ev (w702044 p) _ v P = ∑ j, ev (w702044 p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)

def w877773 : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : w759676.w972680 γ s Φ
    Unit) I,
  w472808 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w702044 p))
    (P : w759676.w330045 (w702044 p) n (Φ ⊕ η ⊕ η)), w215010 I c → 0 < n → (∀ (Ω :
        Type) [Field Ω]
      [Algebra (w702044 p) Ω] T Θ (v : w300491 p Φ Ω) (u : η → (WittVector p Ω)ˣ), w281707 𝓜 p c T Θ v →
      Function.Injective (ev (w702044 p) (fun _ : Fin s => n) T) → ev (w702044 p) _
      (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S) (u : η → (WittVector p S)ˣ),
      w281707 𝓜 p c T Θ v → ev (w702044 p) _
          (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0

def w657308 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : w759676.w972680 γ
    s Φ Unit) I
  (n g : ℕ), v225906 g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (w702044 p)),
    w215010 I c → ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i))
        (_ : ∀ i, Algebra (w702044 p) (Ω i)) (T : ∀ i, w300491 p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, w300491 p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (w702044 p)),
      (∀ i, w281707 𝓜 p c (T i) (Θ i) (v i) ∧
        Function.Injective (ev (w702044 p) (fun _ : Fin s => n) (T i)) ∧ (Γ i).totalDegree ≤ 2 * g ∧ ∀ j,
        aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (w702044 p) Ω'] T' w223361 (v' : w300491 p Φ Ω'),
        w281707 𝓜 p c T' w223361 v' → Function.Injective (ev (w702044 p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[w702044 p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j

def w286296 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ)
    (𝓜 : w759676.w972680 γ s Φ Unit) I
  (𝒞 : v995985 Φ η ψ ζ) (n g k b : ℕ), v225906 g 𝓜 I → 0 < n →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (w702044 p)), w215010 I c →
      w037331 𝓜 𝒞 p n c k → ∃ P ∈ w271546 p (fun _ : Φ => n) (w702044 p) 1 (b * k + 2 * g : ℕ),
          w000643 𝓜 p n c P ∧ w884518 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P

def w523330 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : w759676.w972680 γ s Φ
    Unit) I
  (n g : ℕ), v225906 g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (w702044 p)),
    w215010 I c → ∀ P ∈ w271546 p (fun _ : Φ => n) (w702044 p) 1 g, w000643 𝓜 p n c P →
      ∃ N ∈ w271546 p (fun _ : Fin s => n) (w702044 p) 1 (G g),
        ∃ P' ∈ w271546 p (fun _ : Φ => n) (w702044 p) 1 (G g), N ≠ 0 ∧
          ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S), w281707 𝓜 p c T Θ v →
              ev (w702044 p) _ T N = ev (w702044 p) _ v P * ev (w702044 p) _ v P'

def w092185 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : w759676.w972680
    γ s Φ Unit) I
  (n t g : ℕ), v225906 g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (w702044 p)), w215010 I c → ∃ Δ :
      (v174850 fun _ : Fin s => n) → w759676.w330045 (w702044 p) n Φ →
          w759676.w330045 (w702044 p) n Φ, ∀ J, v957260 p 1 J ≤ t →
          (∀ (k : ℕ) P, P ∈ w271546 p _ _ 1 k → Δ J P ∈ w271546 p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : v995985 Φ η ψ ζ) (b E k : ℕ) P,
        w884518 𝓜 𝒞 p n c b E k P → w884518 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : w759676.w330045 (w702044 p) n (Fin s)) P P',
          (∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S), w281707 𝓜 p c T Θ v →
              ev (w702044 p) _ T N = ev (w702044 p) _ v P * ev (w702044 p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] T Θ (v : w300491 p Φ S), w281707 𝓜 p c T Θ v →
          ev (w702044 p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
                ev (w702044 p) _ v (Δ q.1 P) * ev (w702044 p) _ v (Δ q.2 P')

def w254375 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η]
    [Fintype ζ] (s : ℕ)
  (𝓜 : w759676.w972680 γ s Φ Unit) I (𝒞 : v995985 Φ η ψ ζ) (n g : ℕ), v225906 g 𝓜 I → 0 < n → n +
      s ≤ a → ∃ D ≤
    G g, ∀ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (w702044 p),
      w215010 I c → w037331 𝓜 𝒞 p n c g → w076653 𝓜 𝒞 p n c b D (G (g + b))

def w046860 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : w759676.w972680 γ s Φ Unit) (𝒞 : v995985 Φ η ψ ζ) (b D g : ℕ),
      w003258.w069064 g 𝓜 → 𝒞.v074912 g →
      b + D ≤ g →
  ∃ 𝒜 : w413887 γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), w003258.w080016
      (G g) 𝒜 ∧
    (∀ I, w472808 𝓜 I → 𝒜.w940079 I) ∧ (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ)
      (c : γ → WittVector p (w702044 p)), w076653 𝓜 𝒞 p n c b D e → w393499 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ),
      w957938.w320435 𝓜 c t ϑ v → let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      w002467 c x 𝒜.D ≠ 0 ∧ w678977 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, w678977 c x ϑ (𝒜.z f i) / w002467 c x 𝒜.D = 𝒞.w553362 𝓜.inv v u f
            i) ∧
        ∀ f, w678977 c x ϑ (𝒜.β f) / w002467 c x 𝒜.D = 𝒞.w734346 b D v u f

def w517102 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : w759676.w972680 γ s Φ Unit) I (𝒞 : v995985 Φ η ψ ζ) (n g Q : ℕ), v225906 g 𝓜 I → 𝒞.v074912 g
      →
      0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, w215010 I c → w037331 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) →
        w215010 I c →
    w957938.w320435 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g *
        J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.v493246 v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.v493246 v u (f₁ w) i) ≤ 1) →
    J ≤ g * w403962.w136331 (𝒞.w464261 v u) f₀ f₁ → w764877 (G g) (J / (Q + 1)) t

def w339330 : Prop := ∀ a G G', v155653 a G G' → w548939 a G → w219302 a G'
def w391134 : Prop := w657308 → w877773 → w286296
def w670475 : Prop := ∀ a G G', v155653 a G G' → w219302 a G → w523330 a G'
def w135773 : Prop := w957938.w383949 → ∀ a G G', v155653 a G G' →
    w003258.w221508 G →
    w092185 G'
def w407048 : Prop := w286296 → ∀ a G G', v155653 a G G' → w219302 a G →
  w523330 a G → w092185 G → w727102 a G → w254375 a G'
def w312931 : Prop := ∀ a G G', v155653 a G G' → w254375 a G →
  w046860 G → (w686262 a G fun _ => True) → w517102 a G'

end w403962.w820376.w057328
