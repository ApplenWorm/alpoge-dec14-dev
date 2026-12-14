module
public import P.M25834
public import P.M51912

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

def w189488 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K],
  (∀ O : v566686 F K, ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = v080867 O f) ∧ (∀ c : F, v080867 O (algebraMap F K c) = c) ∧
    ∀ f, v080867 O f ≠ 0 → f⁻¹ ∈ O.1) ∧
  ∀ t : K, Transcendental F t → FiniteDimensional F⟮t⟯ K → ∀ c : F,
    {O : v566686 F K | v080867 O t = c}.encard ≤ (2 * finrank F⟮t⟯ K : ℕ)

def w807783 (G : ℕ → ℕ) : Prop := ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F]
  [Algebra F₀ F] [Field K] [Algebra F K] (P : F₀[X][X]) (t y : K) (g : ℕ), w030724 F K → w027929 P g →
    w887255 (P.map (mapRingHom (algebraMap F₀ F))) t y →
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀) (B : Set (v566686 F K)), w030724 F₀ K₀ ∧
        w887255 P t₀ y₀ ∧ w236986 F₀ K₀ = w236986 F K ∧ B.encard ≤ G g ∧
        (∀ (P' : F₀[X][X]) (t' y' : K₀), w887255 P' t' y' →
          ∃ t'' y'' : K, w887255 (P'.map (mapRingHom (algebraMap F₀ F))) t'' y'') ∧
        ∀ O ∉ B, ∀ a b : F₀, algebraMap F₀ F a = v080867 O t → algebraMap F₀ F b = v080867 O y →
          ∃ w848696 : v566686 F₀ K₀, v080867 w848696 t₀ = a ∧ v080867 w848696 y₀ = b

def w828696 (G : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (P : k[X][X])
  (t y : K) (n : ℕ), w030724 k K → w887255 P t y → w027929 P n →
    (P.IsPrimitive → {p : k × k | P.evalEval p.1 p.2 = 0}.encard ≤ (v566686 k K).encard + G n) ∧ w236986 k K ≤ G n

def w359300 (G : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [CharZero L] (g : ℕ),
  let A : ℕ → PowerSeries L → Prop := fun n f => ∃ W : L[X][X], W ≠ 0 ∧ w027929 W n ∧
    W.eval₂ (Polynomial.coeToPowerSeries.ringHom) f = 0
  (∀ f, A g f → PowerSeries.X ^ (g + 1) ∣ f → f = 0) ∧ (∀ f, A g f → A (G g) (PowerSeries.derivativeFun f)) ∧
    ∀ (n : ℕ) (a : Fin n → PowerSeries L) (W : Polynomial (MvPolynomial (Fin n) L)) (f : PowerSeries L), n ≤ g →
      (∀ i, A g (a i)) → W.natDegree ≤ g → (∀ j, (W.coeff j).totalDegree ≤ g) →
      W.map (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom ≠ 0 →
      W.eval₂ (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom f = 0 → A (G g) f

def w631384 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K) (ι : Type)
  [DecidableEq ι] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P) (e : ℕ), ∃ Φ : w897473.w233111 Y e, ∀ p a b,
    Φ.v915987 (Y.kernel p) a b =
      (∑ l, P.x p (𝓑.dual l) * algebraMap k P.L ((𝓑.table l b a).eval (e : k))) / ((e : P.L) - P.x p 𝓑.t)

def w694077 : Prop := w394520 → w389901 → w544233 w110500
def w933706 : Prop := w189488 → w450958 → ∀ G G', Lift G G' → w332159 G → w592678 G'
def w758358 : Prop := w648276 → w861408 → w187995 → w389901 → w450958 → ∀ G G', v383889 1 G G' →
  w332159 G → w592678 G → w409717 G'
def w633369 : Prop := w189488 → w389901 → w450958 → ∀ G G', Lift G G' → w332159 G → w592678 G →
  w431695 G'
def w717029 : Prop := w189488 → w661175
def w381191 : Prop := ∀ G G', Lift G G' → w359300 G'
def w224878 : Prop := w953679 → v651840.w089210 → w389901 → w855826 → w189488 →
  ∀ G G', Lift G G' → w592678 G → w359300 G → w108314 G'
def w012104 : Prop := w648276 → w189488 → ∀ G G', v383889 1 G G' → w332159 G → w592678 G → w392611 G'
def w048035 : Prop := w692618 → w871276 → w661175 → w922596 → w721881 → w631384 →
  w281135 → w158153 → w855826 → w759989 → w444302 → w015956 →
    ∀ G G', Lift G G' → w592678 G → w686181 G → w698932 G'
def w665616 : Prop := w648276 → w189488 → w661175 → w450958 → ∀ G G', v383889 1 G G' → w592678 G →
  w267643 G'
def w465812 : Prop := w648276 → w189488 → w692618 → w661175 → w855826 → w389901 → w963766 →
  w398081 → w759989 → w444302 → w450958 → ∀ G G', v383889 1 G G' → w592678 G → w431695 G →
    w108314 G → w392611 G → w698932 G → w462909 G → w486920 G'
def w347417 : Prop := w189488 → w389901 → w544233 w110500 → ∀ G G', Lift G G' → w332159 G →
  w054113 G'
def w466147 : Prop := w189488 → w389901 → w692618 → ∀ G G', Lift G G' → w592678 G → w409717 G →
  w431695 G → w267643 G → w483801 G'
def w686045 : Prop := w189488 → w389901 → w692618 → ∀ G G', Lift G G' → w592678 G → w409717 G →
  w267643 G → w486920 G → w054113 G → w011086 G'
def w689262 : Prop := w189488 → w771593 → w726977 → v231799 → ∀ G G', Lift G G' → w807783 G'
def w179461 : Prop := w187995 → ∀ G G', Lift G G' → w828696 G'
def w981062 : Prop := w016441 w110500 → ∀ G G', Lift G G' → w483801 G → w011086 G →
  w054166 G → w669514 G'
def w244104 : Prop := w189488 → w016441 w110500 → w643253 → ∀ G G', Lift G G' →
  w171614 G → w807783 G → w483801 G → w011086 G → w607234 G → w101778 G'
def w435222 : Prop := ∀ G G', Lift G G' → w828696 G → w101778 G → w174758 G'

end w387988.w897473
