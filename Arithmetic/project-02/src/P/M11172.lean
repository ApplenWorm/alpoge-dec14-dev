module
public import P.M52505
public import P.M79251
public import P.M48503

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w607049 w439130.V w439130.V.w618655

def w470579 (g : ℕ) {γ k : Type} [Field k] (c : γ → k) {r : ℕ} (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, v992012 g q ∧ aeval (Sum.elim (fun j => C (c j)) X) q = p

def w970900 {γ k K : Type} [Field k] [Field K] [Algebra k K] (c : γ → k) (U : Finset γ) {r : ℕ}
    (ξ : Fin (r + 1) → K) (T : Finset (Fin (r + 1))) : U ⊕ T → K :=
  Sum.elim (fun j => algebraMap k K (c j)) fun t => ξ t

def w473788.w126505.w534570 {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.w126505 o ξ) (g : ℕ) (c : γ → k) (U : Finset γ)
    (T : Finset (Fin (r + 1))) : Prop :=
  gen c = ⊤ ∧ Fintype.card γ + r + ω.g + 1 ≤ g ∧ (∀ a b l, w470579 g c (ω.c a b l)) ∧
    (∃ a : Fin Φ.n → Fin ω.g, ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
    AlgebraicIndependent ℚ (w970900 c U ξ T) ∧ (∀ j, w854558 g (fun j : U => c j) (c j)) ∧
    ∀ l, w854558 g (w970900 c U ξ T) (ξ l) ∧ ∀ i, w854558 g (w970900 c U ξ T) (Φ.D i (ξ l))

def w451606 (g : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : w439130.V.v294081 K F) : Prop :=
  ∀ a, w854558 g y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

variable (G G' : ℕ → ℕ)

def w821079 : Prop :=
  ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.w889322 g w → gen w = ⊤ →
    ∃ h : MvPolynomial ι ℤ, v992012 (G g) h ∧ aeval w h ≠ 0 ∧ ∀ (F : Type) [Field F] (w' : ι → F), w440010 w w' →
      aeval w' h ≠ 0 → ∃ z : w439130.V.v294081 E.K F, w451606 g E.y z ∧ ∀ l, z.val (w l) = w' l

def w564646 : Prop :=
  ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.w889322 g w → ∀ (L : Type) [Field L] [CharZero L]
    (x : ι → L), (∀ h : MvPolynomial ι ℤ, v992012 (G g) h → aeval w h = 0 → aeval x h = 0) → w440010 w x

def w742008 : Prop :=
  ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (f : E.K), E.w889322 g c →
    E.w889322 g y → w854558 g E.y f → (∀ O : ValuationSubring E.K, (∀ a ∈ gen c, a ∈ O) → (∀ i, y i ∈ O) → f ∈ O) →
    ∀ (F : Type) [Field F] (z : w439130.V.v294081 E.K F), w451606 (G g) E.y z →
      ∀ (w : AbsoluteValue F ℝ) (μ ν : ℝ), 1 ≤ μ → 1 ≤ ν → (∀ i, w (z.val (y i)) ≤ μ) →
        (∀ a, w913216 (G g) c a → a ∈ z.A → w (z.val a) ≤ ν) →
        w (z.val f) ≤ G g * ν * μ ^ G g ∧ (IsNonarchimedean w → w (z.val f) ≤ ν * μ ^ G g)

def w473788.w496685 {γ k F : Type} [Fintype γ] [Field k] [Field F] [NumberField F] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w473788 ρ) (G : ℕ → ℕ) (g : ℕ) (c : γ → F) (x : Fin (r + 1) → F) : ℝ :=
  (1 / (g + 1) : ℝ) * logHeight x + G g * (ω.w166049 x + ∑ j, logHeight₁ (c j)) +
    G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w836880 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (_ : ω.w606158), ω.v862333 →
    ω.v556251 → w605312 g θ ρ ω → ∀ (K : Type) [Field K] [CharZero K] [Algebra k K] (o : Fin (r + 1))
      (ξ : Fin (r + 1) → K), ω.v079265 o ξ →
      ∃ (Φ : ω.w126505 o ξ) (T : Finset (Fin (r + 1))), Φ.w534570 (G g) (fun _ : Unit => θ) ∅ T

def w026926 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.w126505 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.w534570 g c U T →
    ∀ (F : Type) [Field F] [NumberField F] (z : w439130.V.v294081 K F), w451606 (G g) (w970900 c U ξ T) z → ∀ a b,
      w449595 (B := Option {β : K × Fin Φ.n // w854558 g (w970900 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0})
        (fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1)
        a b ≤ ω.w496685 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def w651519 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.w126505 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.w534570 g c U T → ω.w048032 o ξ →
    ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), (∀ i, w470579 g c (σ i)) → ω.w524619 o ξ σ →
    ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ a, algebraMap k K a ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1) →
      ∃ u i, w854558 (G g) (w970900 c U ξ T) u ∧ Φ.D i u / u ∉ O

def w243197 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.w126505 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.w534570 g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, w854558 g (w970900 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), w309589 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) →
      ∃ u i, w854558 (G g) (w970900 c U ξ T) u ∧ u ∈ O ∧ u⁻¹ ∈ O ∧ Φ.D i u ∉ O

def w121545 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.w126505 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.w534570 g c U T → ω.w048032 o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, w470579 g c (σ i)) → ω.w524619 o ξ σ →
    ∀ (F : Type) [Field F] [NumberField F] (z : w439130.V.v294081 K F), w451606 (G g) (w970900 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      v231767 e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
        G g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          ω.w496685 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def w931010 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.w126505 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.w534570 g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, w854558 g (w970900 c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), w309589 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ (F : Type) [Field F] [NumberField F] (z : w439130.V.v294081 K F), w451606 (G g) (w970900 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
        ω.w496685 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def w161317 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.w126505 o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.w534570 g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ s : MvPolynomial (Fin (r + 1)) k, w470579 g c s → aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ∀ (F : Type) [Field F] [NumberField F] (z : w439130.V.v294081 K F), w451606 (G g) (w970900 c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
        ω.w496685 G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def w215539 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
    ∀ (ω : w473788 ρ) (_ : ω.w606158), ω.v862333 → ω.v556251 → ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1))
      (ζ : Fin (r + 1) → K), ω.v079265 o ζ → ∀ b, ω.Λ b = ∅ →
      ∃ d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L]
        (x : Fin (r + 1) → L), ω.w402805 b x → ∀ (D : Derivation k L L) l,
          D (x l) = ∑ a, ω.v080867 a b x D * aeval x (d a l)

def w460101 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w821079 G'
def w990336 : Prop := ∀ G G', v383889 1 G G' → v483322 G → v074912.w068381 G → w564646 G'
def w114374 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w742008 G'
def w367575 : Prop := w623583 → ∀ G G', w767388 G → v483322 G → w301977 G G' → w836880 G'
def w515944 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w026926 G'
def w631147 : Prop := ∀ G G' G'', v383889 1 G G' → v383889 1 G' G'' → v483322 G → w564646 G → w301977 G G' → w651519 G''
def w989680 : Prop := ∀ G G' G'', v383889 1 G G' → v383889 1 G' G'' → v483322 G → w564646 G → w301977 G G' → w243197 G''
def w200707 : Prop :=
  ∀ G G', v383889 1 G G' → v483322 G → w742008 G → w026926 G → w651519 G → w121545 G'
def w780821 : Prop :=
  ∀ G G', v383889 1 G G' → v483322 G → w742008 G → w026926 G → w243197 G → w931010 G'
def w214405 : Prop :=
  ∀ G G', v383889 1 G G' → v483322 G → w026926 G → w931010 G → w161317 G'
def w903625 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w821079 G → w836880 G → w121545 G →
  w931010 G → w161317 G → w245423 G (w300917 G) →
  w047443 G' (w300917 G') ∧ w238269 G' (w300917 G')
def w010874 : Prop := w366495 → w623583 → w215539
def w587467 : Prop := w215539 → ∀ G G' G'', v383889 1 G G' → v383889 1 G' G'' → v483322 G →
  w301977 G G' → w403482 G → w398376 G → w635549 G → w952844 G → w821079 G →
  w121545 G → w687624 G'' (w300917 G'')
def w961893 : Prop := w623583 → w553932

end w387988.w430892
