module
public import P.M62209
public import P.M82260
public import P.M96912
public import P.M34581

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

def v483322 (G : ℕ → ℕ) : Prop :=
  v074912.v602443 G ∧ Field.w955944 ∧ Field.w659887 G ∧ Field.w921464 G ∧ Field.w632519 G ∧
    w332159 G ∧ w805659.w210951 G ∧ w805659.w797880 G ∧ w798481.w998252 G

namespace w192698
variable (S : w192698)

def w534570 (g : ℕ) (θ : S.k) : Prop := ∃ _ : Fintype S.ι, w605312 g θ S.ρ S.ω ∧ S.G.w984725 g θ

def w470033 (g : ℕ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] (δ : S.G.v294081 L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) : Prop :=
  S.ω.w402805 o b ∧ δ.v753664 b ∧ AlgebraicIndependent S.E (fun t : T => b t) ∧ ∀ l, w854558 g (fun t : T => b t) (b l)

structure w778601 (g : ℕ) (θ : S.k) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (C : Type) [Field C]
    [Algebra C Ω] where
  a : ℕ
  u : Fin a → C
  T : Finset (Fin (S.r + 1))
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  w821796 : S.ω.w402805 o ξ
  w994966 : P.v753664 ξ
  card : a + p + S.r + 1 ≤ g
  basis : IsTranscendenceBasis ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t)
  closure : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x
  size : ∀ l, w854558 g (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t) (ξ l)
  quot : ∀ i, w913216 g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap C Ω (u i))
  w041821 : ∀ i b, w536890 g (fun _ : Unit => lam i b) ∧
    w913216 g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap S.E Ω (lam i b))
  stationary : ∀ D, w243684 (fun D : Derivation S.E Ω Ω => S.w911943 D P) D ↔ ∀ i, D (algebraMap C Ω (u i)) = 0
  kernel : ∀ D : Derivation S.E Ω Ω,
    (∀ i, D (algebraMap C Ω (u i)) = 0) ↔ ∀ i, ∑ b, lam i b • S.w911943 D P b = 0
  constant : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.w911943 D P = fun b => algebraMap S.E Ω (v b)

end w192698

variable (G G' : ℕ → ℕ)

def w301977 : Prop :=
  ∀ (g : ℕ) (ι E : Type) [Fintype ι] [Field E] [CharZero E] (x : ι → E), Fintype.card ι ≤ g + 1 →
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra E Ω) (W : ι → Ω) (T : Finset ι),
      g ≤ m ∧ G^[50] m ≤ G' g ∧ w309589 E W x ∧ IsTranscendenceBasis E (fun t : T => W t) ∧
      (∀ i, w854558 m (fun t : T => W t) (W i)) ∧
      ∀ h : MvPolynomial ι ℤ, v992012 (G^[50] m) h → aeval W h ≠ 0 → aeval x h ≠ 0

def w810085 : Prop :=
  ∀ (E : w198150) (g : ℕ) (R : Polynomial E.K) (x : E.K), Fintype.card E.τ ≤ g → R ≠ 0 → R.natDegree ≤ g →
    (∀ i, w854558 g E.y (R.coeff i)) → R.eval x = 0 → w854558 (G g) E.y x

def w493200 : Prop :=
  ∀ (g : ℕ) (Ω C τ τ' ι : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω] [Fintype τ]
    [Fintype τ'] [Fintype ι] (u : τ → C) (t : τ' → Ω) (w : ι → Ω),
    Fintype.card τ + Fintype.card τ' + Fintype.card ι ≤ g →
    AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) t) →
    (∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x) →
    (∀ l, w854558 g (Sum.elim (fun i => algebraMap C Ω (u i)) t) (w l)) →
    ∃ a : MvPolynomial τ' ℤ, a ≠ 0 ∧ a.totalDegree ≤ G g ∧ ∀ (g' : ℕ) (c : τ' → ℕ), g ≤ g' → (∀ i, c i ≤ g') →
      eval (fun i => (c i : ℤ)) a ≠ 0 → ∃ w' : ι → C, (∀ l, w854558 (G g') u (w' l)) ∧
        w309589 C (Sum.elim t w) (Sum.elim (fun i => (c i : C)) w')

def w403482 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.w534570 g θ → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.v079265 o ζ →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (w183258 : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.w470033 (G g) Z w737203 w183258 T₀ ∧ S.w213036 Z = Set.univ

def w398376 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.w534570 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (T : Finset (Fin (S.r + 1))), S.w470033 g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) →
    ∃ C : IntermediateField S.E Ω, Nonempty (S.w778601 (G g) θ P o ξ C)

def w314576 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.w534570 g θ → ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.v294081 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.w778601 g θ P o ξ C),
    ∃ (Q : S.G.v294081 C) (η : Fin (S.r + 1) → C) (H : AddSubgroup (S.G.v294081 S.E)) (δ : S.G.v294081 Ω)
      (o' : Fin (S.r + 1)) (b : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      S.ω.w402805 o η ∧ Q.v753664 η ∧ (∀ l, w854558 (G g) Γ.u (η l)) ∧ w309589 C ξ η ∧
      δ = P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q ∧ S.w213036 δ = H ∧ H ≤ S.w885065 P ∧
      S.w470033 (G g) δ o' b T

def w880061 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.w534570 g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.w470033 g Z w737203 ζ T₀ → S.w213036 Z = Set.univ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.v294081 L) o b T,
    S.w470033 g δ o b T →
    ∃ (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (K₁ : Type) (_ : Field K₁)
      (_ : Algebra S.k K₁) (_ : Algebra S.E K₁) (κ : S.G.v294081 K₁),
      (∀ l, w596923 (G g) (R l) ∧ aeval ζ (R l).leadingCoeff ≠ 0) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.v294081 M) x,
        X.v753664 x → x w737203 = 1 →
        (∀ (η : S.G.v294081 M) y, κ.w440010 S.E η → δ.w440010 S.E (X - η) → η.v753664 y → y w737203 = 1 →
          ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) ∧
        (IsAlgClosed M → (∀ l, aeval x (R l).leadingCoeff ≠ 0) → ∃ (η : S.G.v294081 M) (y : Fin (S.r + 1) → M),
          κ.w440010 S.E η ∧ δ.w440010 S.E (X - η) ∧ η.v753664 y ∧ y w737203 = 1)

def w226155 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.w534570 g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.w470033 g Z w737203 ζ T₀ → S.w213036 Z = Set.univ →
    ∀ q : MvPolynomial (Fin (S.r + 1)) ℤ, v992012 g q → aeval ζ q ≠ 0 →
    ∃ (N : ℕ) (s : Fin N → S.G.v294081 S.E) (y : Fin N → Fin (S.r + 1) → S.E), N ≤ G g ∧
      (∀ j, (s j).v753664 (y j) ∧ ∀ l, w536890 (G g) fun _ : Unit => y j l) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.v294081 M),
        ∃ j, ∀ τ, ∃ x, (X - S.const M (S.v089970 τ (s j))).v753664 x ∧ x w737203 = 1 ∧ aeval x q ≠ 0

def w635549 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.w534570 g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.v294081 K₀) (w737203 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.w470033 g Z w737203 ζ T₀ → S.w213036 Z = Set.univ →
    ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.v294081 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.w778601 g θ P o ξ C),
    ∃ (N : ℕ) (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C), N ≤ G g ∧
      (∀ j, 0 < n j ∧ n j ≤ G g ∧ S.ω.w402805 (o' j) (y j) ∧ (∀ l, w854558 (G g) Γ.u (y j l) ∧
        algebraMap C Ω (y j l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
        ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C), (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
          ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.v080867 b (o' j) (y j) D') =
            n j • ∑ b, Γ.lam i b • S.w911943 D P b) ∧
      ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) → w737083 S.ω.Λ O ξ →
        ∃ j, w737083 S.ω.Λ O fun l => algebraMap C Ω (y j l)

def w142145 {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (x : Fin (r + 1) → F) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, w (x l) ≤ w (x o)

def w275913 : Prop :=
  ∀ (E : w198150) (g r N : ℕ) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : Option (Fin N) × Fin (r + 1) → E.K),
    E.w889322 g ξ → (∀ O : ValuationSubring E.K, (∀ c : ℚ, (c : E.K) ∈ O) → w737083 Λ O (fun l => ξ (none, l)) →
      ∃ j, w737083 Λ O fun l => ξ (some j, l)) →
    ∃ (h : MvPolynomial (Option (Fin N) × Fin (r + 1)) ℤ) (R : ℕ), v992012 (G g) h ∧ aeval ξ h ≠ 0 ∧ 0 < R ∧
      R ≤ G g ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin N) × Fin (r + 1) → F), w440010 ξ x →
        aeval x h ≠ 0 → ∀ w : FinitePlace F, w R = 1 → w142145 Λ w (fun l => x (none, l)) →
          ∃ j, w142145 Λ w fun l => x (some j, l)

def w952844 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.w534570 g θ → ∀ (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (a N p : ℕ) (u : Fin a → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C),
    0 < N → a + N + p ≤ g → AlgebraicIndependent ℚ u → (∀ i, w854558 g u (y i)) →
    (∀ i, w536890 g fun _ : Unit => lam i) →
    (∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.w402805 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.v080867 b (o j) (fun l => y (j, l)) D = n j • w D i) →
    (∀ D, w243684 w D → D = 0) →
    let W : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
      fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (lam i)) y)
    ∃ h : MvPolynomial _ ℤ, v992012 (G g) h ∧ aeval W h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), w440010 W x → aeval x h ≠ 0 →
      ∀ T : Finset (FinitePlace F), (∀ v ∉ T, ∃ j, w142145 S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G g * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w339140 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w301977 G G'
def w082989 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w810085 G'
def w461152 : Prop := ∀ G G', v383889 1 G G' → w493200 G'
def w821171 : Prop := w366495 → ∀ G G', w767388 G → w301977 G G' → w403482 G'
def w444178 : Prop := w626593 → ∀ G G', v383889 1 G G' → v483322 G → w398376 G'
def w412709 : Prop :=
  w670128 → w578328 → ∀ G G', v383889 1 G G' → v483322 G → w493200 G → w314576 G'
def w651656 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w493200 G → w880061 G'
def w147652 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w493200 G → w226155 G'
def w932462 : Prop := w578328 → w794795 → ∀ G G', v383889 1 G G' → v483322 G → w810085 G → w314576 G →
  w880061 G → w226155 G → w635549 G'
def w212096 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w275913 G'
def w870462 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w952844 G'
def w842550 : Prop := ∀ G G' G'', v383889 1 G G' → v383889 1 G' G'' → v483322 G → w301977 G G' →
  w403482 G → w398376 G → w314576 G → w635549 G → w275913 G → w952844 G →
  w517497 G'' (w300917 G'')

end w387988.w430892
