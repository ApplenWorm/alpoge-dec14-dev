module
public import P.M88948
public import P.M48503

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

def w252018 {r : ℕ} {L : Type} [Field L] (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (x : Fin (r + 1) → L)
    (c : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, c l * if l ∈ Λ then D (x l / x b) / (x l / x b) else D (x l / x b)

def w192698.w050137 (S : w192698) {ι' : Type} (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k) {p : ℕ}
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∃ μ : Fin S.ω.g → Fin p → S.E, ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), S.ω.Λ o = ∅ → x o = 1 → (∀ i, aeval x (σ i) = 0) →
    S.ω.w402805 o x ∧ ∀ D : Derivation S.E L L,
      (∀ a, S.ω.v080867 a o x D = ∑ i, μ a i • ∑ l, aeval x (c i o l) * D (x l)) ∧
      ∀ i b, x b ≠ 0 → ∑ l, aeval x (c i o l) * D (x l) =
        w252018 (S.ω.Λ b) b x (fun l => aeval (fun j => x j / x b) (c i b l)) D

variable (G G' : ℕ → ℕ)

def w183020 : Prop :=
  ∀ (g : ℕ) (γ ι E : Type) [Fintype γ] [Fintype ι] [DecidableEq ι] [Field E] [CharZero E] [IsAlgClosed E]
    [Algebra.IsAlgebraic ℚ E] (c : γ → E) (x : ι → E), Fintype.card γ + Fintype.card ι ≤ g →
    ∃ (m : ℕ) (K K₀ : Type) (_ : Field K) (_ : CharZero K) (_ : Field K₀) (_ : Algebra E K₀) (W : γ ⊕ ι → K)
      (U : Finset γ) (T : Finset ι) (w545084 : ι → K₀) (D : T → Derivation ℚ K K) (D₀ : T → Derivation E K₀ K₀)
      (z : w439130.V.v294081 K K₀),
      let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
      g ≤ m ∧ G^[30] m ≤ G' g ∧ gen W = ⊤ ∧ AlgebraicIndependent ℚ v ∧ (∀ i, w854558 m v (W i)) ∧
      (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (W (.inr t')) = if t = t' then 1 else 0) ∧
      w440010 W (Sum.elim c x) ∧
      (∀ h : MvPolynomial (γ ⊕ ι) ℤ, v992012 (G^[30] m) h → aeval W h ≠ 0 → aeval (Sum.elim c x) h ≠ 0) ∧
      IntermediateField.adjoin E (Set.range w545084) = ⊤ ∧ IsTranscendenceBasis E (fun t : T => w545084 t) ∧
      w309589 E w545084 x ∧ (∀ j, z.val (W (.inl j)) = algebraMap E K₀ (c j)) ∧ (∀ l, z.val (W (.inr l)) = w545084 l) ∧
      (∀ t, ∀ a ∈ z.A, D t a ∈ z.A ∧ z.val (D t a) = D₀ t (z.val a)) ∧
      ∀ a, w854558 (G^[25] m) v a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

def w031391 : Prop :=
  ∀ (g r p : ℕ) (γ K : Type) [Fintype γ] [Field K] [CharZero K] (W : γ ⊕ Fin (r + 1) → K) (U : Finset γ)
    (T : Finset (Fin (r + 1))) (D : T → Derivation ℚ K K) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (o : Fin (r + 1))
    (q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) (J : Option T → T → Fin p),
    let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
    let ξ : Fin (r + 1) → K := fun l => W (.inr l)
    let w : Fin p → T → K := fun i t => ∑ l, aeval W (q i o l) * D t (ξ l)
    let f : Option T → K := fun s => (Matrix.of fun t t' => w (J s t) t').det
    Fintype.card γ + r + p + 1 ≤ g → gen W = ⊤ → AlgebraicIndependent ℚ v → (∀ i, w854558 g v (W i)) →
    (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (ξ t') = if t = t' then 1 else 0) →
    (∀ i b l, v992012 g (q i b l)) → ξ o = 1 →
    (∀ b, ξ b ≠ 0 → (∀ l ∈ Λ b, ξ l ≠ 0) ∧ ∀ i t, w i t = w252018 (Λ b) b ξ
      (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => ξ j / ξ b) (q i b l)) (D t)) →
    f none ≠ 0 → (Matrix.of fun s t : T => D t (f (some s) / f none)).det ≠ 0 →
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, v992012 (G g) h ∧ aeval W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), w440010 W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, w142145 Λ u x) →
        logHeight x ≤ G g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j)) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w508179 : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.v294081 K),
    S.v129616 P → ∀ D ≠ 0, w243684 (fun D : Derivation S.E K K => S.w911943 D P) D → Infinite (S.w885065 P)

def w646491 : Prop :=
  ∀ (S : w192698) (g p : ℕ) (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k)
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k), v178736 σ → S.w050137 σ c →
    Fintype.card ι' + S.r + p ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ i b l, (c i b l).totalDegree ≤ g) →
    ∀ (z : Fin (S.r + 1) → S.k) (P : S.G.v294081 S.E), P.v753664 (fun l => algebraMap S.k S.E (z l)) → P.w662836 σ →
      (∃ H : AddSubgroup (S.G.v294081 S.E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 σ) ∨
        logHeight z ≤ G g * (S.ω.w166049 z + ∑ i, w913095 (σ i) + ∑ a, ∑ b, ∑ l, w913095 (c a b l)) +
          G (g + finrank ℚ S.k) * (1 + Real.log |(discr S.k : ℝ)|)

def w282137 : Prop :=
  ∀ (g m : ℕ) (F ι κ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι F),
    Fintype.card ι + Fintype.card κ + m ≤ g → (∀ i, (f i).IsHomogeneous m) →
    (∀ x : ι → AlgebraicClosure F, (∀ i, aeval x (f i) = 0) → x = 0) → ∀ b, ∃ (N : ℕ) (a : κ → MvPolynomial ι F),
      ∑ i, a i * f i = X b ^ N ∧ ∀ i, (a i).totalDegree ≤ G g ∧
        w913095 (a i) ≤ G g * (∑ j, w913095 (f j) + finrank ℚ F)

def w142503 : Prop :=
  ∀ (S : w192698) (g m n : ℕ) (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k), (∀ b, S.ω.Λ b = ∅) →
    v178736 σ → (∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.v294081 S.E, P.v753664 y) →
    (∀ (P Q : S.G.v294081 S.E) x y, P.w662836 σ → Q.w662836 σ → P.v753664 x → Q.v753664 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).v753664 fun l => aeval (Sum.elim x y) (law j l)) →
    m + n + S.r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∃ c : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k, S.w050137 σ c ∧
      ∀ i b l, (c i b l).totalDegree ≤ G g ∧
        w913095 (c i b l) ≤ G g * (∑ i, w913095 (σ i) + ∑ j, ∑ l, w913095 (law j l) + finrank ℚ S.k)

def w304008 : Prop := ∀ G G', w767388 G → v483322 G → w301977 G G' → w183020 G G'
def w698835 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w031391 G'
def w789524 : Prop := w626593 → w178686 → w670128 → w508179
def w668010 : Prop := w508179 → ∀ G G' G'', v383889 1 G G' → v383889 1 G' G'' → v483322 G →
  w183020 G G' → w031391 G → w646491 G''
def w346057 : Prop := ∀ G, w646491 G → w256949 G (w300917 G)
def w577383 : Prop := ∀ G G', v383889 1 G G' → w282137 G'
def w815147 : Prop := ∀ G G', v383889 1 G G' → w282137 G → w142503 G'

end w387988.w430892
