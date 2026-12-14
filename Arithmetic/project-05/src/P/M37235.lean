module
public import P.M69911

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655
variable (G G' : ℕ → ℕ)

def w099719 : Prop :=
  ∀ (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : w725540 law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → r + q ≤ g → (∀ j l, (law j l).totalDegree ≤ g) →
    (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      v140306 (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      (∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ C * m ^ g) →
      ∃ Φ : Polynomial ℤ, w284851 Φ ∧ w849874 (G g) Φ ∧ ∀ w, Polynomial.aeval π Φ (f w) = 0

def w367457 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.v214945 g θ → ∀ O : ValuationSubring S.E, S.w966096 O →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → w038048 O q σ → ∃ Φ : Polynomial ℤ, w284851 Φ ∧
      w849874 (G g) Φ ∧ ∀ u : S.G.v294081 S.E, IsOfFinAddOrder u → S.v154270 O (Polynomial.aeval (S.v089970 σ) Φ u) 0

def w964209 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.v214945 g θ → ∃ V : Finset S.E, w943134 (G g) V ∧
    ∀ (m : ℕ) (u : S.G.v294081 S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.v753664 y → y b = 1 → ∀ l, y l ∈ V

def w557586 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.v214945 g θ → ∃ V : Finset S.E, w943134 (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.w966096 O

def w624297 : Prop :=
  ∀ (g : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    w943134 g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ w038048 O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, w038048 O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def w527689 : Prop :=
  ∀ (g : ℕ) (ι τ E Ω : Type) [Fintype ι] [Fintype τ] [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E]
    [Field Ω] [Algebra E Ω] (v : τ → Ω) (w : ι → Ω), Fintype.card ι + Fintype.card τ ≤ g → AlgebraicIndependent E v →
    (∀ l, w854558 g v (w l)) → ∃ (V : Finset E) (s : Finset (MvPolynomial ι E)), w943134 (G g) V ∧ s.card ≤ G g ∧
      (∀ q ∈ s, q.totalDegree ≤ G g ∧ ∀ α, q.coeff α ∈ V) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (x : ι → L), (∀ q ∈ s, aeval x q = 0) ↔ w309589 E w x

def w660701 : Prop :=
  ∀ (S : w192698) (g : ℕ) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 K) o ξ T,
    S.r + 1 ≤ g → S.w470033 g P o ξ T → ∀ (ι : Type) [Fintype ι] (W : ι → Ω) (T' : Finset ι) (w : ι → S.E),
    Fintype.card ι ≤ g → AlgebraicIndependent S.E (fun t : T' => W t) → w206673 (G g) W T' w →
    ∀ (η : S.G.v294081 Ω) (y : S.G.v294081 S.E) (q : Fin (S.r + 1) → MvPolynomial ι S.E) (b : Fin (S.r + 1) → Ω),
      η.v753664 (fun l => aeval W (q l)) → y.v753664 (fun l => aeval w (q l)) → η.v753664 b →
      (∀ l, w854558 g (fun t : T' => W t) (b l)) → y ∈ S.w213036 P → P.w440010 S.E η

def w283396 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.w534570 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) o ξ T,
    S.w470033 g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) → Nonempty (S.w101886 (G g) P o ξ T)

def w916310 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.v214945 g θ → ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.v294081 L) o b T (H : AddSubgroup (S.G.v294081 S.E)), S.w470033 g δ o b T → S.w213036 δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.w402805 o e → (0 : S.G.v294081 S.E).v753664 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      w943134 (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.v294081 S.E) x, p.v753664 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.v294081 S.E,
        p'.v753664 (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).v753664 y → y o = 1 → eval y (f o) ≠ 0 → p'.v753664 fun l => eval y (f l)

def w379642 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.v214945 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) o ξ T (Ψ : S.w101886 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), w943134 (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ w284851 Φ ∧ w849874 (G g) Φ ∧
      ∀ (x : S.G.v294081 S.E) w (n : ℕ), x.v753664 w → w206673 (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.v089970 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.v089970 σ) Φ (S.v089970 τ x - x) ∈ Ψ.H

def w180140 : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∀ T : Submodule E (n → E),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, (fun i => (s ^ (G (Fintype.card n)).factorial) (v i)) ∈ T

def w826494 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.w534570 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) o ξ T (Ψ : S.w101886 g P o ξ T),
    ∀ (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ) (x : S.G.v294081 S.E) w, (∀ t ∈ Ψ.V, σ t = t) → Φ ≠ 0 → w849874 g Φ →
      x.v753664 w → w206673 (G g) ξ T w → Polynomial.aeval (S.v089970 σ) Φ x ∈ Ψ.H →
        (S.v089970 σ ^ (G g).factorial) x - x ∈ Ψ.H

def w116109 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.w534570 g θ → ∀ (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (τ : Type) [Fintype τ] (v : τ → Ω) (n : ℕ) (η : Fin (n + 1) → S.G.v294081 Ω)
    (b : Fin (n + 1) → Fin (S.r + 1) → Ω) (a : Fin (n + 1) → ℤ), Fintype.card τ + n ≤ g → AlgebraicIndependent S.E v →
    (∀ i, (η i).v753664 (b i) ∧ (a i).natAbs ≤ g ∧ ∀ l, w854558 g v (b i l)) →
    ∃ o y, S.ω.w402805 o y ∧ (∑ i, a i • η i).v753664 y ∧ ∀ l, w854558 (G g) v (y l)

def w068261 : Prop :=
  ∀ (g : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (V : Finset E), w943134 g V →
    ∃ _ : NumberField (IntermediateField.adjoin F (V : Set E)), finrank F (IntermediateField.adjoin F (V : Set E)) ≤ G g ∧
      Real.log |(discr (IntermediateField.adjoin F (V : Set E)) : ℝ)| ≤
        G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w903042 : Prop :=
  ∀ (S : w192698) (g : ℕ) (θ : S.k), S.v214945 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) o ξ T (Ψ : S.w101886 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), w943134 (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.v294081 S.E) w (n : ℕ), x.v753664 w → w206673 (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.v089970 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.v089970 τ x - x) ∈ Ψ.H

def w687076 : Prop := w603568 → ∀ G G', v383889 1 G G' → w099719 G'
def w775300 : Prop := w603568 → w272833 → w366495 → w353635 →
  ∀ G G', v383889 1 G G' → w099719 G → w367457 G'
def w023077 : Prop := ∀ G G' G'', v383889 1 G G' → v383889 1 G' G'' → v483322 G → w301977 G G' → w116109 G →
  w660701 G → w964209 G''
def w822190 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w557586 G'
def w178517 : Prop := ∀ G G', v383889 1 G G' → w624297 G'
def w190676 : Prop := ∀ G G', v383889 1 G G' → v483322 G → v074912.w068381 G → w493200 G → w527689 G'
def w441400 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w527689 G → w660701 G'
def w334195 : Prop := w366495 → ∀ G G', v383889 1 G G' → v483322 G → w398376 G → w314576 G →
  w527689 G → w283396 G'
def w525055 : Prop :=
  ∀ G G', v383889 1 G G' → v483322 G → w493200 G → w880061 G → w527689 G → w916310 G'
def w146430 : Prop := w353635 → w766761 → w267093 → ∀ G G', v383889 1 G G' → v483322 G →
  w367457 G → w964209 G → w557586 G → w624297 G → w660701 G → w916310 G →
  w379642 G'
def w463636 : Prop := ∀ G G', v383889 1 G G' → w180140 G'
def w642734 : Prop := w578328 → w785084 → ∀ G G' G'', v383889 1 G G' → v383889 1 G' G'' → v483322 G →
  w301977 G G' → w564646 G → w660701 G → w116109 G → w180140 G → w826494 G''
def w132513 : Prop := ∀ G G', v383889 1 G G' → v483322 G → w116109 G'
def w122540 : Prop := ∀ G G', v383889 1 G G' → w068261 G'
def w480672 : Prop :=
  ∀ G G', v383889 1 G G' → w379642 G → w826494 G → w903042 G'
def w736963 : Prop := ∀ G G' G'', v383889 1 G G' → v383889 1 G' G'' → v483322 G → w301977 G G' →
  w403482 G → w116109 G → w283396 G → w903042 G → w398376 G → w635549 G →
  w952844 G → w068261 G → w731597 G''

end w387988.w430892
