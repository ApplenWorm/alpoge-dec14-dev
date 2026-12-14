module
public import P.M82260
public import P.M24910

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField MvPolynomial

def w097616 : Prop :=
  ∀ S : w192698, ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.w966096 O

def w353635 : Prop :=
  ∀ (S : w192698) (O : ValuationSubring S.E), S.w966096 O → ∃ H H₁ : AddSubgroup (S.G.v294081 S.E),
    (∀ p, p ∈ H ↔ S.Integral O p) ∧ (∀ p, p ∈ H₁ ↔ S.v154270 O p 0) ∧
      ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.v154270 O p q

def w766761 : Prop :=
  ∀ (S : w192698) (O : ValuationSubring S.E), S.w966096 O →
    (∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.w402805 o e → (0 : S.G.v294081 S.E).v753664 e → (∀ l, e l ∈ O) →
      ∀ (p q : S.G.v294081 S.E) x y (γ γ' : O.ValueGroup), p.v753664 x → q.v753664 y → x o = 1 → y o = 1 → γ < 1 → γ' < 1 →
        (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
        ∃ z, (p + q).v753664 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ') ∧
    ∀ (u : S.G.v294081 S.E) (m : ℕ), S.v154270 O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0

def w257916 : Prop :=
  ∀ (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (T : Finset E),
    ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ O.valuation (p : E) < 1 ∧ (∀ t ∈ T, t ∈ O) ∧
      ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ w038048 O q σ) ∧
          w402338 O p {τ | τ ∈ F.fixingSubgroup ∧ w038048 O 1 τ}

structure w725540 {κ : Type} [Field κ] {r n : ℕ}
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V] where
  Has : V → (Fin (r + 1) → κ) → Prop
  w345183 : ∀ v, ∃ x, Has v x
  ne_zero : ∀ {v x}, Has v x → x ≠ 0
  w539326 : ∀ {v x y}, Has v x → (Has v y ↔ ∃ c : κ, c ≠ 0 ∧ y = c • x)
  ext : ∀ {v w x}, Has v x → Has w x → v = w
  complete : ∀ {v w x y}, Has v x → Has w y → ∃ j l, eval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ {v w x y}, Has v x → Has w y → ∀ j l, eval (Sum.elim x y) (law j l) ≠ 0 →
    Has (v - w) fun l => eval (Sum.elim x y) (law j l)

def w603568 : Prop :=
  ∀ (κ K n : Type) [Field κ] [Field K] [Algebra κ K] [Finite n] (ξ : n → K),
    IntermediateField.adjoin κ (Set.range ξ) = ⊤ → ∀ d : ℕ, Algebra.trdeg κ K = d → ∃ C : ℕ, ∀ (D : ℕ)
      (f : Option (Fin d) → MvPolynomial n κ), 0 < D → (∀ i, (f i).totalDegree ≤ D) →
      AlgebraicIndependent κ (fun i => aeval ξ (f (some i)) / aeval ξ (f none)) →
      Module.rank (IntermediateField.adjoin κ (Set.range fun i => aeval ξ (f (some i)) / aeval ξ (f none))) K ≤
        (C * D ^ d : ℕ)

def w349040 (p : Polynomial ℤ → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : w725540 law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      v140306 (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      ∃ F : Polynomial ℤ, p F ∧ ∀ w, Polynomial.aeval π F (f w) = 0

def w316152 : Prop := w603568 → w349040 (· ≠ 0)

def w752520 : Prop := w349040 (· ≠ 0) → w349040 w284851

def w024443 : Prop :=
  ∀ (S : w192698) (O : ValuationSubring S.E), S.w966096 O → (∀ u : S.G.v294081 S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → w038048 O q σ → ∃ F : Polynomial ℤ, w284851 F ∧
      ∀ u : S.G.v294081 S.E, IsOfFinAddOrder u → S.v154270 O (Polynomial.aeval (S.v089970 σ) F u) 0

def w591293 : Prop :=
  w272833 → w366495 → w353635 → w349040 w284851 → w024443

def w598519 : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.v294081 K),
    S.v129616 P → ∃ (F : IntermediateField S.k S.E) (T : Finset S.E), FiniteDimensional S.k F ∧
      ∀ O : ValuationSubring S.E, S.w966096 O → (∀ t ∈ T, t ∈ O) → ∀ p : ℕ, p.Prime → O.valuation (p : S.E) < 1 →
      ∀ I : Set (S.E ≃ₐ[S.k] S.E), (∀ τ ∈ I, τ ∈ F.fixingSubgroup ∧ w038048 O 1 τ) → w402338 O p I →
        ∃ c : ℕ, c ≠ 0 ∧ ∀ u : S.G.v294081 S.E, IsOfFinAddOrder u → S.v154270 O u 0 →
          (∀ τ ∈ I, S.v089970 τ u - u ∈ S.w885065 P) → c • u ∈ S.w885065 P

def w939290 : Prop :=
  w366495 → w595768 → w111525 → w353635 → w766761 → w598519

def w267093 : Prop :=
  ∀ (W : Type) [AddCommGroup W] (τ : Module.End ℤ W) (p : ℕ), p.Prime → (∀ w, p ^ 2 • w = 0 → τ w = w) →
    ∀ (t : W) (m : ℕ), τ t ≠ t → p ^ m • (τ t - t) = 0 → ∃ j : ℕ, (τ ^ j) t ≠ t ∧ p • ((τ ^ j) t - t) = 0

def w182215 : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.v294081 K),
    S.G.v415162 → S.v129616 P → ∀ Γ₀ : AddSubgroup (S.G.v294081 S.E), Γ₀.FG →
    S.w785189 {p ∈ S.w213036 P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ F₀ : IntermediateField S.k S.E, FiniteDimensional S.k F₀ →
    ∃ (F : IntermediateField S.k S.E) (A : Set (S.G.v294081 S.E)) (Φ : Polynomial ℤ), F₀ ≤ F ∧ FiniteDimensional S.k F ∧
      S.w486858 P A ∧ (∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ n • t ∈ Γ₀) ∧ w284851 Φ ∧ ∃ σ ∈ F.fixingSubgroup,
        ∀ τ ∈ F.fixingSubgroup, (∀ γ ∈ Γ₀, S.v089970 τ γ = γ) ∧ ∀ t ∈ A, S.v089970 τ t ∈ A ∧
          Polynomial.aeval (S.v089970 σ) Φ (S.v089970 τ t - t) ∈ S.w885065 P

def w278155 : Prop :=
  w272833 → w366495 → w595768 → w364027 → w858923 → w097616 → w353635 →
    w766761 → w257916 → w024443 → w598519 → w267093 → w182215

def w314550 : Prop :=
  ∀ (S : w192698) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.v294081 K),
    S.G.v415162 → S.v129616 P → ∀ Γ₀ : AddSubgroup (S.G.v294081 S.E), Γ₀.FG →
    S.w785189 {p ∈ S.w213036 P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ c ∈ S.w213036 P, ∀ c' ∈ S.w213036 P, c - c' ∈ S.w885065 P

def w374319 : Prop :=
  w366495 → w595768 → w364027 → w670128 → w097616 → w353635 → w182215 →
    w808279 → (∀ R, R ≠ 0 → w650512 R) → w314550

def w099477 : Prop := w314550 → w804523

def w134072 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
    ∀ T : w424533 ρ, (∀ j, T.w449565 j) → ∀ (t : ℕ) (X : w436414 T t) (r' : ℕ) (ι' : Type)
      (ρ' : ι' → MvPolynomial (Fin (r' + 1)) k), v178736 ρ' → ∀ (T' : w424533 ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.w300491 R ≃+ T'.w300491 R),
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.w300491 R),
        φ S (X.map f P) = T'.map f (φ R P)) →
      ∀ (ω : w473788 ρ') (G : ω.w606158), (∀ b, ω.Λ b = ∅ ↔ T'.w449565 b) →
      (∀ (L : Type) [Field L] [Algebra k L], ∃ e : T'.w300491 L ≃+ G.v294081 L, ∀ P x, (e P).v753664 x ↔ T'.v753664 P x) →
      G.v415162

end w387988.w430892
