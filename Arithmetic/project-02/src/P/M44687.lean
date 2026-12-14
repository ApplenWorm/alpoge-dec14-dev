module
public import P.M05035

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core MvPolynomial IntermediateField

structure w647568 (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : w658516 s
  hΘ : v489348 X b Θ ∧ (minpoly (w222586 s) Θ).natDegree ≤ b
  χ : w658516 s →+* ℂ
  hχ : ∀ i, χ (v671116 (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → w658516 s
  hy : ∀ i, (y i : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ ∧ v489348 X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : w658516 s
  hζ : (ζ : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ ∧ ζ ^ d.factorial = 1 ∧ IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : w384117 s) / g₀) P = ((v671116 (MvPolynomial.X j) : w658516 s) : w384117 s)

def v182658 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s n : ℕ) (g : Fin n → w658516 s), 2 ≤ X → n ≤ b → (∀ k, v489348 X b (g k)) →
    Module.finrank (w932981 s) (adjoin (w932981 s) (Set.range fun k => (g k : w384117 s))) ≤ b →
    ∃ Θ : w658516 s, v489348 X (G b) Θ ∧ (minpoly (w222586 s) Θ).natDegree ≤ b ∧
      ∀ k, (g k : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯

def w797187 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : v750023 X b s r (w913974 d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (w647568 X (G b) s d S.v812463 fun i => σ i x₀)

structure v540362 (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : w658516 s) (f : Φ → (w932981 s)⟮(Θ : w384117 s)⟯) where
  dl : w222586 s
  δ : w222586 s
  el : Φ → Polynomial (w222586 s)
  small : v721114 X b dl ∧ v721114 X b δ ∧ w901085 X b (minpoly (w222586 s) Θ) ∧
    ∀ φ, w901085 X b (el φ) ∧ w901085 X b (minpoly (w222586 s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((v671116 dl : w658516 s) : w384117 s) * (f φ : w384117 s) = (Polynomial.aeval Θ (el φ) : w658516 s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (w932981 s)⟮(Θ : w384117 s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = w577011 _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (w223361 : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (w222586 s) Θ).eval₂ (aeval T').toRingHom w223361 = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom w223361) →
    IsUnit ((minpoly (w222586 s) Θ).derivative.eval₂ (aeval T').toRingHom w223361) ∧
    (∀ φ, (minpoly (w222586 s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom w223361) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : w658516 s →+* ℂ, χ (v671116 δ) ≠ 0 → ∀ φ,
    ((minpoly (w222586 s) (Polynomial.aeval Θ (el φ))).map (χ.comp v671116)).Separable ∧
    ∀ c, ((minpoly (w222586 s) (Polynomial.aeval Θ (el φ))).map (χ.comp v671116)).IsRoot c →
      ∃ ϑ, ((minpoly (w222586 s) Θ).map (χ.comp v671116)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp v671116) ϑ

def w971394 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Φ : Type) [Fintype Φ] (Θ : w658516 s) (f : Φ → (w932981 s)⟮(Θ : w384117 s)⟯), 2 ≤ X → s ≤ b →
    Fintype.card Φ ≤ b → v489348 X b Θ → (minpoly (w222586 s) Θ).natDegree ≤ b → (∀ φ, w046834 X b (f φ)) →
    Nonempty (v540362 X (G b) Θ f)

def w109198 {s : ℕ} {K : w246491 s} {w421579 : Type} (v : w421579 → K) (β : Fin s → Option w421579) (i : Fin s) : K :=
  (β i).elim (w577011 K i) v

def w591980 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (w421579 : Type) [Fintype w421579] [DecidableEq w421579] (Θ : w658516 s) (𝒟 : w297992 (w932981 s)⟮(Θ : w384117 s)⟯)
    (v : w421579 → (w932981 s)⟮(Θ : w384117 s)⟯), 2 ≤ X → 0 < s → s ≤ b → v489348 X b Θ →
    (minpoly (w222586 s) Θ).natDegree ≤ b → (∀ a, w046834 X b (v a)) →
    ∃ (S : Finset (Fin s → Option w421579)) (root : S) (par : S → S) (pos : S → Fin s)
      (P : S → MvPolynomial (Option (Fin s)) ℤ),
      root.1 = (fun _ => none) ∧ (∀ β : S, 𝒟.det (w109198 v β) ≠ 0 ∧ v721114 X (G b) (P β)) ∧
      (∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧
        aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β)) (P β) = 0 ∧
        aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β)) (pderiv none (P β)) ≠ 0 ∧
        aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
        𝒟.det (w109198 v (par β)) * aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β)) (pderiv none (P β)) =
          -(aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β)) (pderiv (some (pos β)) (P β)) *
            𝒟.det (w109198 v β))) ∧
      ∀ H : Fin s → w421579, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S

def w485880 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] (Γ : Subring (K × L)) {d s : ℕ} (ζ : K) (ζ' : L) (x : Fin d → K) (x' : Fin d → L)
    (g : Fin d → Fin s → K) (g' : Fin d → Fin s → L), (ζ, ζ') ∈ Γ →
    (∀ i, (x i, x' i) ∈ Γ ∧ ((x i)⁻¹, (x' i)⁻¹) ∈ Γ ∧ ∀ j, (g i j, g' i j) ∈ Γ) →
    (∀ b : v719381 d, (b.v929462 ζ x, b.v929462 ζ' x') ∈ Γ ∧ (b.val ζ x, b.val ζ' x') ∈ Γ ∧
      ∀ j, (b.w466165 ζ x g j, b.w466165 ζ' x' g' j) ∈ Γ) ∧
    ∀ H : Fin s → v719381 d, (∀ a, (((H a).v929462 ζ x)⁻¹, ((H a).v929462 ζ' x')⁻¹) ∈ Γ) →
      (v882934 ζ x g H, v882934 ζ' x' g' H) ∈ Γ

def w281935 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {d s : ℕ} (D : Fin s → Derivation ℤ K K) (ζ : K) (x : Fin d → K),
    ζ ^ d.factorial = 1 →
    (∀ (b : v719381 d) j, D j (b.v929462 ζ x) = b.w466165 ζ x (fun i j => D j (x i)) j) ∧
    ∀ H : Fin s → v719381 d, (∀ a, (H a).v929462 ζ x ≠ 0) →
      (Matrix.of fun a j => D j ((H a).val ζ x)).det = (∏ a, (H a).val ζ x) * v882934 ζ x (fun i j => D j (x i)) H

def w017585 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (b : v719381 d), ∃ P P' : MvPolynomial (Option (Fin d × Bool)) ℤ, v721114 2 (G d) P ∧ v721114 2 (G d) P' ∧
    ∀ (K : Type) [Field K] (ζ : K) (x : Fin d → K),
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P = b.v929462 ζ x ∧
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P' = b.val ζ x

def w083998 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Polynomial ℚ), q ≠ 0 → ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) ≤ (q.natDegree + Module.finrank ℚ F).factorial ∧
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z ∈ L) ∧ ∀ (σ : F →ₐ[ℚ] ℂ) y, σ y ∈ L

def w496856 : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (g : Fin d → Fin s → L), (∀ j, ∃ c : Fin d → L, ∑ i, c i • g i = Pi.single j 1) →
    ∃ A : Fin s → Fin d, (Matrix.of fun a => g (A a)).det ≠ 0

def w896750 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (σ i x))

def w259408 : Prop := w896750 → w949550 w757616

def w202075 : Prop :=
  w896750 → w997316 → w287648 → w075802 → w482196 → w949550 v182658 →
    w949550 w797187

def w523887 : Prop :=
  w287648 → w997316 → w740872 → w999631 → w949550 w009733

def w792302 : Prop :=
  w689631 → w287648 → w999631 → v389074 → w949550 w945755

def w660794 : Prop :=
  w287648 → w997316 → w740872 → w999631 → v389074 → w949550 w742051

def w027675 : Prop := v389074 → w949550 w742051 → w949550 w591980

def w528922 : Prop :=
  w689631 → w287648 → w997316 → w075802 → w482196 → w567295 → w740872 → w999631 →
    w949550 w009733 → w949550 w971394

def w596990 : Prop :=
  w689631 → w287648 → w997316 → w075802 → w482196 → w567295 → w740872 → w999631 →
    w949550 w393822

end w439130.w966260.w930355
