import P.M48514

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal

def w693082 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), w072862 F v →
  (∀ (ι : Type) (f : ι → M), (∀ i, f i ≠ 0) → Function.Injective (fun i => v (f i)) → LinearIndependent F f) ∧
    ∀ z, z ≠ 0 → IsAlgebraic F z → v z = 1

def v406768 : Prop := ∀ (M σ : Type) [Field M] (v : Valuation M ℝ≥0) (q : σ → ℝ≥0), (∀ i, q i ≠ 0) →
  ∃ w : Valuation (MvPolynomial σ M) ℝ≥0, ∀ P, w P = P.support.sup fun α => v (P.coeff α) * α.prod fun i n => q i ^ n

def w358346 : Prop := ∀ (F M σ : Type) [Field F] [Field M] [Algebra F M] (x : σ → M) (q : σ → ℝ≥0),
  AlgebraicIndependent F x → (∀ i, q i ≠ 0) → ∃ v, w072862 F v ∧ ∀ i, v (x i) = q i

def v818032 : Prop := ∀ (M : Type) [Field M] (A B : Finset M), ∃ S, A ⊆ S ∧ B ⊆ S ∧ v510590 id S = v510590 id A + v510590 id B

def v441415 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (A B : Finset M), w898903 F A →
  ∃ c : ℕ, c • v510590 id A - v510590 id B ∈ w618655 F

def w646630 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (η : Finset M → ℝ), w705495 F η →
  (∀ A B S, v510590 id S = v510590 id A + v510590 id B → η S = η A + η B) ∧ ∀ A B, v510590 id B - v510590 id A ∈ w618655 F → η A ≤ η B

def w777685 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E),
  AlgebraicIndependent M w → ∀ φ (r : ℕ) (f : Fin r → M) (c : Fin r → MvPolynomial (Option ι) F),
    (∀ l, f l ∈ w950745 F φ) → ∑ l, MvPolynomial.aeval
      (fun o : Option ι => o.elim (∑ i ∈ s, w i * algebraMap M E (a i)) w) (c l) * algebraMap M E (f l) = 0 →
      ∃ Q : MvPolynomial (Option ι) M, (∀ α, Q.coeff α ∈ w950745 F (φ - v510590 a s)) ∧
        ∑ l, MvPolynomial.map (algebraMap F M) (c l) * .C (f l) = (.X none - ∑ i ∈ s, .X (some i) * .C (a i)) * Q

def v155653 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι) (w : ι → E) (y : E),
  y = ∑ i ∈ s, w i * algebraMap M E (a i) → AlgebraicIndependent M w →
  AlgebraicIndependent F (fun o : Option ι => o.elim y w) → ∀ φ d e, w964388 F (w950745 F (φ - v510590 a s)) d →
    w964388 (adjoin F (insert y (range w))) (algebraMap M E '' w950745 F φ) e → w964388 F (w950745 F φ) (d + e)

def w585997 (m : ℕ) : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s : Finset ι)
  (W : Fin m × ι → E), AlgebraicIndependent M W → w870640 F (v749107 W a fun _ => s) → ∀ n : ℕ,
    w964388 F (w950745 F (n • v510590 a s)) (v957260 F (v749107 W a fun _ => s) * (n + m).choose m)

def w944366 (m : ℕ) : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (a : ι → M) (s₀ s : Finset ι)
  (W : Fin (m + 1) × ι → E), AlgebraicIndependent M W → w870640 F (v749107 W a (Fin.cons s₀ fun _ => s)) →
    ∀ (n : ℕ) φ d, φ ≤ n • v510590 a s → w964388 F (w950745 F (φ - v510590 a s₀)) d →
      w964388 F (w950745 F φ) (d + v957260 F (v749107 W a (Fin.cons s₀ fun _ => s)) * (n + m).choose m)

def w849650 : Prop := ∀ m, w585997 m → w944366 m

def w348177 : Prop := w585997 0 ∧ ∀ m, w944366 m → w585997 (m + 1)

def Lift : Prop := ∀ (M σ : Type) [Field M], (∃ (E : Type) (_ : Field E) (_ : Algebra M E) (W : σ → E), v893965 M W) ∧
  ∀ (E : Type) [Field E] [Algebra M E] (W W' : σ → E), v893965 M W → v893965 M W' → ∃ τ : E ≃ₐ[M] E, ∀ p, τ (W p) = W' p

def w727860 : Prop := ∀ (F M σ τ : Type) [Field F] [Field M] [Algebra F M] [Fintype σ] [Fintype τ] (z : σ → M)
  (y : τ → M), AlgebraicIndependent F z → (∀ i, IsAlgebraic (adjoin F (range y)) (z i)) →
    Fintype.card σ ≤ Fintype.card τ

def w196431 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M],
  ((⊤ : IntermediateField F M).FG → ∃ (m : ℕ) (x : Fin m → M), w870640 F x) ∧
    ∀ (m : ℕ) (x y : Fin m → M), w870640 F x → AlgebraicIndependent F y → w870640 F y

def w637327 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (σ τ : Type) (x : σ → M) (W : τ → E), w870640 F x → v893965 M W →
  w870640 (adjoin F (range W)) fun i => algebraMap M E (x i)

def v981940 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (j : Fin m), v893965 M W → IsAlgebraic (adjoin F (v749107 W a A '' {.inr j}ᶜ)) (v749107 W a A (.inr j)) →
    ∀ i ∈ A j, IsAlgebraic (adjoin F (v749107 W a A '' {.inr j}ᶜ)) (algebraMap M E (a i))

def v810589 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), w870640 F x → v893965 M W → (∀ j, w898903 F (A j)) →
    AlgebraicIndependent (adjoin F (range W)) fun j => v749107 W id A (.inr j)

def Indep : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (x : Fin m → M) (W : Fin m × M → E)
  (A : Fin m → Finset M), w870640 F x → v893965 M W → (∀ j, w898903 F (A j)) → w870640 F (v749107 W id A)

def v652425 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (ι : Type) (m : ℕ) (W : Fin m × ι → E) (a : ι → M)
  (A : Fin m → Finset ι) (σ : Equiv.Perm (Fin m)), v893965 M W → v957260 F (v749107 W a (A ∘ σ)) = v957260 F (v749107 W a A)

def w333016 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (N : IntermediateField F E),
  (∀ S : Set E, S ⊆ N → adjoin M S = ⊤ → FiniteDimensional N E → v753664 N (range (algebraMap M E)) (finrank N E)) ∧
    ∀ (S : Set M) (d : ℕ), v753664 N (Submodule.span N (algebraMap M E '' S) : Set E) d → v753664 F S d

def w678096 : Prop := ∀ m n : ℕ, ∃ α : Fin ((n + m).choose m) → Fin m →₀ ℕ, Function.Injective α ∧ ∀ i, ∑ j, α i j ≤ n

def w135607 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (m : ℕ) (W : Fin m × M → E) (A : Finset M), v893965 M W →
  w898903 F A → w870640 F (v749107 W id fun _ => A) → ∃ c : ℕ, ∀ n : ℕ,
    v753664 F (w950745 F ((n + c) • v510590 id A)) (v957260 F (v749107 W id fun _ => A) * (n + m).choose m)

def w206673 : Prop := ∀ (F E ι : Type) [Field F] [Field E] [Algebra F E] (a w : ι → E) (s : Finset ι)
  (v : Valuation E ℝ≥0), AlgebraicIndependent F w → (∀ i j, Transcendental F (a i) → IsAlgebraic F⟮a i⟯ (a j)) →
    w072862 (adjoin F (range w)) v → 1 ⊔ v (∑ i ∈ s, w i * a i) = size (fun i => v (a i)) s

def v580141 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (S : Set E) (z : Fin r → E),
  w870640 F x → AlgebraicIndependent (adjoin F S) z → (∀ j, z j ∈ adjoin M S) → ∀ u u' : M,
    Transcendental (adjoin F (S ∪ range z)) (algebraMap M E u) →
      IsAlgebraic (adjoin F (S ∪ range z))⟮algebraMap M E u⟯ (algebraMap M E u')

def w515102 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => ∀ (r : ℕ) (x : Fin (r + 1) → M) (W : Fin (r + 1) × M → E)
  (A : Fin (r + 1) → Finset M) (v : Valuation E ℝ≥0), w870640 F x → AlgebraicIndependent F (v749107 W id A) →
    w072862 (adjoin F (v749107 W id A '' {.inr 0}ᶜ)) v →
      1 ⊔ v (v749107 W id A (.inr 0)) = size (fun a => v (algebraMap M E a)) (A 0)

def w498513 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t → ∀ (N : v752461 L t),
  ∀ y ∈ N.1, Transcendental L y → finrank L⟮t⟯ N.1 * v463997 (fun b : w267866 L t => Real.log (1 ⊔ b.1 y : ℝ≥0)) =
    L⟮y⟯.relfinrank (N.1.restrictScalars L)

def w861387 : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosed Ω]
  (A B : IntermediateField F Ω), A ≤ B → Algebra.IsAlgebraic A Ω →
    A.relfinrank B = B.fixingSubgroup.relIndex A.fixingSubgroup

def w973171 : Prop := ∀ (G Γ : Type) [Group G] [Group Γ] (ρ : G →* Γ) (H S : Subgroup G), H ≤ S → S.map ρ = ⊤ →
  H.relIndex S = (H.map ρ).index * (H ⊓ ρ.ker).relIndex (S ⊓ ρ.ker)

def w446596 : Prop := w332009 fun F L Ω _ _ _ _ _ _ _ => IsAlgClosed Ω → ∀ y : Ω, Transcendental L y →
  Algebra.IsAlgebraic L⟮y⟯ Ω → ∀ σ : L ≃ₐ[F] L, ∃ τ : Ω ≃ₐ[F] Ω, τ y = y ∧
    ∀ l, τ (algebraMap L Ω l) = algebraMap L Ω (σ l)

def v185394 : Prop := w332009 fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∃ c : ℕ, ∀ y : E, Transcendental F y → Algebra.IsAlgebraic F⟮y⟯ E → finrank F⟮y⟯ E =
    c * (algebraicClosure F Ω)⟮algebraMap E Ω y⟯.relfinrank (adjoin (algebraicClosure F Ω) (range (algebraMap E Ω)))

def w346737 : Prop := w332009 fun F E Ω _ _ _ _ _ _ _ => CharZero F → IsAlgClosed Ω → Algebra.IsAlgebraic E Ω →
  ∀ t : E, Transcendental F t → FiniteDimensional F⟮t⟯ E → v696127 (algebraicClosure F Ω) (algebraMap E Ω t) ∧
    ∀ y : E, Transcendental F y → FiniteDimensional F⟮y⟯ E → (finrank F⟮y⟯ E : ℝ) = finrank F⟮t⟯ E *
      v463997 fun b : w267866 (algebraicClosure F Ω) (algebraMap E Ω t) => Real.log (1 ⊔ b.1 (algebraMap E Ω y) : ℝ≥0)

def w721538 : Prop := w332009 fun F M E _ _ _ _ _ _ _ => CharZero F → ∀ (r : ℕ) (x : Fin (r + 1) → M)
  (W : Fin (r + 1) × M → E) (A : Fin r → Finset M), w870640 F x → v893965 M W → (∀ j, w898903 F (A j)) →
    ∃ (η : Finset M → ℝ) (γ : ℝ), w705495 F η ∧ 0 < γ ∧ ∀ B, w898903 F B → (v957260 F (v749107 W id (Fin.cons B A)) : ℝ) = γ * η B

def v622112 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] (r : ℕ) (x : Fin (r + 1) → M),
  w870640 F x → ∃ I : (Fin (r + 1) → Finset M) → ℕ, w647463 F I

end w439130.w034418.v610620
