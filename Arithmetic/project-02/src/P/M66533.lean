import P.M02877
import P.M28064
import P.M56533

noncomputable section

open MvPolynomial NumberField IsLocalRing w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w494574
open Cone w541206

abbrev v296206.v407544 {R : Type} [CommRing R] {g n : ℕ} (M : v296206 R g n) : Prop := M.w184541 fun _ : Unit => 1

def w980936 : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g a : ℕ) (D : w569116 O g) (p : ℕ → K) (y : O⸨X⸩), D.v225906 → w884527 (D.map (algebraMap O K)) p →
  0 < a → y ∈ D.ring → w371391 a y → v080867 p (y.map (algebraMap O K)) ∈ (algebraMap O K).range →
    ∃ p₀, w884527 D p₀ ∧ algebraMap O K ∘ p₀ = p

def v849713 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : w569116 R g) (p : ℕ → R), 0 < g → C.v225906 →
  (w884527 C p ↔ p 0 = 1 ∧ (∀ j ∈ C.w658876, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = v080867 p (C.f a * C.f b)) ∧
  ∀ (C₀ : w569116 R g) μ Φ p', C₀.v225906 → C₀.v463352 C μ Φ → (∀ j ∈ C.w658876, p j = 0 ∧ p' j = 0) →
    (∀ l ≤ 4 * g + 1, v080867 p (Φ (C₀.f l)) = v080867 p' (Φ (C₀.f l))) → ∀ j ≤ 4 * g + 1, p j = p' j

def w112589 : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (M : v296206 R g n), 0 < g → M.v225906 → M.v463352 M 1 AlgEquiv.refl ∧
  (∀ μ : Rˣ, ∃ M' Φ, M'.v225906 ∧ M.w644832 μ M' ∧ M.v463352 M' μ Φ ∧ ∀ S, M.w232148 S → M'.w232148 S) ∧
  (∀ μ M' M'', M.w644832 μ M' → M.w644832 μ M'' → M' = M'') ∧
  (∀ D μ Φ, D.v225906 → M.v463352 D μ Φ → D.v463352 M μ⁻¹ Φ.symm ∧ (M.v407544 → D.v407544) ∧ (M.w839332 → D.w839332) ∧
    ∀ D' ν Ψ, D'.v225906 → D.v463352 D' ν Ψ → M.v463352 D' (μ * ν) (Φ.trans Ψ)) ∧
  (∀ μ M' D D' S b, M.w644832 μ M' → D.w644832 μ D' → M.w869807 S b D → ∃ b', M'.w869807 S b' D') ∧
  (IsUnit (small g : R) → ∀ S b C', M.tow569116.w869807 S b C' → ∃! p, M.w869807 S b ⟨C', p⟩) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (M.map ρ).v225906 ∧ (∀ S b D, M.w869807 S b D → (M.map ρ).w869807 S (ρ ∘ b) (D.map ρ)) ∧
    ∀ D μ Φ, D.v225906 → M.v463352 D μ Φ → ∃ Φ', (M.map ρ).v463352 (D.map ρ) (Units.map (ρ : R →* R') μ) Φ'

def w421479 : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] (g n : ℕ) (M : v296206 K g n) (M' : ι → v296206 K g n) (D : v296206 O g n) (μ : Kˣ)
  (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g → IsUnit (small g : O) → M.v225906 → M.w220208 M' → D.v225906 →
  M.v463352 (D.map (algebraMap O K)) μ Φ → ∃ (a : ι) (D' : v296206 O g n) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.v225906 ∧
    (M' a).w644832 μ (D'.map (algebraMap O K)) ∧ D.v463352 D' 1 Ψ

def w860264 : Prop := w910764 fun g {N} S co => ∃ E : Fin (w531275 g) → MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ,
  (∀ i, v992012 (w531275 g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (C : w569116 L g) (v : Fin (4 * g + 2) → L),
    C.w232148 S → ((∀ i, aeval (Sum.elim (C.v812463 co) v) (E i) = 0) ↔ ∃ p, w884527 C p ∧ ∀ j, p j.1 = v j)

def v518328 : Prop := w910764 fun g {N} S co => ∃ (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin N ⊕ Fin (2 * g)) ℤ),
  small g ^ e ≤ 2 ^ w531275 g ∧ (∀ l j, v992012 (w531275 g) (T l j)) ∧ ∀ (L R : Type) [Field L] [CharZero L] [CommRing R]
    (ρ : L →+* R) (C : w569116 L g) (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), C.w232148 S → w575226 1 Φ →
    Φ ((C.map ρ).v688623 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ l ≤ 4 * g + 1, ∀ j,
      aeval (Sum.elim (ρ ∘ C.v812463 co) b) (T l j) = small g ^ e * (Φ ((C.map ρ).f l)).coeff (-(j : ℤ))

def w090209 (g n : ℕ) : ℕ := ex^[3] (w531275 (g + n))

def w926301 (P : ∀ (g n : ℕ) {N : ℕ}, Finset ℕ → (Fin N → v185394 n) → Prop) : Prop :=
  ∀ (g n N : ℕ) (S : Finset ℕ) (co : Fin N → v185394 n), 0 < g → w147810 g S → Function.Injective co →
    Set.range co = w740608 g n → P g n S co

def w712440 : Prop := w926301 fun g n {N} S co => ∃ E : Fin (w090209 g n) → MvPolynomial (Fin N) ℤ,
  (∀ i, v992012 (w090209 g n) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ M : v296206 L g n, M.w232148 S ∧ M.v493246 ∘ co = x

def w301495 : Prop := w926301 fun g n {N} S co => ∃ δ : Fin (w090209 g n) → MvPolynomial (Fin N) ℤ,
  (∀ l, v992012 (w090209 g n) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : v296206 R g n), IsUnit (small g : R) → D.v225906 →
    D.v645707 → D.w658876 = S → D.w184541 fun l => aeval (D.v493246 ∘ co) (δ l)

def w480153 : Prop := w926301 fun g n {N} S₀ co => ∀ S, w147810 g S →
  ∃ P : Fin (w090209 g n) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, v992012 (w090209 g n) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : v296206 L g n), M.w232148 S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (M.map ρ).w869807 S b D ∧ D.v493246 ∘ co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

def v193216 : Prop := ∀ g n S₀ Q co cell, 0 < g → w012522 g n S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ M : v296206 L g n, M.w232148 S₀ → (Q.w884527 (M.v493246 ∘ co) ↔ M.v407544) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, M.v493246 (co p) ∈ S) →
      ∃ M₀ : v296206 S g n, M₀.w232148 S₀ ∧ M₀.map S.subtype = M) ∧
    (Q.v149832 (M.v493246 ∘ co) → ∃ (r : ℕ) (M' : Fin r → v296206 L g n), M.w220208 M')) ∧
  (∀ M M' : v296206 L g n, M.v225906 → M'.v225906 → M.v645707 → M'.v645707 → M.w658876 = M'.w658876 →
    M.v493246 ∘ co = M'.v493246 ∘ co → M = M') ∧
  ∀ (O : ValuationSubring L) (D : v296206 L g n) S, IsUnit (small g : O) → D.v225906 → D.v645707 → D.w658876 = cell S →
    (∀ p, D.v493246 (co p) ∈ O) → ∃ D₀ : v296206 O g n, D₀.v225906 ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (aeval (D.v493246 ∘ co) (Q.δ S l)) = 1) ↔ D₀.v407544)

def w750110 : Prop := w717738 System.v602443

def w967867 {F : Type} [Field F] [NumberField F] {g n : ℕ} (M : v296206 F g n) (w : FinitePlace F) : Prop :=
  ∃ (O : Subring F) (D : v296206 O g n) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.v225906 ∧ D.v407544 ∧
    M.v463352 (D.map O.subtype) μ Ψ

def w362555 : Prop := ∀ g n S₀ Q co cell, 0 < g → w012522 g n S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (M : v296206 F g n) (S : Set (FinitePlace F)), M.w232148 S₀ → (∀ w ∉ S, w967867 M w) → Q.w085875 (M.v493246 ∘ co) S

def w368536 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F),
  0 < g → w742906 g A → Function.Injective χ → ∃ M : v296206 F g n, M.w232148 M.w658876 ∧ M.v407544 ∧
    (∀ w : FinitePlace F, w188439 g χ w.1 → w967867 M w) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (D : v296206 E g n) Ψ (μ : E) (v : AbsoluteValue E ℝ), D.v225906 →
      (M.map (algebraMap F E)).v463352 D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, w405005 g χ v ι μ

structure w900437 : Prop where
  w727006 : v602443
  w454279 : w345582
  w903181 : v746865.w920195
  cells : v476208.v174840
  w013419 : w498032
  norm : w876302
  w236842 : w899759
  w482450 : w941872
  root : w848910
  point : w671680
  discr : w845378
  form : w893322
  maximal : v150027
  scale : w541206.w110070
  w595605 : v761457
  bounded : w736846

def w283650 : Prop := w953830 ∧ w112589 ∧ w234946 ∧ v193216 ∧ v636811 ∧ w750110 ∧ w746099 ∧
  w409829 ∧ w692568 ∧ w464628

end w439130.w705092.w494574
