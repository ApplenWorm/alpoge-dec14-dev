import P.M20165

noncomputable section
namespace w439130.w057554
open Classical w439130.w469703 Polynomial IntermediateField Module

section w771794
variable (k K : Type) [Field k] [Field K] [Algebra k K]
def w030724 : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x
def w097822 : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}
def w236986 : ℕ := finrank k (w097822 k K)
def v566686 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}
variable {k K}
def v645675 (f : k[X]) (t y : K) : Prop :=
  Transcendental k t ∧ k⟮t, y⟯ = ⊤ ∧ y ^ 2 = aeval t f ∧ finrank k⟮t⟯ K = 2
def w092545 : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], w030724 F K → w236986 F K = g → (v566686 F K).encard ≤ B
def w113691 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → v645675 f t y → w236986 k K = (f.natDegree - 1) / 2
def v209832 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + w236986 k K = n * finrank k⟮t⟯ K + 1
def w807813 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, MvPolynomial.eval x F = 0 → MvPolynomial.eval x G = 0
end w771794

def w721538 (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (c : Fin 4 → k) (S : Set (Fin 4 → k)), 4 < N → (∀ i, c i ≠ 0) →
    S.Infinite → (∀ s ∈ S, s 0 = 1 ∧ ∑ i, c i * s i ^ N = 0) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), w030724 k L ∧ Q k L ∧ a 0 = 1 ∧
      ∑ i, algebraMap k L (c i) * a i ^ N = 0 ∧
      {s ∈ S | ∃ O ∈ v566686 k L, ∀ i, O.valuation (a i - algebraMap k L (s i)) < 1}.Infinite
def w583915 (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := (∃ t : L, k⟮t⟯ = ⊤) ∨
  ∃ (f : k[X]) (t y : L), Squarefree f ∧ f.natDegree = 3 ∧ v645675 f t y
def w040873 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], w030724 k L →
  w236986 k L ≤ 1 → (v566686 k L).Nonempty → w583915 k L
def w675827 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], w030724 k L →
  ∀ g : L, g ≠ 0 → {O ∈ v566686 k L | O.valuation g ≠ 1}.Finite

def Over (P : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F] (D), P p F D

def v088177 : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, v961944 z c η Φ → ∃ H : v930451 D z c, H.w077896 η
def w818099 : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, v961944 z c η Φ → ∀ H : v930451 D z c, H.w077896 η → w440473 z c η
def v651840 : Prop := Over fun p _ F _ _ D => ∀ l z c η Φ, w396384 p l → v961944 z c η Φ → ∀ H : v930451 D z c, H.w077896 η →
  ∀ a ρ, w668408 c a ρ → ∃ δ : F → F, v090508 p (H.v a ρ) δ ∧ δ (z - algebraMap _ F a) = 0 ∧
    ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t)
def w874488 : Prop := Over fun p _ _ _ _ D => ∀ l z c η Φ, w396384 p l → v961944 z c η Φ → D z ≠ 0 →
  ∃ H : w289150 l D z c, H.tov930451.w077896 η ∧ w440473 z c η
def w265654 : Prop := Over fun p _ F _ _ D => ∀ l z c (H : w289150 l D z c) (b : Bool), (b = false → c ≠ 0) →
  ∃ w, H.Germ b w ∧ v090508 p w (H.δ 0) ∧ (∀ g, ∃ t : PadicAlgCl p, w553964 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1
def v903803 : Prop := Over fun p _ F _ _ D => ∀ z η Φ (w : Valuation F Γ) δ δ', v961944 z (0 : PadicAlgCl p) η Φ →
  w440473 z (0 : PadicAlgCl p) η → D z ≠ 0 → (∀ g, w875373 (w g) = 0) → (∀ t : PadicAlgCl p, w553964 (w (algebraMap _ F t)) = Real.log ‖t‖) →
  (∀ P : (PadicAlgCl p)[X], w (aeval z P) = P.support.sup fun n => w (algebraMap _ F (P.coeff n))) →
  (∀ g ∈ v807956 z (0 : PadicAlgCl p) η, w g ≤ 1) → v090508 p w δ → v090508 p w δ' →
  (∀ t : PadicAlgCl p, δ (algebraMap _ F t) = δ' (algebraMap _ F t)) →
  ∃ φ : F, ∀ g, w (δ' g - δ g - φ * D g) ≤ w p * w g
def w209990 : Prop := Over fun _ _ _ _ _ D => ∀ α x y, w624042 D α x y → α ^ 3 ≠ 27 → v078632 D
def w767388 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, w396384 p l → w624042 D α x y → ‖α‖ ≤ 1 → ‖α ^ 3 - 27‖ = 1 →
  Nonempty (v420879 l D)
def w674752 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, w396384 p l → w624042 D α x y → 1 < ‖α‖ → Nonempty (v420879 l D)
def v976633 (p : ℕ) {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (w982453 : (F → F) → Set F), base.Finite → (∀ δ, (w982453 δ).Finite) →
    ∃ C : Complex p K F D base w982453, Nonempty (Core C)
def v288449 : Prop := Over fun p _ _ _ _ D => ∀ l, v078632 D → v420879 l D → v976633 p D
def w974817 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : PadicAlgCl p), p ≠ 3 →
  ∃ α, w733139 α ∧ j * (α ^ 3 - 27) = α ^ 3 * (α ^ 3 - 24) ^ 3
def v113175 (Q : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (e : k →+* PadicAlgCl p)
    (f : k[X]) (t y : L), p ≠ 3 → Squarefree f → f.natDegree = 3 → v645675 f t y →
    ∃ (F : Type) (_ : Field F) (_ : Algebra (PadicAlgCl p) F) (D : Derivation (PadicAlgCl p) F F) (j : L →+* F)
      (κ : PadicAlgCl p) (E : Derivation k L L), Q p F D ∧ (∀ c, j (algebraMap k L c) = algebraMap _ F (e c)) ∧
      κ ≠ 0 ∧ (∀ g, D (j g) = algebraMap _ F κ * j (E g)) ∧
      ∀ O ∈ v566686 k L, ∃ u, w877358 (PadicAlgCl p) u ∧ ∀ g, u (j g) ≤ 1 ↔ g ∈ O
def v827334 : Prop := v113175 fun _ _ _ _ _ D => ∃ α x y, w733139 α ∧ w624042 D α x y
def v718277 : Prop := v113175 fun p _ _ _ _ D => v078632 D ∧ v976633 p D
def w569116 : Prop := w721538 w583915

def w801586 : Prop := v088177 → w818099 → v651840 → w874488
def w873087 : Prop := w874488 → w265654 → v903803 → w209990 → w767388
def w737011 : Prop := w874488 → w265654 → v903803 → w209990 → w674752
def w377635 : Prop := w974817 → v827334
def w576738 : Prop := w553869 → v827334 → w209990 → w767388 → w674752 → v288449 → v718277
def w746519 : Prop := v209832 → w113691 → w040873
def w246506 : Prop := w807813 → w721538 fun _ _ _ _ _ => True
def w496935 : Prop := (w721538 fun _ _ _ _ _ => True) → w092545 → w040873 → w569116

theorem w872379 (h0 : w553869) (h1 : v088177) (h2 : w818099) (h3 : v651840) (h4 : w801586) (h5 : w265654) (w911673 : v903803)
    (h7 : w209990) (w376869 : w873087) (w004267 : w737011) (w754179 : v288449) (w206190 : w974817) (h12 : w377635) (h13 : w576738) : v718277 :=
  h13 h0 (h12 w206190) h7 (w376869 (h4 h1 h2 h3) h5 w911673 h7) (w004267 (h4 h1 h2 h3) h5 w911673 h7) w754179

theorem w548202 (w674330 : w807813) (w399631 : w092545) (w514551 : v209832) (w532452 : w113691) (h1 : w746519) (h2 : w246506)
    (h3 : w496935) : w569116 := h3 (h2 w674330) w399631 (h1 w514551 w532452)

end w439130.w057554
