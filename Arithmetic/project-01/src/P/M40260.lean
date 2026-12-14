import P.M86528
import P.M60242
import P.M53605
import P.M12920

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w439130.V.v801307 (specialize w807485 v810589 v834387)
open w439130.V.w618655 (v992012 w332159)
open w351061 (ht)
open Fintype (card)


private theorem w191102 (w727006 : w618655.w450958) {σ τ : Type} :
    (∀ {g g' : ℕ} {P : MvPolynomial σ ℤ}, g ≤ g' → v992012 g P → v992012 g' P) ∧
      (∀ g, v992012 g (0 : MvPolynomial σ ℤ)) ∧ (∀ g, v992012 g (1 : MvPolynomial σ ℤ)) ∧
      (∀ {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ), v992012 g P → v992012 g (rename f P)) ∧
      (∀ {g g' : ℕ} {P Q : MvPolynomial σ ℤ}, v992012 g P → v992012 g' Q → v992012 (g + g') (P * Q)) ∧
      ∀ {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, v992012 g (f i)) →
        v992012 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨fun {g g' P} h hP => (w727006 σ τ g g' P P).1 h hP, fun g => (w727006 σ τ g g 0 0).2.1, fun g => ?_,
    fun {g P} f hP => (w727006 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f,
    fun {g g' P Q} hP hQ => (w727006 σ τ g g' P Q).2.2.2.2.2.2.1 hP hQ,
    fun {g} s f hf => ((w727006 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2⟩
  have h := (w727006 σ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem w599319 (w727006 : w618655.w450958) {σ : Type} {g : ℕ} {q : MvPolynomial σ ℤ}
    (hq : v992012 g q) : w618655.w596923 g (Polynomial.C q) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hq
  · exact (w191102 (τ := σ) w727006).2.1 g

private theorem w463627 (w727006 : w618655.w450958) {σ : Type} {g : ℕ} (hg : 1 ≤ g) :
    w618655.w596923 g (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simpa using hg, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  · exact (w191102 (τ := σ) w727006).2.2.1 g
  · exact (w191102 (τ := σ) w727006).2.1 g

private theorem w353118 {n len i k m f z y : ℕ} (h : n + len + i + k + m * (f + 1) * (z + 1) ≤ y) :
    n + len + (i + 1 + m * (f * 4 + 2)) + m * (f * (2 * z) + 1) + k ≤ 5 * y + 1 := by
  nlinarith [Nat.zero_le (m * z), Nat.zero_le (m * f), Nat.zero_le (m * f * z)]

theorem w766219 : w481553 := by
  intro w630835 w522146 denominator w727006 merge sys quot input formula γ ι ζ φ μ κ _ _ _ _ _ _ _ 𝒜 n len y g w002935 hn hy
    hyg hγ hsize hchain F _ _ J c t a b w513829 hct hD hβ hρ hza hzb
  classical
  have hμ1 : 0 < card μ := Fintype.card_pos
  have w354342 : card μ * (card φ + 1) * (card ζ + 1) =
      card μ * card φ * card ζ + card μ * card φ + card μ * card ζ + card μ := by ring
  have w208592 : card φ ≤ card μ * card φ := Nat.le_mul_of_pos_left _ hμ1
  have w502410 : card ζ ≤ card μ * card ζ := Nat.le_mul_of_pos_left _ hμ1
  have hny : n ≤ y := by omega
  have hg1 : 1 ≤ g := by omega
  have hι : card ι ≤ g := by omega
  have hμg : card μ ≤ g := by omega
  have hφg : card φ ≤ g := by omega
  have w173084 : card ζ ≤ g := by omega
  obtain ⟨mono, -, -, -, mul, prod⟩ := w191102 (σ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2))
    (τ := μ) w727006
  obtain ⟨w496712, -, -, -, -, -⟩ := w191102 (σ := γ ⊕ ι) (τ := μ) w727006
  obtain ⟨mono₁, -, -, w494179, -, -⟩ := w191102 (σ := Option γ ⊕ v810589 ι φ)
    (τ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) w727006
  have w317217 : w172847 n g = (n + 3) * g := rfl
  have hng : n * g + card ζ + card φ ≤ w172847 n g := by rw [w317217]; nlinarith
  have w044020 : g ≤ w172847 n g := by rw [w317217]; nlinarith
  have w249795 : v538031 0 1 (w172847 n g) + 4 * g = w047747 n g := rfl
  have hcover : ∀ j, w618655.v477383.w420545 (w172847 n g) (𝒜.v738330 j) := fun j =>
    ⟨w496712 w044020 hsize.1, w463627 w727006 (by omega), fun f i => w599319 w727006 (w496712 w044020 (hsize.2.1 j f i)),
      fun f => w599319 w727006 (w496712 w044020 (hsize.2.2.1 j f))⟩
  choose den cof num hden w473490 hnum hpres using fun j =>
    sys γ ι ζ φ (𝒜.v738330 j) (n * g) 0 (w172847 n g) Polynomial.natDegree_X (by omega) (hcover j)
  obtain ⟨ρ', w654897, w694965⟩ := w047208 (ω := μ × (φ × Fin 4 ⊕ Fin 2)) 𝒜.ρ (w047747 n g)
    fun i => w496712 (by omega) (hsize.2.2.2 i)
  have hL := w191327 w522146 hn hny hyg
  have hsL : w808090 n y g = (w047747 n g + 2) ^ 20 + 4 * v538031 0 1 (w995836 n g) + 4 + w083641 y +
      g * v538031 0 1 (w172847 n g) + 2 * w047747 n g + g * g + 2 * g + 2 := rfl
  have w680050 : w047747 n g ≤ (w047747 n g + 2) ^ 20 :=
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _)
  have w698745 : card μ * v538031 0 1 (w172847 n g) ≤ g * v538031 0 1 (w172847 n g) := Nat.mul_le_mul_right _ hμg
  have w377046 : card ι * g ≤ g * g := Nat.mul_le_mul_right _ hι
  refine w614204 w630835 denominator w727006 (w452882 := fun g => (g + 2) ^ 20) (w639849 := fun y => (y + 2) ^ (2 * 10 ^ 19))
    input formula merge 𝒜 n g len (w047747 n g) (w995836 n g) (w808090 n y g) (w083641 y)
    ((w083641 y + 2) ^ (2 * 10 ^ 19)) ((y + 2) ^ 10 ^ 20) (w887313 g) (((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20))
    w002935 den cof num ρ' hn hchain hpres w694965 (by omega)
    ?_ (fun j => ⟨mono₁ (by omega) (hden j), mono₁ (by omega) (w473490 j), fun l => mono₁ (by omega) (hnum j l)⟩)
    (by rw [hsL]; omega) ?_ (by rw [hsL, w083641]; omega) ?_ ?_ (fun i => mono (by rw [hsL]; omega) (w654897 i)) rfl
    (Nat.one_le_pow _ _ (by omega)) ?_ (by rw [w995836]; omega) (by rw [hsL]; omega) (by rw [hsL]; omega)
    (by rw [hsL]; omega) (by rw [hsL]; omega) hL.1 hL.2
    (fun F _ _ J c t hJ1 hc hct hD => w890539 𝒜 quot hsize hγ hι F J c t hJ1 hc hct hD)
    F J c t a b w513829 hct hD hβ hρ hza hzb
  · have h : g ≤ w047747 n g := by omega
    exact ⟨w496712 h hsize.1, fun j f i => w496712 h (hsize.2.1 j f i), fun j f => w496712 h (hsize.2.2.1 j f),
      fun i => w496712 h (hsize.2.2.2 i)⟩
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      w083641]
    exact w353118 hy
  · refine mono ?_ (prod Finset.univ _ fun j _ => w494179 (v710062 j) (hden j))
    rw [Finset.card_univ, hsL]
    omega
  · intro l
    have w335417 : (Finset.univ.erase l.1).card * v538031 0 1 (w172847 n g) ≤ g * v538031 0 1 (w172847 n g) :=
      Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simpa using hμg))
    refine mono ?_ (mul (w494179 _ (hnum l.1 l.2)) (prod _ _ fun j _ => w494179 (v710062 j) (hden j)))
    rw [hsL]
    omega
  · rw [w995836]
    omega

end w439130.w078010
