module
public import P.M51620
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

noncomputable section

namespace w387988

open NumberField Height IsDedekindDomain Real Module w351061 w552837

namespace w218170

section w647378

variable {F : Type} [Field F] [NumberField F]

def w514986 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v, v ∉ S → v.valuation F x = 1

def w031990 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w769815 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) :
    Set (Fin n → F) :=
  {x | (∀ i, w514986 S (x i)) ∧ ∑ i, a i * x i = 1 ∧ w511631 fun i => a i * x i}

open scoped Classical in
def w741050 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (t : Fin n → F) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  S.filter fun v => ∃ i, v.valuation F (t i) ≠ 1

def w516728 {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F))) (a : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ S ∧ ∃ i, v.valuation F (a i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w809017 {n : ℕ} (w421579 : Finset (HeightOneSpectrum (𝓞 F))) (V κ : ℝ) :
    Set (Fin n → F) :=
  {t | (∀ i, w514986 w421579 (t i)) ∧ ∑ i, t i = 1 ∧ V ≤ w712361 t ∧ w712361 t ≤ κ * V}

end w647378

def w768617 {K : Type} [Field K] {n : ℕ} (T : Set (Fin n → K)) (B : ℕ) : Prop :=
  ∃ γ : Fin B → Fin n → K, (∀ j, γ j ≠ 0) ∧ ∀ t ∈ T, ∃ j, ∑ i, γ j i * t i = 0

def w952197 (m : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).image
    fun p => (⟨p.1, p.2⟩ : GaussianInt)).filter fun z => z.norm = m

def w254056 {ι R : Type} [AddCommMonoid R] (x : ι → R) (b : Finset ι) : Prop :=
  b.Nonempty ∧ ∑ i ∈ b, x i = 0 ∧ ∀ c ⊂ b, c.Nonempty → ∑ i ∈ c, x i ≠ 0

def w664138 {R : Type} [AddCommGroup R] {r : ℕ} (x : Fin r → R) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧ ∀ i, x (σ i) = -x i

open scoped Classical in
def w355655 (l m : ℕ) : Finset (Fin (2 * l) → GaussianInt) :=
  (Fintype.piFinset fun _ => w952197 m).filter fun x => ∑ j, x j = 0 ∧ ¬ w664138 x

def w885613 (m : ℕ) : ℕ := (m.primeFactors.filter fun p => p % 4 = 1).card

open scoped Classical in
def w548933 (k m : ℕ) (z : GaussianInt) : Finset (Fin (k + 1) → GaussianInt) :=
  (Fintype.piFinset fun _ => w952197 m).filter fun x => x 0 = z ∧ w254056 x .univ

open scoped Classical in
def w857644 {r : ℕ} (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ) :
    Finset (Fin r → GaussianInt) :=
  (Fintype.piFinset fun _ => w952197 m).filter fun x => ∀ b ∈ P.parts, w254056 x b

def w937925 (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ) : Prop :=
  ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))),
    (w769815 S a).Finite ∧ ((w769815 S a).ncard : ℝ) ≤ C * (1 + η) ^ S.card

end w218170

open w218170

def w289390 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ∀ η > (0 : ℝ), ∃ C : ℝ, w937925 F n η C

def w023571 : Prop :=
  ∀ (l : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ m : ℕ,
    ((w355655 l m).card : ℝ) ≤ C * ((w952197 m).card : ℝ) ^ ((l : ℝ) - 2 + e)

def w372262 : Prop := w477406 → w289390

def w564328 : Prop := w477406 → w023571

namespace w218170

def w754184 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (κ : ℝ), ∃ B : ℕ,
    ∀ (V : ℝ) (w421579 : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ V → w031990 w421579 ≤ κ * V →
      w768617 (w809017 (n := n) w421579 V κ) B

def w887141 : Prop := w477406 → w754184

def w668288 : Prop :=
  ∀ β > (0 : ℝ), ∀ (ι α : Type) (S : Finset ι) (ω : ι → ℝ), (∀ i ∈ S, 0 < ω i) →
    ∀ T : α → Finset ι, (∀ x, T x ⊆ S) →
      ∃ (m : ℕ) (w501155 : α → Fin m) (V : Fin m → ℝ) (U : Fin m → Finset ι),
        m ≤ 1 + S.card ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * S.card⌋₊ + 1), S.card.choose j ∧
        ∀ j, 0 ≤ V j ∧ ∑ i ∈ U j, ω i ≤ (2 + 1 / β) * V j ∧
          ∀ x, w501155 x = j → V j ≤ ∑ i ∈ T x, ω i ∧ T x ⊆ U j

def w063396 : Prop :=
  ∀ η > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C : ℝ, ∀ s : ℕ,
    ((1 + s ^ 2 * ∑ j ∈ Finset.range (⌊2 * β * s⌋₊ + 1), s.choose j : ℕ) : ℝ) ≤ C * (1 + η) ^ s

def w874819 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (t : Fin n → F), (∀ i, t i ≠ 0) →
    w275513 t ≤ 2 * n * w712361 t

def w875912 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (a x : Fin n → F)
    (S : Finset (HeightOneSpectrum (𝓞 F))), (∀ i, a i ≠ 0) → (∀ i, w514986 S (x i)) →
      w275513 (fun i => a i * x i) =
        w516728 S a + w031990 (w741050 S fun i => a i * x i)

def w352242 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | w712361 t ≤ H}.Finite

def w345800 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 2 ≤ n → ∀ β > (0 : ℝ), ∃ B : ℕ,
    ∀ (a : Fin n → F) (S U : Finset (HeightOneSpectrum (𝓞 F))) (V : ℝ), 0 ≤ V →
      w031990 U ≤ (2 + 1 / β) * V →
      w768617 {x | x ∈ w769815 S a ∧
        V ≤ w031990 (w741050 S fun i => a i * x i) ∧
        w741050 S (fun i => a i * x i) ⊆ U} B

def w353151 : Prop :=
  w049073 → w754184 → w874819 → w875912 → w352242 → w345800

def w412016 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (η C : ℝ), 0 < η →
    (∀ k < n, w937925 F k η C) →
    ∀ (a : Fin n → F) (S : Finset (HeightOneSpectrum (𝓞 F))) (γ : Fin n → F), γ ≠ 0 →
      {x | x ∈ w769815 S a ∧ ∑ i, γ i * x i = 0}.Finite ∧
        (({x | x ∈ w769815 S a ∧ ∑ i, γ i * x i = 0}.ncard : ℕ) : ℝ) ≤
          2 ^ n * n * C ^ 2 * (1 + η) ^ (2 * S.card)

def w099819 : Prop :=
  w345800 → w668288 → w063396 → w412016 → w289390

def w860094 : Prop :=
  ∀ (R : Type) [AddCommGroup R] (r : ℕ) (x : Fin r → R), ∑ i, x i = 0 →
    ∃ P : Finpartition (Finset.univ : Finset (Fin r)), ∀ b ∈ P.parts, w254056 x b

def w935651 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (ι : Type) (b : Finset ι) (x : ι → GaussianInt),
    (∀ i ∈ b, (x i).norm = m) → Odd b.card → ∑ i ∈ b, x i ≠ 0

def w161790 : Prop :=
  ∀ (m : ℕ) (ι : Type) (b : Finset ι) (x : ι → GaussianInt), (∀ i ∈ b, (x i).norm = m) →
    b.card = 4 → ¬ w254056 x b

def w862109 : Prop :=
  ∀ m : ℕ, 0 < m → (w952197 m).Nonempty → 2 ^ w885613 m ≤ (w952197 m).card

def w802792 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : GaussianInt →+* K) (m : ℕ), 0 < m →
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S.card ≤ finrank ℚ K * w885613 m ∧
      ∀ z ∈ w952197 m, ∀ w ∈ w952197 m, w514986 S (φ z / φ w)

def w420967 : Prop :=
  ∀ (k : ℕ) (e : ℝ), 0 < e → ∃ C : ℝ, ∀ (m : ℕ) (z : GaussianInt),
    ((w548933 k m z).card : ℝ) ≤ C * ((w952197 m).card : ℝ) ^ e

def w094492 : Prop := w289390 → w862109 → w802792 → w420967

def w207940 : Prop :=
  ∀ (r : ℕ) (e : ℝ), 0 < r → 0 < e → ∃ C : ℝ,
    ∀ (P : Finpartition (Finset.univ : Finset (Fin r))) (m : ℕ),
      ((w857644 P m).card : ℝ) ≤ C * ((w952197 m).card : ℝ) ^ ((P.parts.card : ℝ) + e)

def w455235 : Prop := w420967 → w207940

def w499738 : Prop :=
  w860094 → w935651 → w161790 → w207940 →
    w023571

end w218170

end w387988
