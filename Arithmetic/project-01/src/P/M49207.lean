import P.M67198

open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

def w155948 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2

def w947289 {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F

def w664280 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), w947289 x ε I ∧ w947289 x ε I'

def w095931 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → w942821 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖

def w814285 {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)

def w376665 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), w814285 e

section Laws
variable {A : v746865} {F : Type} [Field F] [NumberField F]

structure w145946 {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : w585747 A F) extends w419459 (ω := ω) B where
  pow : ∀ ℓ, w073616 (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  w189622 : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.w199037 ℓ S) = A.w199037 ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (v110816 ω t)

namespace w585747
variable (B : w585747 A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def w901952 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.w199037 ℓ (S.map (v341367 t))) (B.op ℓ t (B.w199037 ℓ S))
def v776336 (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end w585747

structure w526667 (B : w585747 A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  w650114 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.v776336 ℓ n → B.w689796 ℓ (S.map (v341367 t) : B.M.Sub ι) n = B.w689796 ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.w152852 y → B.v776336 ℓ ((B.pl ℓ).v885041 y)

def w879090 {d : v622112 A} {B : w585747 A F} (dg : w122334 d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.v968609 S →
    0 ≤ c → (∀ k i, w168457 (t k i) ≤ c) → (∀ ℓ, B.w901952 ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ v747052.Sub.v663963 (v341367 t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (v341367 t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.w901952 ℓ t S).toReal ≤ w322504.w553964 (S.map (v341367 t) : B.M.Sub κ) * (c + w155948 F) +
      2 * (w894435 (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws

def w815592 : Prop := ∀ (A : v746865) (d : v622112 A) (F : Type) [Field F] [NumberField F], w347031 A →
  ∃ (B : w585747 A F) (dg : w122334 d B), w526667 B ∧ w879090 dg

def w588509 : Prop := w604506 → w754660 → w498708 → w536486 →
  w095931
def w309022 : Prop := w664280 → w095931 → w376665
def w549503 : Prop := w644126 → w078573 → w242321 fun {A} {𝔽} _ _ {ω} E => E.w243578 →
  (E.w524539 fun _ _ _ => True) → E.w377954 → E.w174967 → E.w354275 →
  ∃ B : w585747 A 𝔽, Nonempty (w145946 (ω := ω) B)
def w501306 : Prop := ∀ (A : v746865) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : w585747 A F), w145946 (ω := ω) B → w526667 B
def w083659 : Prop := ∀ (A : v746865) (d : v622112 A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : w585747 A F), w814285 e → w145946 (ω := ω) B → ∃ dg : w122334 d B, w879090 dg

theorem w581403 (w284285 : w376665) (power : w644126) (act : w078573) (w050415 : w578047)
    (w780036 : w195214) (char : w958682) (prime : w112421) (w395860 : w505718) (w169351 : w786476)
    (w537118 : w486599) (w072722 : w417017) (rw : w086621) (w398963 : w825581) (powers : w549503)
    (w618527 : w501306) (degree : w083659) : w815592 := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := w780036 w050415 A.tow058570 F ω
  have index := w537118 w395860 (w169351 char w395860)
  obtain ⟨B, ⟨w721986⟩⟩ := powers power act A F ω E (w395860 A F ω E) (index A F ω E) (w072722 prime index A F ω E frob)
    (rw A F ω E) (w398963 prime A F ω E)
  obtain ⟨e, he⟩ := w284285 F
  obtain ⟨dg, w375690⟩ := degree A d F ω e B he w721986
  exact ⟨B, dg, w618527 A F ω B w721986, w375690⟩

end w439130.w906888
