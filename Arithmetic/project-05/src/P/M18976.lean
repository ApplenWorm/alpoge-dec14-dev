module
public import P.M23405
public import P.M59402
public import P.M81656
public import P.M81849

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 Polynomial w439130.w409989

def w037442 (R : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (R f.natDegree H j : ℝ) * (w856042 (f.eval m).natAbs : ℝ)

def w321634 : Prop := ∀ T : ℕ → ℕ → ℕ, w710278 T → w037442 (w218176 T)

def w058448 : Prop :=
  ∀ (k i : ℕ), |(∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1) : ℤ[X])).coeff i| ≤
    ((Nat.factorial (k + 1) : ℕ) : ℤ)

def w374962 : Prop :=
  w058448 → ∀ R : ℕ → ℕ → ℕ → ℕ, w037442 R →
    w902561 (fun k j => R k (Nat.factorial (k + 1)) j + 1)

def w305345 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (∏ m ∈ Finset.Ioc n (n + k), (w769405 m : ℝ)) ≤ (C k j : ℝ) * (n : ℝ) ^ (2 + 1 / ((j : ℝ) + 1))

def w569118 : Prop :=
  w760194 → w750327 → ∀ c : ℕ → ℕ → ℕ, w902561 c →
    w305345 (w756011 c)

def w136095 : Prop :=
  ∀ (f : ℤ[X]) (H : ℕ), (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ m : ℤ, m ≠ 0 →
    |((f.eval m : ℤ) : ℝ)| ≤ ((f.natDegree + 1) * H : ℕ) * |(m : ℝ)| ^ f.natDegree

def w736104 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (S : Finset ℕ) (j : ℕ) (m : ℤ), m ≠ 0 → f.eval m ≠ 0 →
      (w723038 S (f.eval m).natAbs : ℝ) ≤
        ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) * (C f.natDegree H j : ℝ) *
          |(m : ℝ)| ^ (1 + 1 / ((j : ℝ) + 1))

def w144147 : Prop :=
  w009739 → w136095 → ∀ R : ℕ → ℕ → ℕ → ℕ, w037442 R →
    w736104 (w759905 R)

def w478673 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T →
    Computable (fun x : ℕ × ℕ × ℕ => w218176 T x.1 x.2.1 x.2.2) ∧
      Computable₂ (w898079 T) ∧ Computable₂ (w566258 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => w599756 T x.1 x.2.1 x.2.2)

end w439130.w409989.w451509
