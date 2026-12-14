import P.M47533
import P.M56347

noncomputable section

namespace w403962.w957938
open w357961 w357961.w560388.w846893 MvPolynomial

def w320435 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : w759676.w972680 γ s Φ B) (c : γ →
    S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  IsUnit (w002467 c T 𝓜.dl) ∧ w678977 c T Θ 𝓜.W = 0 ∧
    ∀ f, w002467 c T 𝓜.dl * v f = w678977 c T Θ (𝓜.el f)

def w272232 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
    (Φ : w548559.w560912 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
    (∀ i a, w548559.w265716 Φ c m ((N i).coeff a)) →
    (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
      ∃ η : w300491 p ν (v129527 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
        (η i).coeff j ∈ w360719 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
        (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (w731930 p J k : ℤ))) ∧
        (η i - eval₂ (WittVector.map C) (Sum.elim η (w317477 p _ S)) (N i)).coeff j ∈ w360719 p _ S 1 t

def w775825 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
    (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → w759676.w931022 n (g.eval θ) 0
        →
    IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ w759676.w931022 n
        θ' θ

def w383949 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
    (R : w759676.w330045 K n ζ), 0 < n → R ∈ w271546 p _ K 1 k → ∃ R' : w759676.w330045 K
        n (Option ζ),
      R' ∈ w548977 p _ K 1 (n * k : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : w300491 p ζ S),
        ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def w228685 : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : w759676.w972680 γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    w472808 𝓜 I → w402444 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type)
        [Field K]
      [CharP K p] (n t : ℕ) (c : γ → WittVector p K), 0 < n → w215010 I c →
      ∃ ρ : w300491 p Φ (v129527 (w759676.w330045 K n Φ) fun _ : Fin s => n),
        (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
          ∀ J, ((ρ f).coeff j).coeff J ∈ w271546 p _ K 1 (N * v957260 p 1 J)) ∧
        ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : w300491 p (Fin s) A) (Θ : WittVector p A)
          (v : w300491 p Φ A),
          w320435 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
          (∀ J : v174850 fun _ : Fin s => n, t ≤ v957260 p 1 J → ev K _ ε (monomial J 1) = 0) →
          ∃ (w223361 : WittVector p A) (v' : w300491 p Φ A),
            w320435 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) w223361 v' ∧
            ∀ f, w759676.w931022 n (v' f) (v f *
              (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2)
                (ρ f)))

def w138391 : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : w759676.w972680 γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    w472808 𝓜 I → w402444 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (w080701.w702044 p), w215010 I c →
      ∀ Q₀ : w759676.w330045 (w080701.w702044 p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ w271546 p _ _ 1 k →
        ∃ (m : ℕ) (Q A : Fin m → w759676.w330045 (w080701.w702044 p) n (Fin s))
          (h : MvPolynomial (Fin s) (w080701.w702044 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          w199037 p _ _ h = ∑ i, A i * Q i ∧
          ∀ i, A i ∈ w271546 p _ _ 1 e ∧ ∀ (κ : w487073.w241067 Φ B s) (l E : ℕ) R₀, R₀ ∈ w271546 p _ _ 1 k
              →
            κ.w042895 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ w271546 p _ _ 1 e ∧
              w487073.w241067.w042895 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

end w403962.w957938
