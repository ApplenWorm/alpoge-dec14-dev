module
public import P.M18985
public import P.M99312

@[expose] public section

noncomputable section
namespace w439130.V.v621234
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704
open w439130.w966260.Core (v827334 w647678)
open w439130.w966260.v542217 (w007973 v483322)

def w884527 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : v827334 γ s Φ B) (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S) :
    Prop := IsUnit (w021680 c T 𝓜.dl) ∧ w930919 c T Θ 𝓜.W = 0 ∧ ∀ f, w021680 c T 𝓜.dl * v f = w930919 c T Θ (𝓜.el f)

def v519249 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
  (Φ : w548559.w560912 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, w548559.w265716 Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : w300491 p ν (v129527 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ w360719 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (w731930 p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (w317477 p _ S)) (N i)).coeff j ∈ w360719 p _ S 1 t

def w567295 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → w647678 n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ w647678 n θ' θ

def w309416 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
  (R : w007973 K n ζ), 0 < n → R ∈ w271546 p _ K 1 k → ∃ R' : w007973 K n (Option ζ), R' ∈ w548977 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : w300491 p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def w678160 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  w072041 𝓜 I → w233324 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → w094771 I c → ∃ ρ : w300491 p Φ (v129527 (w007973 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ w271546 p _ K 1 (N * v957260 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : w300491 p (Fin s) A) (Θ : WittVector p A) (v : w300491 p Φ A),
        w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : v174850 fun _ : Fin s => n, t ≤ v957260 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (w223361 : WittVector p A) (v' : w300491 p Φ A),
          w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) w223361 v' ∧ ∀ f, w647678 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def w047766 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  w072041 𝓜 I → w233324 𝓜 I → ∀ n t : ℕ, 0 < n → ∃ D' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (w080701.w702044 p)), w094771 I c → ∀ (κ : v943885 Φ B s) (l E k : ℕ) Q R,
    R ∈ w271546 p _ _ 1 k → κ.w042895 𝓜 l E p n c Q R → ∀ J, v957260 p 1 J ≤ t →
      ∃ R', R' ∈ w271546 p _ _ 1 (k + D' : ℕ) ∧ κ.w042895 𝓜 l (E + D') p n c (D p _ J Q) R'

def w552280 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : w007973 K n (Fin s)), Q ≠ 0 → Q ∈ w271546 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → v174850 fun _ : Fin s => n) (A : Fin m → w007973 K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ w199037 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, v957260 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ w271546 p _ K 1 e

def w456965 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  w072041 𝓜 I → w233324 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (w080701.w702044 p), w094771 I c → ∀ Q₀ : w007973 (w080701.w702044 p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ w271546 p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → w007973 (w080701.w702044 p) n (Fin s))
      (h : MvPolynomial (Fin s) (w080701.w702044 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ w199037 p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ w271546 p _ _ 1 e ∧ ∀ (κ : v943885 Φ B s) (l E : ℕ) R₀, R₀ ∈ w271546 p _ _ 1 k → κ.w042895 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ w271546 p _ _ 1 e ∧ v943885.w042895 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def w046125 : Prop := v483322 → w309416
def w595824 : Prop := v519249 → w567295 → w678160
def w092489 : Prop := w678160 → w309416 → w047766
def w932006 : Prop := w309416 → w552280
def w824582 : Prop := w047766 → w552280 → w456965

theorem w299005 (w564485 : v483322) (fixed : v519249) (lift : w567295) (clear : w046125)
    (w518335 : w595824) (taylor : w092489) (w030589 : w932006) (family : w824582) :
    w456965 := family (taylor (w518335 fixed lift) (clear w564485)) (w030589 (clear w564485))

end w439130.V.v621234
