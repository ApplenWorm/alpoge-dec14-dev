import P.M23309
import P.M24050
import P.M56484
import P.M28137
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Core
open w357961 w357961.w560388.w846893 MvPolynomial NumberField IsDedekindDomain

abbrev w682678 (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def v121985 (w : w682678 L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : w682678 L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def w628036 (w : w682678 L) (q : ℕ) (y : L) : ℝ := (v121985 w y : ℝ) / (v121985 w (q : L) : ℝ)
def w827422 (w : w682678 L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def w581013 (w : w682678 L) (y : L) : Prop := ∀ g, w827422 w g → g y = y
end

def w294026 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def w634623 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (w294026 c x) Θ
def w647678 {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def v667774 {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ v665907 κ m J H ∧ aeval t H = 0

structure w851393 (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  w456816 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  w646542 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  w476996 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  w598983 : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (w646542 f i).Monic
namespace w851393
variable {γ σ ν η ζ φ : Type} (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def w165908 : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (w294026 c x 𝒜.D) →
    w634623 c x Θ 𝒜.W = 0 →
  IsUnit (w634623 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i,
      w634623 c x (w634623 c x Θ (𝒜.w456816 f i)) (𝒜.w646542 f i) = 0
def w042895 (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : v129527 (w080701.w702044 p) fun _ : σ => n)
    (R : v129527 (w080701.w702044 p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (x : w300491 p (σ ⊕ ν) S) (Θ : WittVector p S)
      (Y : η → S)
    (Z : w300491 p ζ S) (β : S), IsUnit ((w294026 c x 𝒜.D).coeff 0) → w647678 n (w634623 c x Θ 𝒜.W) 0 →
    (∀ i, (w294026 c x 𝒜.D).coeff 0 * Y i = (w634623 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, w647678 n (w294026 c x 𝒜.D * Z i) (w634623 c x (w634623 c x Θ (𝒜.w456816 f i)) (𝒜.w476996 f i))) →
    (w294026 c x 𝒜.D).coeff 0 * β = (w634623 c x Θ (𝒜.be f)).coeff 0 →
    ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (w080701.w702044 p) _
          (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
end w851393
structure v827334 (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  w353116 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  w768924 : ∀ β, rk β ≤ s
  w947049 : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace v827334
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def w165908 : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S),
    IsUnit (w294026 c T 𝓜.dl) →
  w634623 c T Θ 𝓜.W = 0 → (∀ f, w294026 c T 𝓜.dl * v f = w634623 c T Θ (𝓜.el f)) →
  IsUnit (w634623 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ w634623 c T (w634623 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.w353116 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, w294026 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * w294026 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * w294026 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.w353116 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.w353116 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  w634623 c (fun i => (t i : L)) ϑ (𝓜.el f) / w294026 c (fun i => (t i : L)) 𝓜.dl
open Classical in
def v874003 (t : Fin s → ℚ) (ϑ : L) (w : w682678 L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end v827334
end w439130.w966260.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Core
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w744572 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → v129527 K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c)
        (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, w271546 p (fun _ : ν => n) K 1 k ≤ w271546 p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact w606670.2 fun a ha => (w606670.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, w271546 p (fun _ : ι => n) K τ x ≤
      w271546 p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine w606670.2 fun a ha => ?_
    have e : v957260 p (fun l => τ l / c) a = v957260 p τ a / c := by
      simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (w606670.1 h a ha) hc.le
  have rel : w783971 p K n k r ≤ w783971 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))

end w439130.w966260.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.v542217
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev w007973 (ι : Type) : Type := v129527 K fun _ : ι => n
def w092630 {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
        eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : w007973 K n σ →ₐ[K] w007973 K n ι := ev K _ fun s => w317477 p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : w300491 p β (w007973 K n (α ⊕ β)) := fun l =>
  w092630 p K (fun a => w317477 p _ K (.inl a)) den * w317477 p _ K (.inr l) - w092630 p K
      (fun a => w317477 p _ K (.inl a)) (num l)
def w445050 : w007973 K n (α ⊕ β) := (w092630 p K (fun a => w317477 p _ K (.inl a)) den).coeff
    0 ^ p ^ (n - 1)
def w138053 (A : w007973 K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : w300491 p (α ⊕ β) S),
  (w092630 p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, w092630 p K (x ∘ .inl) den * x (.inr l) = w092630 p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def w717044 {ι κ : Type} (t : ℝ) (k : ℕ) (r : w300491 p κ (w007973 K n ι)) : Submodule K (w007973 K n ι) :=
  (w360719 p (fun _ : κ => n) K 1 t ⊓ w271546 p (fun _ : κ => n) K 1 k).map
      (ev K (fun _ : κ => n) r).toLinearMap

def w111525 [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  w445050 p K n (β := β) den ≠ 0 → ∃ T : w007973 K n (α ⊕ β) →ₗ[K] w007973 K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 =
        w445050 p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ w271546 p _ K τ γ →
      T A ∈ w271546 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ w271546 p _ K 1 b → w138053 p K n den num A →
      w445050 p K n den ^ (n * (b - t)) * T A ∈ w717044 p K n t b (rel p K n den num) * w271546 p _ K 1
          (b + n * c * b : ℕ)
def w332132 : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : v174850 fun _ : ι => n) (A : w007973 K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ w717044 p K n t k (fun i => w092630 p K (w317477 p _ K) (F i)) * w271546 p _ K 1 b →
  D p K I A ∈ w717044 p K n (t - v957260 p 1 I) k (fun i => w092630 p K (w317477 p _ K) (F i)) * w271546 p _ K 1
      (b + c * k)
def w425830 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ)
    (A : w007973 K n ι)
  (I : v174850 fun _ : ι => n), 0 < n → F.totalDegree ≤ c → v957260 p 1 I < e →
  let g := (w092630 p K (w317477 p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', v957260 p 1 I' ≤ v957260 p 1 I ∧ x = D p K I' (g * A)} *
      w271546 p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ w271546 p _ K 1 b →
      D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * w271546 p _ K 1 (b + c * e)
def w455595 : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ w271546 p _ K (τ ∘ e) γ → pull p K n e A ∈ w271546 p _ K τ γ) ∧
  (∀ I, ∃ I', v957260 p 1 I' = v957260 p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : w300491 p ι S) A, ev K _ x (pull p K n e A) =
      ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (w199037 p _ K h) = w199037 p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : w300491 p κ (w007973 K n σ)) (r' : w300491 p κ' (w007973 K n ι)) (k : ℕ),
      Function.Injective e' →
    (∀ i, w647678 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (w783971 p K n k r).map (pull p K n e).toLinearMap ≤ w783971 p K n k r'
def v462320 : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : w007973 K n ζ), 0 < n → R ∈ w271546 p _ K 1 k →
  ∃ R' : w007973 K n (Option ζ), R' ∈ w548977 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : w300491 p (Option ζ) S) (y : w300491 p ζ S),
        (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' =
          ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def w397321 (a : α) : w007973 K n (α ⊕ β) := (w317477 p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
end

def v483322 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)),
    w111525 p K n den num) ∧ w332132 p K n ∧ w425830 p K n ∧ w455595 p K n ∧ v462320 p K n
end w439130.w966260.v542217

end

end
