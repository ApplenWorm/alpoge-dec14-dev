import P.M53365
import P.M40798
import P.M57360
import P.M90938
import P.M29007

noncomputable section
namespace w439130.v274497
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.One v896959
open w439130.w906888 w439130.w906888.w487073
open w439130.V.w214750.v126221 (subst)
open w439130.V.v621234 (w884527)
open w439130.w966260.Core (v827334)
open w351061 (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def w868657 {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def w360535 {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F)
    (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F,
        C.det ≠ 0 →
      (∀ w, (∀ a, w868657 w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def v319926 {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : v963597 σ r) (c : 𝓛.γ → F)

def w718181 (x v : σ ⊕ Fin r → F) : Prop :=
  ∀ i, ∑ l, w021680 c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure w588642 (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, w021680 c x (𝓛.ρ i) = 0
  w746881 : aeval x (v882934 fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : w991101 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, w718181 𝓛 c x (V i)
  w108307 : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  w717806 : ∀ k, w718181 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, w021680 c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def v354052 {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F)
    (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def v645707 {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, w718181 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i =
      (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ w168457 m ≤ Λ ∧ (∀ w : FinitePlace F, v354052 x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, v354052 x A ν fun t => w t ≤ Real.exp Λ

def w984033 (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F),
      card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, w913216 g (Sum.elim c' x) (ν b l)) ∧
        v645707 𝓛 c x A ν Λ

def w426520 {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F)
    (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : w636955 ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def v687809 (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def w434779 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : v963597 σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r →
      s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → w588642 𝓛 c x V A → v645707 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (w697787 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J →
      w360535 x V (J / k) →
  let z := w426520 ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (w568087 : InfinitePlace F → w289150 σ s 𝓛.s r)
      (κ₁ : FinitePlace F → w289150 σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range w568087 ∪ Set.range κ₁, κ.v703907 z W) ∧
    (∀ (w : InfinitePlace F) i, w (v687809 u (w568087 w).real ((w568087 w).v493246 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (v687809 u (κ₁ w).real ((κ₁ w).v493246 z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ w136331 (fun κ : w289150 σ s 𝓛.s r => v687809 u κ.real (κ.w464261 z D W l')) w568087 κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def w435798 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ]
    [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤
      a ^ 3 → 𝓛.v074912 g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) →
      w588642 𝓛 c₀ x V A →
  v645707 𝓛 c₀ x A ν Λ → (∀ b l, w913216 g (Sum.elim c' x) (ν b l)) →
  (w739731 (G g) (G g * (v319926 c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : v827334 γ 𝓛.s Φ Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), v225906 (G g) 𝓜 I ∧
        𝒩.classes.v074912 (G g) ∧
    w094771 I c ∧ (∀ k, ht (c k) ≤ G g * (v319926 c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), w094771 I c'' →
        w884527 𝓜 c'' T Θ v' →
      𝒩.w323743 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    w884527 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, ht (v f) ≤ G g * (v319926 c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = w426520 ε x V A ν ∧
    ∀ κ : w289150 σ s 𝓛.s r, κ.v703907 (w426520 ε x V A ν) W → κ ∈ Set.range 𝒩.w667821

def w203833 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ] (r : ℕ) (𝓛 : v963597 σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k →
      card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.v074912 g → w588642 𝓛 c x V A →
      w984033 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (v319926 c + Λ + w067547 (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      w360535 x V (J / k) →
    w739731 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def w885023 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ)
    (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s →
      𝓛.v074912 (2 ^ 2 ^ L) →
  w588642 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ w289288 K k L : ℕ) *
      (v319926 c + w067547 (2 ^ 2 ^ w289288 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → w360535 x V (J / k) →
      w739731 (2 ^ 2 ^ w289288 K k L) (J / (Q + 1)) (x ∘ .inl)

def w242641 : Prop := w970938 → w287398 → w434779
def w055664 : Prop := w450958 → w575420 → ∀ a G G', v817492.v155653 a G G' → w878190 a G →
    w435798 a G'
def w550665 : Prop := w155274 → w575420 → w434779 → w750940 → ∀ a G G',
    v817492.v155653 a G G' →
  w435798 a G → w517102 a G → w203833 a G'
def w455043 : Prop := w155274 → w575420 → (∀ a, w203833 a (v538031 a 8)) → w885023

end w439130.v274497

end

noncomputable section
namespace w439130.v274497
open Polynomial NumberField Module w439130.One w439130.w906888
open w351061 (ht w647290)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def w913974 (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def w481695 (x₀ : F) : ℝ := ht x₀ - w647290 x₀ - w836812 F

variable {k} {d : ℕ}

def v739766 (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((v622635 (w913974 k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (v622635 (w913974 k d x₀))))

def w650034 (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ w488361 γ, PowerSeries.coeff 0 f = 0 → f = 0

def w481404 (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def w419946 {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k)
    (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 →
        MvPolynomial.aeval γ (ξ i) = 0

def v367619 (P : FinitePlace F) (w : FinitePlace k) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def v625783 : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ w006416 d ∧
  (∀ i, V.w618655.v992012 (w006416 d) (ξ i)) ∧
      ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 →
        x₀ ≠ 1 →
    LinearIndependent k v.row → w419946 ξ (w913974 k d x₀) v →
    w360535 (fun i : {i // MvPolynomial.aeval (w913974 k d x₀) (ξ i) ≠ 0} =>
        MvPolynomial.aeval (w913974 k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (w913974 k d x₀)
          (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * w481695 x₀ - w006416 d)

def w941188 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n →
      g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ v446644 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (w285178 s) ≤ 1) → q.Prime → d < q →
      IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ v446644 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (w285178 s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (w285178 x - ρ * e) < 1

def w735179 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L))
      (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → w650034 (w913974 k d x₀) u γ → ∃ η : Fin d →
      PowerSeries L,
    v622635 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (v739766 x₀ u)

def w780319 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k),
      finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  w650034 (w913974 k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (w481404 (w913974 k d x₀) u f)) ≤ 1) →
    w (v739766 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (v739766 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
          (∀ f ∈ 𝒮, MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (w913974 k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (w481404 (w913974 k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 →
              w (v739766 x₀ u) < 1

def w203301 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row →
      (∀ b, ∃ γ, w650034 (w913974 k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (v739766 x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (v739766 x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (v739766 x₀ (v b))).det

def w666764 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ),
      (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W =
        finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def w246992 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), v367619 P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
        finrank ℚ F * w836812 F

def w119661 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def w029489 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (w630835 : FinitePlace F → ℝ),
      (∀ P ∉ s, w630835 P = 0) ∧
    ∑ P ∈ s, w630835 P ≤ finrank ℚ F * (w647290 x₀ + w836812 F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), v367619 P w →
      (∀ t : k, ∃ γ, w650034 (w913974 k d x₀) (t • u) γ) → w c ≤
          Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 →
        w (w481404 (w913974 k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f)) ≤ 1) →
      P (v739766 x₀ u) ≤ Real.exp (w630835 P) * min (P x₀) (P (1 - x₀))

def w846818 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d →
      x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ,
      w650034 (w913974 k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f ∧
      ∀ b, V b l / x l = w481404 (w913974 k d x₀) (v b) f) →
  w360535 x V (s * w481695 x₀ - w006416 d)

def w913689 : Prop := w558153 → w951292 → w569701 → w941188
def w005691 : Prop := w874400 → w951292 → w735179
def w303314 : Prop := w874400 → w735179 → w704203 → w202056 →
    w941188 → w780319
def w139955 : Prop := w735179 → w203301
def w034114 : Prop := w780319 → w246992 → w029489
def w903060 : Prop := w780319 → w203301 → w666764 → w119661 → w029489 → w846818
def w039410 : Prop := w874400 → w846818 → v625783

end w439130.v274497

end

noncomputable section
namespace w439130.v274497
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.One w439130.w906888
  w439130.w906888.w487073
open w439130.V.w214750.v126221 (subst)
open w351061 (ht w719260)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def w960950 : Prop := w991101 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def w397901 (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop :=
  (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, w021680 c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def w116457 : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k)
    (a : Fin d → k),
  w960950 𝓛 c a → ∃ v, w397901 𝓛 c a v

def w446080 : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  w991101 T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T,
        aeval γ (ρ i) = 0

def w634614 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : v963597 (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.v074912 g → w960950 𝓛 c a → w739731 g h (a ∘ 𝓛.e) →
      ∃ (w172253 : v963597 (Fin d) 0) (c' : w172253.γ → k),
    w172253.v074912 ((g + 2) ^ (d + 3)) ∧ w960950 w172253 c' a ∧ w172253.s + 1 = 𝓛.s ∧ v319926 c' ≤
        v319926 c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def w336088 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : v963597 (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.v074912 g → w960950 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * v319926 c

def w094405 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ)
    (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b →
      𝓛.v074912 g → w960950 𝓛 c a →
  w397901 𝓛 c a v → (∀ i, v992012 g (ξ i)) → w739731 (G g) (G g * v319926 c) (a ∘ 𝓛.e) ∨
      w419946 ξ a v

def w679797 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : v963597 (Fin d) 0)
    (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤
      g → 𝓛.v074912 g →
  w960950 𝓛 c a → w397901 𝓛 c a v → (∀ i, v992012 e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (w172253 : v963597 (Fin 𝓛.s) r) (c' : w172253.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ w172253.s = 𝓛.s ∧
        w172253.v074912 (2 * g + 1) ∧
    v319926 c' = v319926 c ∧ w588642 w172253 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, v992012 e P ∧ x l = aeval a P

def w111832 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (w913974 k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), v992012 e P → ht (aeval (w913974 k d x₀) P) ≤
        e * d ^ 2 * (ht x₀ + 1) + e

def w096169 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ]
    (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → w360535 (x ∘ f) (V.submatrix id f) g →
      w360535 x V g'

def w151413 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : v963597 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.v074912 (2 ^ 2 ^ L) →
  w960950 𝓛 c (w913974 k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ w481695 x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ w476793 d n L : ℕ) * (v319926 c + w067547 (2 ^ 2 ^ w476793 d n L) k) ≤ ht x₀ →
  w739731 (2 ^ 2 ^ w476793 d n L) (ht x₀ / (Q + 1)) (w913974 k d x₀ ∘ 𝓛.e)

def v075329 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => v538031 d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ w476793 d n L + 1) ^ d * v075329 d n s
                  (w476793 d n L + d + 3) + 2) ^ 2 ^ 2 ^ w476793 d n L

def w236386 (d n : ℕ) : ℕ := 2 * v075329 d n d (d + n + 2)
def w497112 (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => w476793 d n L + d + 3)^[d] (d + n + 2)

def w789465 : Prop := v633830.v468098 → w634614
def w030649 : Prop := ∀ b G G', v817492.v155653 b G G' → w805659.w210951 G → w737740 b G →
    w336088 b G'
def w342763 : Prop := w446080 → ∀ b G G', v817492.v155653 b G G' → w332159 G →
    w737740 b G →
  w094405 b G'
def w678471 : Prop := w155274 → w575420 → w116457 →
    (∀ d, w094405 d (v538031 d 3)) → w679797 →
  w111832 → w096169 → v625783 → w885023 → w151413
def w631774 : Prop := w155274 → w634614 → (∀ d, w336088 d (v538031 d 3)) →
    w111832 → w151413 →
  ∀ d n : ℕ, w412950 d n (w236386 d n) (w497112 d n)
def w224391 : Prop := w575420 → ∀ d n : ℕ,
  w236386 d n ≤ w719260 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  w497112 d n ≤ w719260 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end w439130.v274497

end
