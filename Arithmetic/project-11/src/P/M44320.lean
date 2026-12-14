import P.M04338
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import P.M70746
import P.M41422
import P.M86079

noncomputable section
namespace w403962.w820376.w057328
open w357961 w357961.w560388.w846893 Polynomial
open w357961.w080701 (w702044)

private def w652778 {σ ι ψ : Type} (n : ℕ) (v : v973332 fun _ : σ => n) : v973332 fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩

private def w247689 {ι φ ζ : Type} (n : ℕ) (f : φ) (v : v973332 fun _ : ζ => n) :
    v973332 fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩

private def w110439 {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : v129527 (w702044 p) fun _ : ζ => n) : v129527 (w702044 p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (w247689 n f) R

private theorem w394340 {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (w702044 p) S]
    {n : ℕ} (z : w300491 p κ S) (g : v973332 (fun _ : ι => n) → v973332 fun _ : κ => n)
    (Q : v129527 (w702044 p) fun _ : ι => n) :
    ev (w702044 p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _

private theorem w938200 {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (w702044 p) S]
    {n : ℕ} (hn : 0 < n) (x : w300491 p ι S) (Z : φ → w300491 p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : v129527 (w702044 p) fun _ : ζ => n) :
    ev (w702044 p) _ (w820376.v469580.w916082 x Z β) (w110439 p hn f R) =
        w011551 (β f) R (Z f) := by
  rw [w110439, map_mul, map_pow, w394340]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl

private theorem w847656 {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (w702044 p) S]
    {n : ℕ} (x : w300491 p (σ ⊕ ι) S) (Z : φ → w300491 p ζ S) (β : φ → WittVector p S)
    (Q : v129527 (w702044 p) fun _ : σ => n) :
    ev (w702044 p) _ (w820376.v469580.w916082 x Z β) (MvPolynomial.rename (w652778 n) Q) =
      ev (w702044 p) _ (fun l => x (.inl l)) Q :=
  w394340 _ _ _

private theorem w841337 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : w413887 γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : w413887 γ (σ ⊕ Option ν) (w494645.w594081 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (w368920 : 𝒜.w940079 I)
    (hτ : w494645.w754724 E τ) (hℬ : w494645.w608149 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : v129527 K fun _ : ζ => n), (∀ i, (w494645.w152110 ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ w271546 p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (w494645.w152110 ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          w494645.w714333 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (w702044 p)} (hc : w215010 I c) {m : ℕ}
    (A : Fin m → v129527 (w702044 p) fun _ : σ => n) (R : Fin m → φ → v129527 (w702044 p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ w271546 p _ _ 1 k) (hh : MvPolynomial σ (w702044 p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (w702044 p) S] (x : w300491 p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → w300491 p ζ S),
      let c' := fun g => WittVector.map (algebraMap (w702044 p) S) (c g)
      (w002467 c' x 𝒜.D).coeff 0 ≠ 0 → w678977 c' x Θ 𝒜.W = 0 →
      (∀ f i, w002467 c' x 𝒜.D * Z f i = w678977 c' x Θ (𝒜.z f i)) →
      (∀ f, w002467 c' x 𝒜.D * β f = w678977 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = w011551 (β f) (R i f) (Z f)) ∧
        ev (w702044 p) _ (fun l => x (.inl l)) (w199037 p (fun _ : σ => n) _ hh) =
          ∑ i, ev (w702044 p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (w702044 p) Ω] (x : w300491 p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (w702044 p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (w002467
        (fun g => WittVector.map (algebraMap (w702044 p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (w048350 : w300491 p (w494645.w594081 𝒜.W.natDegree M ζ) Ω) (β : WittVector
        p Ω),
      (∀ w, w002467 (fun g => WittVector.map (algebraMap (w702044 p) Ω) (c g)) x ℬ.D * w048350 w =
        w678977 (fun g => WittVector.map (algebraMap (w702044 p) Ω) (c g)) x 0 (ℬ.z f w)) →
      w002467 (fun g => WittVector.map (algebraMap (w702044 p) Ω) (c g)) x ℬ.D * β =
        w678977 (fun g => WittVector.map (algebraMap (w702044 p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ w271546 p
          (fun _ : w494645.w594081 𝒜.W.natDegree M ζ => n) (w702044 p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = w011551 β P w048350) ∧
      ev (w702044 p) _ (fun l => x (.inl l)) (w199037 p (fun _ : σ => n) _ hh) =
        ∑ i, ev (w702044 p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (w702044 p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (w702044 p) Ω) (c g) with hc'
  have hunit : IsUnit (w002467 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, w575570, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : w300491 p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := w002467 c' x' with hχ
  set ϑ := x (.inr none) with w370961
  have w378092 : cc.comp χ = w002467 (cc ∘ c') (cc ∘ x') := w494645.w629416 cc c' x'
  have hc0 : w215010 I (cc ∘ c') :=
    w494645.w807605 (cc.comp (WittVector.map (algebraMap (w080701.w702044 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (w575570.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, w378092, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have w289050 : w002467 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← w378092]; exact hD0
    exact w368920 Ω (cc ∘ c') (cc ∘ x') a hc0 w289050 h.1 h.2
  obtain ⟨w743383, w981598, w344578⟩ := w494645.w759709 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have w795580 : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => w743383 (finCongr w795580.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    w981598.trans (Fintype.prod_equiv (finCongr w795580) _ _ fun i => rfl)
  have w843437 : Function.Injective fun i => cc (Θ i) := w344578.comp (finCongr w795580.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have w074644 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, w378092]
    have e1 : cc ∘ c' = algebraMap (w080701.w702044 p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact w494645.w990404 p (w080701.w702044 p) hn x hinj (Sum.map id some)
        (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have w458178 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero w074644 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, w639332, w354342⟩ := w862444.w091820 Θ ϑ u hu'
    fun h0 => w458178 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with w262948
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => w458178 (by rw [← hε i, map_mul, h0, zero_mul])
  have w637905 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact w843437 (sub_right_inj.1 this)
  have hwt : ∀ i, (w494645.w152110 ε i).coeff 0 ≠ 0 :=
      w494645.w829311 p ε hε0 w637905
  have w252782 : (w002467 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set w385141 := w575570.unit with w675665
  have w297402 : (w385141 : WittVector p Ω) = χ 𝒜.D := w575570.unit_spec
  have w432456 : ∀ i, w678977 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [w678977, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have w222497 : ∀ j f w,
      χ 𝒜.D * (↑w385141⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = w678977 c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← w297402, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have w211779 : ∀ j f, χ 𝒜.D * (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = w678977 c' x' (Θ j)
      (𝒜.β f) :=
    fun j f => by rw [← w297402, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑w385141⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) w252782 (w432456 j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => w222497 j f w) (fun f => w211779 j f)
  choose w868977 w226671 w270284 using H2
  have w832549 : ∀ (w048350 : w300491 p (w494645.w594081 𝒜.W.natDegree M ζ) Ω) f, (∀ w, w002467
      c' x ℬ.D * w048350 w =
      w678977 c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = w048350 (.inl j) := by
    intro w048350 f w051239 j
    obtain ⟨-, -, w398161⟩ := hf f
    obtain ⟨w996509, -, -, -⟩ := w398161 w048350 w051239
    rw [hW] at w996509
    exact (w639332 j j.2).trans (w996509 j).symm
  have hTU : ∀ (w048350 : w300491 p (w494645.w594081 𝒜.W.natDegree M ζ) Ω) f, (∀ w, w002467 c' x
      ℬ.D * w048350 w =
      w678977 c' x 0 (ℬ.z f w)) → cc (∑ i, w494645.w152110 ε i ^ E) * cc (w048350
          (.inr (.inr ()))) = 1 := by
    intro w048350 f w051239
    obtain ⟨-, -, w398161⟩ := hf f
    obtain ⟨-, -, -, w486499⟩ := w398161 w048350 w051239
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (w832549 w048350 f w051239), w486499, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨w015127, w938349⟩ := hunit
  have w103408 : ∀ w, w002467 c' x ℬ.D * ((↑w015127⁻¹ : WittVector p Ω) * w678977 c' x 0
      (ℬ.z f₀ w)) =
      w678977 c' x 0 (ℬ.z f₀ w) := fun w => by rw [← w938349, Units.mul_inv_cancel_left]
  have w217322 : cc (∑ i, w494645.w152110 ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ w103408
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have w135229 : cc (∑ i, w494645.w152110 ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (w494645.w152110 ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, w494645.w152110 ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (w494645.w152110 ε j).coeff 0 ^ (E * p ^ (n - 1)) * w868977 j i, ?_, ?_⟩
  · intro i f w048350 β w051239 hβ
    obtain ⟨w522971, w047762, w398161⟩ := hf f
    obtain ⟨w996509, w800151, w822346, -⟩ := w398161 w048350 w051239
    rw [hW] at w996509 w800151 w822346
    set w652948 := w522971.unit with w932615
    have w632727 : (w652948 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := w522971.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑w652948⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑w385141⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with w548958
    have hβ' : β = ↑w385141⁻¹ * ↑w652948 := by
      have := w047762 β hβ
      rw [← w297402, ← w632727] at this
      rw [← this, Units.inv_mul_cancel_left]
    have w761969 : ∀ j, (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', w548958, Option.elim]
        calc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑w652948⁻¹ * ↑w652948) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : v129527 (w702044 p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (w494645.w665753 n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n
          - 1)
      with hR'
    have w079306 : R' ∈ w271546 p _ (w702044 p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact w294710 (w494645.w859594 p _ (hR i f)) (w494645.w400562 p _
          hn none)
    have hy : ∀ j, w868977 j i = β.coeff 0 ^ p ^ (n - 1) * ev (w702044 p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (w702044 p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (w702044 p) (fun _ : ζ => n) (fun w => (↑w385141⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [w226671 j i f, w011551, w761969 j, e1, mul_pow]
      ring
    have w611795 : ∀ j w, ε j ^ M * Z' j w = ∑ l, w048350 (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact w862444.w190169 w652948 (ε j) _ _ _
          (w354342 M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) w822346
      | some w =>
        exact w862444.w190169 w385141 (ε j) _ _ _
          (w354342 M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (w800151 w)
    have key := tr p (w702044 p) (w494645.w594081 𝒜.W.natDegree M ζ) (Option ζ) Ω w048350 ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, w832549 w048350 f w051239 ⟨j, hj⟩⟩) w611795 w079306
    obtain ⟨P₁, hP₁, w309518⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := w294710 (w494645.w400562 p (w702044 p) hn (.inr (.inr ()) :
        w494645.w594081 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (w702044 p) (fun _ : w494645.w594081 𝒜.W.natDegree M ζ => n) w048350
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (w048350 (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (w048350 (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, w494645.w152110 ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU w048350 f w051239)]
        rfl
      rw [w011551, map_mul, map_pow, hX, ht]
      erw [w309518]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (w702044 p) _ (fun l => x (.inl l)) (w199037 p (fun _ : σ => n) _ hh) =
        ∑ i, ev (w702044 p) _ (fun l => x (.inl l)) (A i) * w868977 j i := w270284
    symm
    calc ∑ i, ev (w702044 p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, w494645.w152110 ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (w494645.w152110 ε j).coeff 0 ^ (E * p ^ (n - 1)) * w868977 j i)
        = (cc (∑ i, w494645.w152110 ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (w494645.w152110 ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (w702044 p) _ (fun l => x (.inl l)) (A i) * w868977 j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, w494645.w152110 ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (w494645.w152110 ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (w702044 p) _ (fun l => x (.inl l)) (w199037 p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← w135229, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ w217322), one_mul]

private theorem w816637 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : w413887 γ (σ ⊕ ν) ζ
    φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : w413887 γ (σ ⊕ Option ν) (w494645.w594081 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
        (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (w368920 : 𝒜.w940079 I)
    (hτ : w494645.w754724 E τ) (hℬ : w494645.w608149 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : v129527 K fun _ : ζ => n), (∀ i, (w494645.w152110 ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ w271546 p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (w494645.w152110 ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          w494645.w714333 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (w702044 p)} (hc : w215010 I c)
    (imp : w393499 𝒜 p n k e c) : w393499 ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, w180920, H⟩ := imp
  have hA : ∀ i, A i ∈ w271546 p _ (w702044 p) 1 ((kt : ℕ) : ℝ) := fun i =>
    w606670.2 fun a ha => (w606670.1 (w180920 i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases w820376.v469580.w900607 ℬ hℬ.trivial p n hn c with
    w579418 | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, w341762, w901225, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (w579418 S x) hD
  obtain ⟨q₀, hq₀, w435530⟩ :=
    w841337 hn hM w368920 hτ hℬ tr hc A R (fun i f => (w180920 i).2 f) hh H Ω x₀ hinj w341762
  choose P hP w158248 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (w901225 f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    w606670.2 fun a ha => (w606670.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ w512847 hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ w512847 hβ
  refine ⟨fun i => w011551 (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (w110439 p hn f₀ (P i f₀) - w110439 p hn f (P i f))
      (by rw [map_sub, w938200, w938200, ← w158248, ← w158248, sub_self])
    rwa [map_sub, w938200, w938200, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (w652778 n) (w199037 p _ _ hh) -
        ∑ i, MvPolynomial.rename (w652778 n) (A i) * w110439 p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, w847656, w938200, ← w158248]; rw [w435530, sub_self])
    simpa only [map_sub, map_sum, map_mul, w847656, w938200, sub_eq_zero] using this

private theorem w332148 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem w976274.w188650 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold w522146 at h2
  omega

private theorem w976274.w542427 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))

private theorem w976274.v312080 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.w188650 _)

private theorem v155653.w228978 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have w694113 : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.v312080 b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.w188650 b))
  have hy : G b + 2 ≤ G (G b) := hG.w188650 _
  have hb : b + 2 ≤ G b := hG.w188650 b
  have hd := hG.w542427 (G (G b))
  have := h.2 b
  omega

theorem w822218 : w606916 := by
  intro a G G' w424931 w592256 N M n k hna hn
  obtain ⟨E, k₀, w348608, hE, tr⟩ := w592256 N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := w424931.w228978 (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at w348608
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM w368920 hτ hℬ p _ c e hc imp
  subst hN
  refine w816637 (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM w368920 hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw w639332 w354342 hR
  have key := tr p K η ζ' Ω x ε Z b R hw w639332 w354342 hR
  convert key using 2 with i
  rw [w332148, pow_mul]

end w403962.w820376.w057328
