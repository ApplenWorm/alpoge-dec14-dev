module
public import P.M00352
public import P.M91051
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416 w439130.v587466

open scoped ContDiff

private def w238558 (i : w314970 g) (r : ℂ) (x : w314970 g → ℂ) : w314970 g → ℂ :=
  fun k => (if k = i then r else 1) * x k

private theorem w743148 (i : w314970 g) (r : ℂ) : ContDiff ℂ ∞ (w238558 i r) := by
  refine contDiff_pi.2 fun k => ?_
  unfold w238558
  fun_prop

private theorem w034582 {i : w314970 g} (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    Set.MapsTo (w238558 i r) (w162124 g) (w162124 g) := by
  intro x hx
  have h : w144437 (fun s => w238558 i r x (.inl s)) = w144437 fun s => x (.inl s) := by
    simp only [w144437, w238558]
    congr 1
    funext p
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hi p).symm), one_mul]
  show w137641 (w144437 _)
  rw [h]
  exact hx

private def w462543 (i : w314970 g) (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    w722280 g →ₐ[ℂ] w722280 g :=
  w999892.v576004 (w238558 i r) (w743148 i r).contDiffOn (w034582 hi r)

private theorem w609483 (i : w314970 g) {r : ℂ} (hr : r ≠ 0) (x : w314970 g → ℂ) :
    w238558 i r (w238558 i r⁻¹ x) = x := by
  funext k
  simp only [w238558]
  split_ifs
  · exact mul_inv_cancel_left₀ hr (x k)
  · rw [one_mul, one_mul]

private theorem w932919 {i : w314970 g} (hi : ∀ p, i ≠ .inl (some p)) {r : ℂ} (hr : r ≠ 0) :
    Function.Injective (w462543 i hi r) := by
  intro f f' h
  refine Subtype.ext (funext fun x => ?_)
  have h1 : f.1 ⟨w238558 i r (w238558 i r⁻¹ x), w034582 hi r (w034582 hi r⁻¹ x.2)⟩ =
      f'.1 ⟨w238558 i r (w238558 i r⁻¹ x), w034582 hi r (w034582 hi r⁻¹ x.2)⟩ :=
    congrArg (fun f : w722280 g => f.1 ⟨w238558 i r⁻¹ x, w034582 hi r⁻¹ x.2⟩) h
  have hx : (⟨w238558 i r (w238558 i r⁻¹ x), w034582 hi r (w034582 hi r⁻¹ x.2)⟩ :
      w162124 g) = x := Subtype.ext (w609483 i hr x)
  rwa [hx] at h1

private def w018269 (φ : w722280 g →+* w722280 g) (hφ : Function.Injective φ) :
    w660187 g →+* w660187 g :=
  IsFractionRing.lift (g := (algebraMap (w722280 g) (w660187 g)).comp φ)
    ((IsFractionRing.injective _ _).comp hφ)

private theorem w930775 (φ : w722280 g →+* w722280 g) (hφ : Function.Injective φ)
    (f : w722280 g) : w018269 φ hφ (algebraMap _ _ f) = algebraMap _ _ (φ f) :=
  IsFractionRing.lift_algebraMap _ _

private theorem w072460 (F : w034115 g) :
    w837711 g F = algebraMap (w722280 g) (w660187 g) (w874333 g F) := rfl

private theorem w894224 (F : w034115 g) :
    w415910 g (algebraMap _ _ F) = w837711 g F :=
  IsFractionRing.lift_algebraMap _ _

private theorem w228700 (φ : w722280 g →+* w722280 g) (hφ : Function.Injective φ)
    (h : ∀ F, φ (w874333 g F) = w874333 g F) (x : FractionRing (w034115 g)) :
    w018269 φ hφ (w415910 g x) = w415910 g x := by
  have : (w018269 φ hφ).comp (w415910 g) = w415910 g :=
    IsFractionRing.ringHom_ext (A := w034115 g) fun F => by
      rw [RingHom.comp_apply, w894224, w072460, w930775, h]
  exact congrArg (fun ψ : FractionRing (w034115 g) →+* w660187 g => ψ x) this

private theorem w209521 {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K) (σ : K →+* K)
    {A B : K} (hB : B ≠ 0) (hA : σ (D A) = D (σ A)) (hB' : σ (D B) = D (σ B)) :
    σ (D (A / B)) = D (σ (A / B)) := by
  have key : ∀ {A B : K}, B ≠ 0 → D (A / B) * B = D A - A / B * D B := by
    intro A B hB
    have h1 : D (A / B * B) = A / B * D B + B * D (A / B) := D.leibniz (A / B) B
    rw [div_mul_cancel₀ _ hB] at h1
    rw [h1]
    ring
  have w553526 : σ B ≠ 0 := (map_ne_zero σ).2 hB
  apply mul_right_cancel₀ w553526
  rw [map_div₀ σ A B, key w553526, ← map_mul σ, key hB, map_sub, map_mul, map_div₀ σ A B, hA, hB']

private theorem w681990 (φ : w722280 g →+* w722280 g) (hφ : Function.Injective φ)
    (j : Fin g) (h : ∀ f, φ (w658798 j f) = w658798 j (φ f)) (x : w660187 g) :
    w018269 φ hφ (w895158 j x) = w895158 j (w018269 φ hφ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := w722280 g) x
  have hD : ∀ f, w895158 j (algebraMap (w722280 g) (w660187 g) f) =
      algebraMap _ _ (w658798 j f) := w831180 j
  have hc : ∀ f, w018269 φ hφ (w895158 j (algebraMap (w722280 g) (w660187 g) f)) =
      w895158 j (w018269 φ hφ (algebraMap _ _ f)) := by
    intro f
    rw [hD, w930775, w930775, h, hD]
  exact w209521 _ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb) (hc a) (hc b)

private theorem w900216 (hi : ∀ p, (.inr none : w314970 g) ≠ .inl (some p)) (r : ℂ)
    (F : w034115 g) : w462543 (.inr none) hi r (w874333 g F) = w874333 g F := by
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨_, _⟩ = F.1 ⟨_, _⟩
  refine congrArg F.1 (Subtype.ext (funext fun s => ?_))
  show w238558 (.inr none) r x.1 (.inl s) = x.1 (.inl s)
  simp [w238558]

private theorem w097802 (hi : ∀ p, (.inr none : w314970 g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : w935068 g M) :
    w462543 (.inr none) hi r (w456002 M c) = algebraMap ℂ _ r * w456002 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show w238558 (.inr none) r x.1 (.inr none) *
      w970752 0 M (w144437 fun s => w238558 (.inr none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => w238558 (.inr none) r x.1 (.inr (some j))) c =
    r * (x.1 (.inr none) * w970752 0 M (w144437 fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c)
  simp only [w238558]
  simp
  ring

private theorem w046529 (hi : ∀ p, (.inl none : w314970 g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : w935068 g M) :
    w462543 (.inl none) hi r (w456002 M c) = w456002 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show w238558 (.inl none) r x.1 (.inr none) *
      w970752 0 M (w144437 fun s => w238558 (.inl none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => w238558 (.inl none) r x.1 (.inr (some j))) c =
    x.1 (.inr none) * w970752 0 M (w144437 fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c
  simp [w238558, w144437]

private theorem w484786 (hi : ∀ p, (.inl none : w314970 g) ≠ .inl (some p)) (r : ℂ)
    {d : ℕ} {F : w034115 g} (hF : w912376 d F) :
    w462543 (.inl none) hi r (w874333 g F) = algebraMap ℂ _ (r ^ d) * w874333 g F := by
  obtain ⟨f, hf⟩ := hF
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨fun s => w238558 (.inl none) r x.1 (.inl s), _⟩ = r ^ d * F.1 ⟨fun s => x.1 (.inl s), x.2⟩
  rw [hf, hf]
  simp [w238558, w144437, mul_pow]
  ring

private theorem w147748 (hi : ∀ p, (.inl none : w314970 g) ≠ .inl (some p))
    (r : ℂ) (j : Fin g) (f : w722280 g) :
    w462543 (.inl none) hi r (w658798 j f) = w658798 j (w462543 (.inl none) hi r f) := by
  refine Subtype.ext (funext fun x => ?_)
  set v : w314970 g → ℂ := Pi.single (.inr (some j)) 1 with w573381
  have w745081 : ∀ u : ℂ, w238558 (.inl none) r (x.1 + u • v) = w238558 (.inl none) r x.1 + u • v := by
    intro u
    funext k
    simp only [w238558, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w573381]
    split_ifs with hk
    · subst hk
      simp
    · ring
  have hm := w034582 hi r x.2
  have hd : (w999892.w459871 (w162124 g) v (w462543 (.inl none) hi r f)).1 x =
      (w999892.w459871 (w162124 g) v f).1 ⟨w238558 (.inl none) r x.1, hm⟩ := by
    refine w999892.w521372 _ _
      (F := fun y => w999892.v973109 f (w238558 (.inl none) r y))
      (fun y => (w999892.w748008 f _).symm) x ?_
    rw [w999892.w204094]
    simp only [w745081]
    have hl : HasDerivAt (fun u : ℂ => w238558 (.inl none) r x.1 + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (w238558 (.inl none) r x.1)
    have hF : HasFDerivAt (w999892.v973109 f) (fderiv ℂ (w999892.v973109 f) (w238558 (.inl none) r x.1))
        (w238558 (.inl none) r x.1 + (0 : ℂ) • v) := by
      simpa using (w999892.w657559 f hm).hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℂ) hl
  show (2 * Real.pi * I : ℂ)⁻¹ * (w999892.w459871 (w162124 g) v f).1 ⟨_, hm⟩ =
    (2 * Real.pi * I : ℂ)⁻¹ * (w999892.w459871 (w162124 g) v (w462543 (.inl none) hi r f)).1 x
  rw [hd]


private theorem w306198 {ι R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {H : MvPolynomial ι R} {m : ℕ} (hH : H.IsHomogeneous m) (c : S) (y : ι → S) :
    MvPolynomial.aeval (fun a => c * y a) H = c ^ m * MvPolynomial.aeval y H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : (∑ i ∈ d.support, d i) = m := by
    have h := hH (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w613031.w155231 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (T : w613031 g M c B) :
    w371276 B (w907575 (g := g) M) := by
  classical
  intro G hG m
  have hi : ∀ p, (.inr none : w314970 g) ≠ .inl (some p) := fun p h => by cases h
  set y := w907575 (g := g) M with hy
  set N := G.totalDegree
  have w269974 : ∀ t : ℂ, t ≠ 0 → ∑ n ∈ Finset.range (N + 1),
      MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (w660187 g) t ^ n = 0 := by
    intro t ht
    set σ := w018269 (w462543 (.inr none) hi t).toRingHom (w932919 hi ht)
    have w553526 : ∀ b : B, σ (algebraMap B (w660187 g) b) = algebraMap B (w660187 g) b := by
      intro b
      obtain ⟨x, hx⟩ := T.mem_range b
      rw [← hx]
      exact w228700 _ _ (w900216 hi t) x
    let w843171 : w660187 g →ₐ[B] w660187 g := { σ with commutes' := w553526 }
    have w180603 : ∀ a, w843171 (y a) = algebraMap ℂ (w660187 g) t * y a := by
      intro a
      show σ (algebraMap _ _ (w456002 M a)) = _
      rw [w930775]
      show algebraMap _ _ (w462543 (.inr none) hi t (w456002 M a)) = _
      rw [w097802, map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h1 : w843171 (MvPolynomial.aeval y G) = MvPolynomial.aeval (fun a => algebraMap ℂ (w660187 g) t * y a) G := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [w180603]
    rw [hG, map_zero] at h1
    have h2 : MvPolynomial.aeval (fun a => algebraMap ℂ (w660187 g) t * y a) G = ∑ n ∈ Finset.range (N + 1),
        MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (w660187 g) t ^ n := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [w306198 (MvPolynomial.homogeneousComponent_isHomogeneous n G), mul_comm]
    exact h2.symm.trans h1.symm
  set P : Polynomial (w660187 g) := ∑ n ∈ Finset.range (N + 1),
    Polynomial.monomial n (MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G)) with hP
  have w432456 : (algebraMap ℂ (w660187 g)) '' {t | t ≠ 0} ⊆ {x | P.IsRoot x} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact w269974 t ht
  have hinf : ((algebraMap ℂ (w660187 g)) '' {t : ℂ | t ≠ 0}).Infinite :=
    Set.Infinite.image (fun _ _ _ _ h => (algebraMap ℂ (w660187 g)).injective h)
      (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono w432456)
  by_cases hm : m ≤ N
  · have h := congrArg (fun p : Polynomial (w660187 g) => p.coeff m) hP0
    simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_of_le hm] using h
  · rw [MvPolynomial.homogeneousComponent_eq_zero (φ := G) (n := m) (by omega), map_zero]

private def w030968 (α : Fin g → ℝ) (β : Fin g → ℂ) (x : w594081 g → ℂ) : w314970 g → ℂ :=
  Sum.elim x fun o => o.elim (x none * w745677 (w144437 x) β α)
    fun j => (w144437 x *ᵥ fun k => (α k : ℂ)) j + β j

private theorem w156619 (α : Fin g → ℝ) (β : Fin g → ℂ) : ContDiff ℂ ∞ (w030968 α β) := by
  refine contDiff_pi.2 fun k => ?_
  rcases k with s | _ | j
  · exact contDiff_apply ℂ ℂ s
  · have h : (fun x : w594081 g → ℂ => w030968 α β x (.inr none)) = fun x => x none *
        exp (Real.pi * I * ∑ p, x (some p) * (2 * ((α p.1.1 : ℂ) * α p.1.2)) +
          2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ β)) := by
      funext x
      simp only [w030968, Sum.elim_inr, Option.elim, w745677, w144437, w888679]
    rw [h]
    fun_prop
  · have h : (fun x : w594081 g → ℂ => w030968 α β x (.inr (some j))) = fun x =>
        ∑ k, (∑ p, x (some p) * w629181 p j k) * (α k : ℂ) + β j := by
      funext x
      simp [w030968, w144437, w708874, Matrix.mulVec, dotProduct, Matrix.sum_apply]
    rw [h]
    fun_prop

private theorem w726688 (α : Fin g → ℝ) (β : Fin g → ℂ) :
    Set.MapsTo (w030968 α β) (w144373 g) (w162124 g) := fun _ hx => hx

private def w278608 (α : Fin g → ℝ) (β : Fin g → ℂ) : w722280 g →ₐ[ℂ] w034115 g :=
  w999892.v576004 (w030968 α β) (w156619 α β).contDiffOn (w726688 α β)

private theorem w304455 (α : Fin g → ℝ) (β : Fin g → ℂ) (F : w034115 g) :
    w278608 α β (w874333 g F) = F := rfl

private theorem w076111 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (A α : Fin g → ℝ)
    (β w : Fin g → ℂ) :
    w745677 τ β α * w909634 0 τ A (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j) =
      exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ w))) * w909634 0 τ (A + α) (fun j => β j + w j) := by
  have h1 := w396181 hτ A α (fun j => β j + w j)
  have h2 := w827930 τ β w 1 α
  rw [one_smul, mul_one] at h2
  have w379370 : (fun j => β j + w j) + τ *ᵥ (fun j => (α j : ℂ)) =
      fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j := by
    funext j
    simp only [Pi.add_apply]
    ring
  have hw : (fun j => β j + w j) = β + w := rfl
  rw [h1, w379370, hw, h2, mul_comm (w745677 τ β α) (cexp _), ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

private theorem w490473 {M : ℕ} (hM : 0 < M) (q : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * q / (8 * M ^ 2)) = w794249 M ^ n := by
  have hm : (0 : ℤ) < 8 * M ^ 2 := by positivity
  refine ⟨(q % (8 * M ^ 2)).toNat, ?_⟩
  have hq : (q : ℂ) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ) := by
    have h0 : (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) = ((q % (8 * M ^ 2) : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg q hm.ne')]
    rw [h0]
    have h := Int.emod_add_mul_ediv q (8 * M ^ 2)
    exact_mod_cast h.symm
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [w794249, ← Complex.exp_nat_mul, hq]
  have he : 2 * Real.pi * I * ((((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ)) /
      (8 * M ^ 2) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) +
        ((q / (8 * M ^ 2) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem w450100 {M : ℕ} (hM : 0 < M) (a' b' : Fin g → ℤ)
    (a : w935068 g M) : ∃ (c : w935068 g M) (n : ℕ),
      (∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((a.1 j : ℕ) : ℤ) + a' j [ZMOD M] ∧
        ((c.2 j : ℕ) : ℤ) ≡ ((a.2 j : ℕ) : ℤ) + b' j [ZMOD M]) ∧
      w278608 (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) (w456002 M a) =
        algebraMap ℂ (w034115 g) (w794249 M ^ n) * w252331 M c := by
  obtain ⟨c, k, hc, hθ⟩ := w993475 hM (fun j => ((a.1 j : ℕ) : ℤ) + a' j)
    (fun j => ((a.2 j : ℕ) : ℤ) + b' j)
  set S : ℤ := ∑ j, a' j * ((a.2 j : ℕ) : ℤ) with hS
  obtain ⟨n, hn⟩ := w490473 hM (8 * M * k - 8 * S)
  refine ⟨c, n, hc, Subtype.ext (funext fun x => ?_)⟩
  set α : Fin g → ℝ := fun j => (a' j : ℝ) / M with hα
  set β : Fin g → ℂ := fun j => (b' j : ℂ) / M with hβ
  set τ := w144437 x.1 with w357142
  have hτ : τ.IsSymm := x.2.1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  show x.1 none * w745677 τ β α *
      w970752 0 M τ ((1 : ℂ) • fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j) a =
    w794249 M ^ n * (x.1 none * w970752 0 M τ 0 c)
  rw [one_smul]
  show x.1 none * w745677 τ β α * w909634 0 τ (fun j => ((a.1 j : ℕ) : ℝ) / M)
      (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + ((a.2 j : ℕ) : ℂ) / M) = _
  rw [mul_assoc, w076111 hτ]
  have hA : (fun j => ((a.1 j : ℕ) : ℝ) / M) + α = fun j => ((((a.1 j : ℕ) : ℤ) + a' j : ℤ) : ℝ) / M := by
    funext j
    simp only [Pi.add_apply, hα]
    push_cast
    ring
  have hB : (fun j => β j + ((a.2 j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((((a.2 j : ℕ) : ℤ) + b' j : ℤ) : ℂ) / M := by
    funext j
    simp only [hβ, Pi.zero_apply]
    push_cast
    ring
  have w425588 := hθ 0 τ 0
  beta_reduce at w425588
  rw [hA, hB, w425588, w970752]
  have hX : (fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M) = (S : ℂ) / M ^ 2 := by
    simp only [dotProduct, hα, hS]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hζ : exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M)))) *
      exp (2 * Real.pi * I / M) ^ k = exp (2 * Real.pi * I * ((8 * M * k - 8 * S : ℤ) : ℂ) / (8 * M ^ 2)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hX]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hn, ← hζ]
  ring

private theorem w387302 {ι B : Type} [CommRing B] [Algebra B (w660187 g)]
    (hB : ∀ b : B, algebraMap B (w660187 g) b ∈ (w415910 g).range) (G : MvPolynomial ι B) :
    ∃ q : w034115 g, q ≠ 0 ∧ ∃ H : MvPolynomial ι (w034115 g), ∀ w : ι → w722280 g,
      w837711 g q * MvPolynomial.aeval (fun a => algebraMap (w722280 g) (w660187 g) (w a)) G =
        algebraMap (w722280 g) (w660187 g) (MvPolynomial.eval₂ (w874333 g).toRingHom w H) := by
  classical
  choose x hx using hB
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (w034115 g)) G.support
    (fun d => x (G.coeff d))
  have hq' : ∀ d ∈ G.support, ∃ r : w034115 g,
      algebraMap (w034115 g) (FractionRing (w034115 g)) r =
        algebraMap (w034115 g) (FractionRing (w034115 g)) q * x (G.coeff d) := by
    intro d hd
    obtain ⟨r, hr⟩ := RingHom.mem_rangeS.1 (hq d hd)
    exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
  choose p hp using hq'
  refine ⟨q, nonZeroDivisors.ne_zero q.2,
    ∑ d ∈ G.support.attach, MvPolynomial.monomial d.1 (p d.1 d.2), fun w => ?_⟩
  have hcoeff : ∀ d (hd : d ∈ G.support), w837711 g q * algebraMap B (w660187 g) (G.coeff d) =
      algebraMap (w722280 g) (w660187 g) (w874333 g (p d hd)) := by
    intro d hd
    rw [← hx, ← w072460, ← w894224, ← w894224, ← map_mul,
      hp d hd]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.mul_sum, MvPolynomial.eval₂_sum, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial, ← mul_assoc, hcoeff d.1 d.2, map_mul,
    map_finsuppProd]
  simp only [map_pow]
  rfl

private theorem w836579 {ι B : Type} [CommRing B] [Algebra B (w660187 g)]
    (hinj : Function.Injective (algebraMap B (w660187 g)))
    (hB : ∀ b : B, algebraMap B (w660187 g) b ∈ (w415910 g).range)
    (ψ : w722280 g →+* w034115 g) (hψ : ∀ F, ψ (w874333 g F) = F) (v : ι → w722280 g) (y : ι → B)
    (hy : ∀ a, algebraMap B (w660187 g) (y a) = w837711 g (ψ (v a))) (G : MvPolynomial ι B)
    (hG : MvPolynomial.aeval (fun a => algebraMap (w722280 g) (w660187 g) (v a)) G = 0) :
    MvPolynomial.aeval y G = 0 := by
  obtain ⟨q, hq, H, hH⟩ := w387302 hB G
  have h1 : MvPolynomial.eval₂ (w874333 g).toRingHom v H = 0 := by
    apply IsFractionRing.injective (w722280 g) (w660187 g)
    rw [← hH, hG, mul_zero, map_zero]
  have hc : ψ.comp (w874333 g).toRingHom = RingHom.id _ := RingHom.ext hψ
  have h2 : MvPolynomial.eval₂ (RingHom.id _) (fun a => ψ (v a)) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left ψ (w874333 g).toRingHom v H
    rw [h1, map_zero, hc] at h
    exact h.symm
  have h3 := hH fun a => w874333 g (ψ (v a))
  have h4 : MvPolynomial.eval₂ (w874333 g).toRingHom (fun a => w874333 g (ψ (v a))) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left (w874333 g).toRingHom (RingHom.id _) (fun a => ψ (v a)) H
    rw [h2, map_zero, RingHom.comp_id] at h
    exact h.symm
  rw [h4, map_zero] at h3
  apply hinj
  show Algebra.ofId B (w660187 g) (MvPolynomial.aeval y G) = algebraMap B (w660187 g) 0
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_zero]
  have hy' : (fun a => Algebra.ofId B (w660187 g) (y a)) =
      fun a => algebraMap (w722280 g) (w660187 g) (w874333 g (ψ (v a))) := funext hy
  rw [hy']
  exact (mul_eq_zero.1 h3).resolve_left ((map_ne_zero_iff _ (w116852 (g := g))).2 hq)

private theorem w971341 {M : ℕ} {c t : w935068 g M}
    (h : ∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((t.1 j : ℕ) : ℤ) [ZMOD M] ∧ ((c.2 j : ℕ) : ℤ) ≡ ((t.2 j : ℕ) : ℤ) [ZMOD M]) :
    c = t := by
  have key : ∀ u v : Fin M, ((u : ℕ) : ℤ) ≡ ((v : ℕ) : ℤ) [ZMOD M] → u = v := fun u v huv =>
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 huv) u.2 v.2)
  exact Prod.ext (funext fun j => key _ _ (h j).1) (funext fun j => key _ _ (h j).2)

private theorem w491495 (M : ℕ) (hM : 0 < M) : w794249 M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [w794249, ← Complex.exp_nat_mul]
  push_cast
  rw [show (8 * (M : ℂ) ^ 2) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

theorem w613031.w742584 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (hM : 0 < M) (T : w613031 g M c B)
    (a₀ t : w935068 g M) :
    ∃ (s : Algebra.adjoin B (Set.range (w907575 (g := g) M)) →ₐ[B] B) (u : Bˣ),
      s ⟨w907575 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ = u * T.null t := by
  classical
  set a' : Fin g → ℤ := fun j => ((t.1 j : ℕ) : ℤ) - ((a₀.1 j : ℕ) : ℤ) with ha'
  set b' : Fin g → ℤ := fun j => ((t.2 j : ℕ) : ℤ) - ((a₀.2 j : ℕ) : ℤ) with hb'
  choose e n he hψ using fun a => w450100 (g := g) hM a' b' a
  set ψ := w278608 (g := g) (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) with w712321
  set y' : w935068 g M → B := fun a => T.root ^ n a * T.null (e a) with hy'
  have w107972 : ∀ a, algebraMap B (w660187 g) (y' a) = w837711 g (ψ.toRingHom (w456002 M a)) := by
    intro a
    simp only [hy', map_mul, map_pow, T.w023219, T.w332612]
    show _ = w837711 g (ψ (w456002 M a))
    rw [hψ a, map_mul, AlgHom.commutes, map_pow]
  set f := MvPolynomial.aeval (R := B) (w907575 (g := g) M) with hf
  have w441061 : ∀ G ∈ RingHom.ker f, MvPolynomial.aeval y' G = 0 := fun G hG =>
    w836579 T.injective T.mem_range ψ.toRingHom (fun F => rfl) (w456002 M) y' w107972 G
      (RingHom.mem_ker.1 hG)
  have w432456 : IsUnit T.root := by
    refine IsUnit.of_pow_eq_one (n := 8 * M ^ 2) (T.injective ?_) (by positivity)
    rw [map_pow, T.w023219, ← map_pow, w491495 M hM, map_one, map_one]
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) (MvPolynomial.aeval y') w441061).comp
    ((Ideal.quotientKerEquivRange f).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B _)).toAlgHom),
    (w432456.pow (n a₀)).unit, ?_⟩
  have ht : e a₀ = t := by
    refine w971341 fun j => ⟨?_, ?_⟩
    · have h := (he a₀ j).1
      rwa [ha', add_sub_cancel] at h
    · have h := (he a₀ j).2
      rwa [hb', add_sub_cancel] at h
  have hsymm : (Ideal.quotientKerEquivRange f).symm ⟨w907575 M a₀, ⟨MvPolynomial.X a₀, by simp [hf]⟩⟩ =
      Ideal.Quotient.mk _ (MvPolynomial.X a₀) := by
    rw [AlgEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp [Ideal.quotientKerEquivRange, hf]
  simp only [AlgHom.comp_apply]
  have hr : (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B (w907575 (g := g) M))).toAlgHom
      ⟨w907575 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ =
        ⟨w907575 M a₀, ⟨MvPolynomial.X a₀, by simp⟩⟩ := rfl
  rw [hr]
  erw [hsymm]
  show MvPolynomial.aeval y' (MvPolynomial.X a₀) = _
  rw [MvPolynomial.aeval_X]
  simp [hy', ht]

theorem w130503 (g : ℕ) : ∃ σ : w660187 g →+* w660187 g,
    (∀ (M : ℕ) (a : w935068 g M), σ (w907575 M a) = w907575 M a) ∧
    (∀ (j : Fin g) (f : w660187 g), σ (w895158 j f) = w895158 j (σ f)) ∧
    ∀ (d : ℕ) (F : w034115 g), w912376 d F → σ (w837711 g F) = 2 ^ d * w837711 g F := by
  have hi : ∀ p, (.inl none : w314970 g) ≠ .inl (some p) := fun p h => by cases h
  have hinj := w932919 hi (two_ne_zero (α := ℂ))
  refine ⟨w018269 (w462543 (.inl none) hi 2).toRingHom hinj, fun M a => ?_, fun j f => ?_,
    fun d F hF => ?_⟩
  · show w018269 _ _ (algebraMap (w722280 g) (w660187 g) (w456002 M a)) =
      algebraMap (w722280 g) (w660187 g) (w456002 M a)
    rw [w930775]
    exact congrArg _ (w046529 hi 2 M a)
  · exact w681990 _ _ j (w147748 hi 2 j) f
  · rw [w072460, w930775]
    show algebraMap (w722280 g) (w660187 g) (w462543 (.inl none) hi 2 (w874333 g F)) = _
    rw [w484786 hi 2 hF, map_mul, ← IsScalarTower.algebraMap_apply, map_pow, map_ofNat]

end w439130.w611278
