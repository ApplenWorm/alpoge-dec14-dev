import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
variable {g : ℕ}

private lemma w764602 {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S) :
    DifferentiableOn ℂ (fun t => (A t).det) S := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => h _ _)

private lemma w143866 {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S)
    (hd : ∀ t ∈ S, (A t).det ≠ 0) (i j : n) :
    DifferentiableOn ℂ (fun t => (A t)⁻¹ i j) S := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((w764602 h).inv hd).mul (w764602 fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact h _ _

private lemma w271710 (w362824 : w939296) {τ₀ τ : w300491 g} (h₀ : τ₀ ∈ w499241 g) (h : τ ∈ w499241 g) :
    (τ - w199037 τ₀).det ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := w362824 g τ₀ h₀
  have hd := (h2 _ (h1 τ h).1).2.2
  have heq : (τ₀ - w199037 τ₀)⁻¹ + co τ₀ τ = (τ - w199037 τ₀)⁻¹ := by
    unfold co; abel
  rw [heq, Matrix.det_nonsing_inv] at hd
  intro h0
  rw [h0, Ring.inverse_zero] at hd
  exact hd rfl

private def w406007 {m : ℕ} (b : Fin m → w300491 g) (c : Fin m → ℂ) : w300491 g := ∑ k, c k • b k

private def w535377 (τ₀ : w300491 g) (W : w662671 g ℂ) (s : w300491 g) : w300491 g :=
  w805591 τ₀ * (1 - w596062 τ₀ s) * v987712 W (v665522 τ₀ + (2 : ℂ) • w596062 τ₀ s) * (1 + w596062 τ₀ s) * w073643 τ₀

private lemma w546729 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : w662671 g R) (Y : v460876 g R) :
    (v987712 v Y).map f = v987712 (v.map f) (Y.map f) := by
  ext i j
  simp [v987712, map_sum, map_mul]

private lemma w619441 {m : ℕ} (τ₀ : w300491 g) (b : Fin m → w300491 g) :
    ∃ E : Fin g × Fin g → MvPolynomial (((w613553 g × w613553 g) × (w613553 g × w613553 g)) ⊕ Fin m) ℂ,
      ∀ (W : w662671 g ℂ) (c : Fin m → ℂ) (p : Fin g × Fin g),
        eval (Sum.elim (fun q => W q.1 q.2) c) (E p) = w535377 τ₀ W (w406007 b c) p.1 p.2 := by
  classical
  let w145145 : ℂ →+* MvPolynomial (((w613553 g × w613553 g) × (w613553 g × w613553 g)) ⊕ Fin m) ℂ := C
  let w785456 := ∑ k, (X (Sum.inr k) : MvPolynomial (((w613553 g × w613553 g) × (w613553 g × w613553 g)) ⊕ Fin m) ℂ) • (b k).map w145145
  let w947365 := (w073643 (w199037 τ₀)).map w145145 * w785456 * (w805591 (w199037 τ₀)).map w145145
  let WP : w662671 g (MvPolynomial (((w613553 g × w613553 g) × (w613553 g × w613553 g)) ⊕ Fin m) ℂ) :=
    Matrix.of fun a b => X (Sum.inl (a, b))
  let w568150 := (w805591 τ₀).map w145145 * (1 - w947365) * v987712 WP ((v665522 τ₀).map w145145 + w145145 2 • w947365) * (1 + w947365) * (w073643 τ₀).map w145145
  refine ⟨fun p => w568150 p.1 p.2, fun W c p => ?_⟩
  have hC : ∀ {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ),
      (A.map w145145).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = A := by
    intro a b _ _ A; ext i j; simp [w145145]
  have hs : w785456.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = w406007 b c := by
    ext i j
    simp [w785456, w406007, w145145, Matrix.sum_apply]
  have hxi : w947365.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = w596062 τ₀ (w406007 b c) := by
    simp only [w947365, Matrix.map_mul, hC, hs, w596062]
  have hW : WP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = W := by ext a b; simp [WP]
  have key : w568150.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = w535377 τ₀ W (w406007 b c) := by
    have hx : ∀ i j, eval (Sum.elim (fun q => W q.1 q.2) c) (w947365 i j) = w596062 τ₀ (w406007 b c) i j :=
      fun i j => by rw [← hxi]; rfl
    have h1 : (1 - w947365).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 - w596062 τ₀ (w406007 b c) := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hxi]
    have h2 : (1 + w947365).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 + w596062 τ₀ (w406007 b c) := by
      rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, hxi]
    have h3 : ((v665522 τ₀).map w145145 + w145145 2 • w947365).map (eval (Sum.elim (fun q => W q.1 q.2) c)) =
        v665522 τ₀ + (2 : ℂ) • w596062 τ₀ (w406007 b c) := by
      ext i j; simp [w145145, hx]
    simp only [w568150, w535377, Matrix.map_mul, hC, w546729, hW, h1, h2, h3]
  show eval _ (w568150 p.1 p.2) = _
  rw [← key]; rfl

private lemma w514683 (W : w662671 g ℂ) (Y Z : v460876 g ℂ) : v987712 W (Y + Z) = v987712 W Y + v987712 W Z := by
  ext i j
  simp [v987712, mul_add, Finset.sum_add_distrib]

private lemma w217160 (W : w662671 g ℂ) (e : ℂ) (Y : v460876 g ℂ) : v987712 W (e • Y) = e • v987712 W Y := by
  ext i j
  simp [v987712, Finset.mul_sum, mul_left_comm]

private lemma w150939 (τ₀ s : w300491 g) (e : ℂ) : w596062 τ₀ (e • s) = e • w596062 τ₀ s := by
  simp [w596062, Matrix.mul_smul, Matrix.smul_mul]

private lemma w057502 (τ₀ : w300491 g) (W : w662671 g ℂ) (s : w300491 g) (e : ℂ) :
    w535377 τ₀ W (e • s) = w805591 τ₀ * v987712 W (v665522 τ₀) * w073643 τ₀ +
      e • (w805591 τ₀ * ((2 : ℂ) • v987712 W (w596062 τ₀ s) + v987712 W (v665522 τ₀) * w596062 τ₀ s - w596062 τ₀ s * v987712 W (v665522 τ₀)) *
        w073643 τ₀) +
      e ^ 2 • (w805591 τ₀ * ((2 : ℂ) • v987712 W (w596062 τ₀ s) * w596062 τ₀ s - w596062 τ₀ s * ((2 : ℂ) • v987712 W (w596062 τ₀ s)) -
        w596062 τ₀ s * v987712 W (v665522 τ₀) * w596062 τ₀ s) * w073643 τ₀) +
      e ^ 3 • (w805591 τ₀ * (-(w596062 τ₀ s * ((2 : ℂ) • v987712 W (w596062 τ₀ s)) * w596062 τ₀ s)) * w073643 τ₀) := by
  simp only [w535377, w150939, w514683, w217160]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
    smul_smul, smul_add, smul_sub, smul_neg]
  module

private lemma w033995 (τ₀ : w300491 g) (W : w662671 g ℂ) (s : w300491 g) (i j : Fin g) :
    HasDerivAt (fun e : ℂ => w535377 τ₀ W (e • s) i j)
      ((w805591 τ₀ * ((2 : ℂ) • v987712 W (w596062 τ₀ s) + v987712 W (v665522 τ₀) * w596062 τ₀ s - w596062 τ₀ s * v987712 W (v665522 τ₀)) *
        w073643 τ₀) i j) 0 := by
  simp_rw [w057502]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set b := (w805591 τ₀ * ((2 : ℂ) • v987712 W (w596062 τ₀ s) + v987712 W (v665522 τ₀) * w596062 τ₀ s - w596062 τ₀ s * v987712 W (v665522 τ₀)) *
    w073643 τ₀) i j
  have h := (((hasDerivAt_const (0 : ℂ) ((w805591 τ₀ * v987712 W (v665522 τ₀) * w073643 τ₀) i j)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const b)).add ((hasDerivAt_pow 2 (0 : ℂ)).mul_const
      ((w805591 τ₀ * ((2 : ℂ) • v987712 W (w596062 τ₀ s) * w596062 τ₀ s - w596062 τ₀ s * ((2 : ℂ) • v987712 W (w596062 τ₀ s)) -
        w596062 τ₀ s * v987712 W (v665522 τ₀) * w596062 τ₀ s) * w073643 τ₀) i j))).add
    ((hasDerivAt_pow 3 (0 : ℂ)).mul_const
      ((w805591 τ₀ * (-(w596062 τ₀ s * ((2 : ℂ) • v987712 W (w596062 τ₀ s)) * w596062 τ₀ s)) * w073643 τ₀) i j))
  convert h using 1
  · funext e
    simp
  · simp

private lemma w057495 {m : ℕ} (A₀ : w300491 g) (b : Fin m → w300491 g) (c : Fin m → ℂ) :
    (A₀.map (MvPolynomial.C : ℂ → MvPolynomial (Fin m) ℂ) +
        ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C).map (eval c) =
      A₀ + w406007 b c := by
  ext i j
  simp [w406007, Matrix.sum_apply, map_sum]

private lemma w284047 {m : ℕ} (A₀ B : w300491 g) (b : Fin m → w300491 g) (p : Fin g × Fin g) :
    ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), ∀ c : Fin m → ℂ, (A₀ + w406007 b c).det ≠ 0 →
      P.map (eval c) ≠ 0 ∧ (P.map (eval c)).eval ((B + (A₀ + w406007 b c)⁻¹) p.1 p.2) = 0 := by
  set AP : Matrix (Fin g) (Fin g) (MvPolynomial (Fin m) ℂ) :=
    A₀.map MvPolynomial.C + ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C
  refine ⟨Polynomial.C AP.det * Polynomial.X -
    Polynomial.C (AP.det * MvPolynomial.C (B p.1 p.2) + AP.adjugate p.1 p.2), fun c hc => ?_⟩
  have w428092 : AP.map (eval c) = A₀ + w406007 b c := w057495 A₀ b c
  have w557112 : eval c AP.det = (A₀ + w406007 b c).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, w428092]
  have hadj : eval c (AP.adjugate p.1 p.2) = (A₀ + w406007 b c).adjugate p.1 p.2 := by
    rw [← w428092, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  constructor
  · intro h0
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h0
    simp [Polynomial.coeff_C, w557112] at h1
    exact hc h1
  · rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [map_add, map_mul, w557112, hadj, MvPolynomial.eval_C]
    simp only [Matrix.add_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    field_simp
    ring
end w810138

open Matrix Complex MvPolynomial w810138 in
theorem w810138.w231670.w737235 : w810138.w939296 → w810138.w438664 → w810138.w080348 → w810138.w491145 → w810138.w240694 → w810138.w670964 → w810138.v999912 := by
  intro w362824 w566668 w688367 w870377 w653481 w070245 g 𝔥 𝔩 N v τ w hτ hw hrk hw0 w573381 hadm w504272 w691869
  classical
  set τ₀ := τ 0 with w242663
  have h₀ : τ₀ ∈ w499241 g := hadm.1
  obtain ⟨w734129, w036863, w448073, -⟩ := w362824 g τ₀ h₀
  obtain ⟨w952903, w028350, w424751⟩ := w070245 g τ₀ h₀
  have hsym : ∀ s ∈ slice 𝔩 τ₀, s.IsSymm := fun s hs => (((w566668 g τ₀ h₀).2.2.2 𝔩 w504272).1 s).1 hs |>.1
  set m := Module.finrank ℂ (slice 𝔩 τ₀)
  let b := Module.finBasis ℂ (slice 𝔩 τ₀)
  let bv : Fin m → w300491 g := fun k => (b k : w300491 g)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  let c : ℂ → Fin m → ℂ := fun t => φ (co τ₀ (τ t))
  have hsg : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ w499241 g := fun t ht => (w691869 t ht).1.1
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, co τ₀ (τ t) ∈ slice 𝔩 τ₀ :=
    fun t ht => (w688367 g 𝔩 τ₀ w504272 (τ t) (hsg t ht)).1 (w691869 t ht).1
  have w469546 : ∀ x ∈ slice 𝔩 τ₀, w406007 bv (φ x) = x := by
    intro x hx
    have h1 : φ x = b.equivFun ⟨x, hx⟩ := LinearMap.congr_fun hφ ⟨x, hx⟩
    rw [h1]
    have h2 := congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2
  have hct : ∀ t ∈ Metric.ball (0 : ℂ) 1, w406007 bv (c t) = co τ₀ (τ t) :=
    fun t ht => w469546 _ (hmem t ht)
  have hc0 : c 0 = 0 := by simp [c, ← w242663, w448073]
  have hc : w750543 c := by
    intro k
    have hrep : ∀ t, c t k = ∑ i, ∑ j, co τ₀ (τ t) i j * φ (Matrix.single i j 1) k := by
      intro t
      conv_lhs => rw [show c t = φ (co τ₀ (τ t)) from rfl, Matrix.matrix_eq_sum_single (co τ₀ (τ t))]
      simp only [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Matrix.single i j (co τ₀ (τ t) i j) = co τ₀ (τ t) i j • Matrix.single i j (1 : ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hrep]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
    refine DifferentiableOn.mul ?_ (differentiableOn_const _)
    simp only [co, Matrix.sub_apply]
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    refine w143866 (A := fun t => τ t - w199037 τ₀) (fun a b' => ?_)
      (fun t ht => w271710 w362824 h₀ (hsg t ht)) i j
    simp only [Matrix.sub_apply]
    exact (hτ (a, b')).sub (differentiableOn_const _)
  obtain ⟨E, hE⟩ := w619441 τ₀ bv
  have w553300 : ∀ p, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (w536605 w t) (c t)) (E p) = 0 := by
    intro p t ht
    have hd := w734129 (τ t) (hsg t ht)
    have hk : w746031 (w t) (w840275 τ₀ (co τ₀ (τ t))) := by rw [hd.2]; exact (w691869 t ht).2
    have h0 := w028350 _ hd.1 (w t) hk
    rw [show w536605 w t = fun q => w t q.1 q.2 from rfl, hE, hct t ht]
    simp only [w535377, h0, Matrix.zero_apply]
  let L : (Fin m → ℂ) →ₗ[ℂ] w300491 g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hL : ∀ y, L y = w406007 bv y := by
    intro y
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply,
      Submodule.coe_sum, Submodule.coe_smul, Submodule.subtype_apply]
    rfl
  let U : Submodule ℂ (Fin m → ℂ) := (slice 𝔥 τ₀).comap L
  have w197245 : ∀ y, (∀ p, deriv (fun e : ℂ => eval (Sum.elim (w536605 w 0) (c 0 + e • y)) (E p)) 0 = 0) →
      y ∈ U := by
    intro y hy
    set s := w406007 bv y with hs
    have w721173 : s ∈ slice 𝔩 τ₀ := by rw [hs, ← hL]; exact (b.equivFun.symm y).2
    set W : w662671 g ℂ := v.map (Int.cast : ℤ → ℂ)
    have w990265 : ∀ p : Fin g × Fin g, (fun e : ℂ => eval (Sum.elim (w536605 w 0) (c 0 + e • y)) (E p)) =
        fun e => w535377 τ₀ W (e • s) p.1 p.2 := by
      intro p; funext e
      rw [show w536605 w 0 = fun q => w 0 q.1 q.2 from rfl, hE, hc0, zero_add, hw0]
      congr 2
      simp [w406007, hs, Finset.smul_sum, smul_smul]
    have hD : w805591 τ₀ * ((2 : ℂ) • v987712 W (w596062 τ₀ s) + v987712 W (v665522 τ₀) * w596062 τ₀ s - w596062 τ₀ s * v987712 W (v665522 τ₀)) *
        w073643 τ₀ = 0 := by
      ext i j
      have := hy (i, j)
      rw [w990265, (w033995 τ₀ W s i j).deriv] at this
      simpa using this
    have happ := (w424751 𝔥 N v hadm w573381).1
    have hinner : (2 : ℂ) • v987712 W (w596062 τ₀ s) + v987712 W (v665522 τ₀) * w596062 τ₀ s - w596062 τ₀ s * v987712 W (v665522 τ₀) =
        (2 : ℂ) • (v987712 W (w596062 τ₀ s) - (N : ℂ) • w596062 τ₀ s) := by
      rw [happ, Matrix.smul_mul, Matrix.mul_smul, (w952903 s).1, (w952903 s).2, smul_sub]
      module
    rw [hinner, Matrix.mul_smul, Matrix.smul_mul] at hD
    have hD' : w805591 τ₀ * (v987712 W (w596062 τ₀ s) - (N : ℂ) • w596062 τ₀ s) * w073643 τ₀ = 0 :=
      (smul_eq_zero.mp hD).resolve_left two_ne_zero
    show L y ∈ slice 𝔥 τ₀
    rw [hL]
    exact (w424751 𝔥 N v hadm w573381).2 s (hsym s w721173) hD'
  have hU : Module.finrank ℂ U = Module.finrank ℂ ↥(slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀) := by
    have h1 : U = ((slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype).comap b.equivFun.symm.toLinearMap := by
      simp only [U, L, Submodule.comap_comp]
    have h2 : (slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype =
        (slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype := by
      ext x; simp
    rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq, h2]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have w449370 : w890648 (1 + Module.finrank ℂ U) c := w870377 _ (Fin g × Fin g) m 1 (w536605 w) c E U hw hc hrk w553300 w197245
  rw [← hU]
  refine (w653481 (Fin m) (Fin g × Fin g) (1 + Module.finrank ℂ U) c (w536605 τ) hc hτ w449370).2 fun p => ?_
  obtain ⟨P, hP⟩ := w284047 ((τ₀ - w199037 τ₀)⁻¹) (w199037 τ₀) bv p
  have w926297 : ∀ t ∈ Metric.ball (0 : ℂ) 1, ((τ₀ - w199037 τ₀)⁻¹ + w406007 bv (c t)).det ≠ 0 ∧
      w536605 τ t p = (w199037 τ₀ + ((τ₀ - w199037 τ₀)⁻¹ + w406007 bv (c t))⁻¹) p.1 p.2 := by
    intro t ht
    have hd := w734129 (τ t) (hsg t ht)
    rw [hct t ht]
    refine ⟨(w036863 _ hd.1).2.2, ?_⟩
    conv_lhs => rw [show w536605 τ t p = τ t p.1 p.2 from rfl, ← hd.2]
    rfl
  refine ⟨P, ⟨0, Metric.mem_ball_self one_pos, (hP _ (w926297 0 (Metric.mem_ball_self one_pos)).1).1⟩,
    fun t ht => ?_⟩
  rw [(w926297 t ht).2]
  exact (hP _ (w926297 t ht).1).2
