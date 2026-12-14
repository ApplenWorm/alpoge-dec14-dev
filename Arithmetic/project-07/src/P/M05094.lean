module
public import P.M48012

@[expose] public section

noncomputable section
namespace w387988.w897473
open Finset

namespace w147383

def w312160 {A : Type} [CommRing A] [Algebra ℚ A] (f : A → A) (w081924 : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℚ A A where
  toFun := f
  map_add' := w081924
  map_smul' q a := by simpa using map_rat_smul (AddMonoidHom.mk' f w081924) q a
  map_one_eq_zero' := by
    have h := hmul 1 1
    simp only [mul_one] at h
    linear_combination -h
  leibniz' a b := by simp [hmul, smul_eq_mul]

def w796729 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (q : MvPolynomial M E) : MvPolynomial M E' :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (f (q.coeff β))

lemma w772532 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (q : MvPolynomial M E)
    (β : M →₀ ℕ) : (w796729 f q).coeff β = f (q.coeff β) := by
  classical
  rw [w796729, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hβ
  · rfl
  · rw [not_not.mp hβ, h]

lemma w780826 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (β : M →₀ ℕ) (c : E) :
    w796729 f (MvPolynomial.monomial β c) = MvPolynomial.monomial β (f c) := by
  classical
  ext β'
  rw [w772532 f h, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact h

lemma w385031 {M E E' E'' : Type} [CommRing E] [CommRing E'] [CommRing E''] (f : E → E') (h : f 0 = 0)
    (g : E' → E'') (h' : g 0 = 0) (q : MvPolynomial M E) : w796729 g (w796729 f q) = w796729 (g ∘ f) q := by
  ext β
  rw [w772532 g h', w772532 f h, w772532 (g ∘ f) (by simp [h, h'])]
  rfl

lemma w658178 {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (q : MvPolynomial M E) :
    w669333 D q = ∑ i, MvPolynomial.X i * w796729 (D i) q :=
  rfl

section Step
variable {E M : Type} [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E)
  (δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E)) (hδ : ∀ q, δ q = w669333 (fun i => D i) q)
include hδ

lemma w531326 (c : E) : δ (MvPolynomial.C c) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i c) := by
  rw [hδ, w658178]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MvPolynomial.monomial_zero', w780826 _ (map_zero (D i)), MvPolynomial.monomial_zero']

lemma w064124 (j : M) : δ (MvPolynomial.X j) = 0 := by
  rw [hδ, w658178]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : w796729 (D i) (MvPolynomial.X j : MvPolynomial M E) = 0 := by
    rw [show (MvPolynomial.X j : MvPolynomial M E) = MvPolynomial.monomial (Finsupp.single j 1) 1 from rfl,
      w780826 _ (map_zero (D i)), Derivation.map_one_eq_zero, MvPolynomial.monomial_zero]
  rw [h0, mul_zero]

end Step

section Mat
variable {O R₀ ι M : Type} [CommRing O] [CommRing R₀] [Fintype ι] [DecidableEq ι]

def w754141 (φ : O →+* Matrix ι ι R₀) : MvPolynomial M O →+* Matrix ι ι (MvPolynomial M R₀) :=
  AddMonoidAlgebra.liftNCRingHom ((MvPolynomial.C : R₀ →+* MvPolynomial M R₀).mapMatrix.comp φ)
    ((Matrix.scalar ι : MvPolynomial M R₀ →+* _).toMonoidHom.comp (MvPolynomial.monomialOneHom R₀ M))
    (fun _ _ => (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).symm)

lemma w710940 (φ : O →+* Matrix ι ι R₀) (q : MvPolynomial M O) (a b : ι) :
    w754141 φ q a b = w796729 (fun o => φ o a b) q := by
  induction q using MvPolynomial.induction_on' with
  | monomial u o =>
    rw [w780826 _ (by simp), ← MvPolynomial.single_eq_monomial]
    simp [w754141, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [show MvPolynomial.monomialOneHom R₀ M (Multiplicative.ofAdd u) = MvPolynomial.monomial u 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one]
  | add p q hp hq =>
    rw [map_add, Matrix.add_apply, hp, hq]
    have hz : (fun o : O => φ o a b) 0 = 0 := by simp
    ext β
    simp [w772532 (fun o : O => φ o a b) hz]

lemma w752865 (φ : O →+* Matrix ι ι R₀) (i : M) (q : MvPolynomial M O) (a b : ι) :
    w754141 φ (MvPolynomial.X i * q) a b = MvPolynomial.X i * w754141 φ q a b := by
  have hX : w754141 φ (MvPolynomial.X i) = Matrix.scalar ι (MvPolynomial.X i) := by
    rw [show (MvPolynomial.X i : MvPolynomial M O) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      ← MvPolynomial.single_eq_monomial]
    simp only [w754141, AddMonoidAlgebra.liftNCRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rfl
  rw [map_mul, hX, Matrix.scalar_apply, Matrix.diagonal_mul]

lemma w161843 (φ : O →+* Matrix ι ι R₀) (o : O) (a b : ι) :
    w754141 (M := M) φ (MvPolynomial.C o) a b = MvPolynomial.C (φ o a b) := by
  rw [w710940, ← MvPolynomial.monomial_zero', w780826 _ (by simp), MvPolynomial.monomial_zero']

lemma w415496 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (I : Ideal R) (A B : Matrix n n R)
    (h : ∀ a b, A a b - B a b ∈ I) : A.det - B.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact Ideal.Quotient.eq.mpr (h a b)

end Mat

section w192698
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι M : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P) {e : ℕ} (Φ : w233111 Y e) (p : M → ι)

def w226609 (i : M) : Derivation ℚ P.L P.L :=
  w312160 (fun c => ∑ j, v688224 P (p i) j • P.pd (.inl j) c)
    (fun a b => by simp [Finset.sum_add_distrib, mul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring)

lemma w653614 (i : M) (c : P.L) : w226609 p i c = ∑ j, v688224 P (p i) j • P.pd (.inl j) c := rfl

def w013722 (i : M) : Derivation ℚ Y.E Y.E :=
  w312160 (fun g => ∑ j, v688224 P (p i) j • Y.pd (.inl j) g)
    (fun a b => by simp [Finset.sum_add_distrib, smul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, smul_add, mul_smul_comm, Finset.sum_add_distrib,
        Finset.mul_sum])

lemma w351834 (i : M) (g : Y.E) : w013722 Y p i g = ∑ j, v688224 P (p i) j • Y.pd (.inl j) g := rfl

lemma w259858 (i : M) (g : Y.E) (hg : g ∈ Φ.O) : w013722 Y p i g ∈ Φ.O :=
  Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.w050415 _ g hg) _

def w766218 (i : M) : Derivation ℚ Φ.O Φ.O :=
  w312160 (fun g => ⟨w013722 Y p i g, w259858 Y Φ p i g g.2⟩)
    (fun a b => Subtype.ext (map_add (w013722 Y p i) (a : Y.E) b))
    (fun a b => Subtype.ext (by simp))

lemma w871396 (i : M) (g : Φ.O) : (w766218 Y Φ p i g : Y.E) = w013722 Y p i g := rfl

def w738236 (a : 𝓑.v185394) : Derivation ℚ P.L P.L :=
  w312160 (v239065 P a) (map_add _) (fun a b => by simp [Derivation.leibniz, smul_eq_mul])

lemma w953495 (i : M) (g : Φ.O) (a b : Fin (𝓑.m + 1)) : Φ.mat (w766218 Y Φ p i g) a b = w226609 p i (Φ.mat g a b) := by
  have h : w766218 Y Φ p i g = ∑ j, v688224 P (p i) j • (⟨_, Φ.w050415 (.inl j) g g.2⟩ : Φ.O) := by
    apply Subtype.ext
    simp [w871396, w351834]
  rw [h, map_sum, w653614, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.smul_apply, Φ.w678673, Matrix.map_apply, smul_eq_mul]

end w192698

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P) {e : ℕ} (Φ : w233111 Y e)

lemma w428327 (q : 𝓑.v185394 ⊕ ι) : ((e : P.L) - P.x q 𝓑.t) ≠ 0 := by
  intro h
  have h1 : P.x q 𝓑.t = P.x q (e : K) := by
    rw [map_natCast]
    linear_combination -h
  have h2 : 𝓑.t = (e : K) := (P.x q).toRingHom.injective h1
  apply 𝓑.transcendental
  rw [h2, ← map_natCast (algebraMap k K) e]
  exact isAlgebraic_algebraMap _

lemma w732826 (j : 𝓑.v185394) (q : ι) (f : K) : P.pd (.inl j) (P.x (.inr q) f) = 0 := by
  rw [P.w981607]
  simp

lemma w166488 (j : 𝓑.v185394) :
    P.pd (.inl j) (v597120 P e) = -(((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ * v597120 P e) := by
  have hN : v597120 P e = ((e : P.L) - P.x (.inl j) 𝓑.t) * ∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t) :=
    (Finset.mul_prod_erase _ _ (mem_univ j)).symm
  have w220781 : P.pd (.inl j) (∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t)) = 0 := by
    apply Finset.prod_induction _ (fun x => P.pd (.inl j) x = 0)
    · intro a b ha hb
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro l hl
      rw [map_sub, Derivation.map_natCast, P.w981607]
      simp [Ne.symm (Finset.ne_of_mem_erase hl)]
  have hj : P.pd (.inl j) ((e : P.L) - P.x (.inl j) 𝓑.t) = -1 := by
    rw [map_sub, Derivation.map_natCast, P.w981607]
    simp [𝓑.w308399]
  rw [hN, Derivation.leibniz, w220781, hj, smul_zero, zero_add, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (w428327 (e := e) (.inl j)), one_mul, mul_neg_one]

lemma w698396 (a : 𝓑.v185394) (c : P.L) :
    v239065 P a c = ∑ j, (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j * P.pd (.inl j) c := by
  simp [v239065]

lemma w249123 (a : 𝓑.v185394) (j : 𝓑.v185394) :
    v239065 P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j := by
  rw [w698396]
  simp [P.w981607, 𝓑.w308399]

lemma w020495 (q : ι) (n : ℕ) : Y.v798554 q n ∈ Φ.O := by
  have h0 : Y.kernel (.inr q) - ∑ j, v688224 P q j • Y.kernel (.inl j) ∈ Φ.O :=
    Φ.O.sub_mem (Φ.w621610 _) (Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.w621610 _) _)
  have w571671 : ∀ m, (Y.pd (.inr q))^[m] (Y.kernel (.inr q) - ∑ j, v688224 P q j • Y.kernel (.inl j)) ∈ Φ.O := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Φ.w050415 _ _ ih
  rw [v938478.v798554, Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact Φ.O.mul_mem (Φ.O.algebraMap_mem _) (w571671 n)

lemma w886494 (q : ι) : (Φ.mat ⟨Y.v798554 q 0, w020495 Y Φ q 0⟩).trace =
    ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ - ∑ j, v688224 P q j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ := by
  have h : (⟨Y.v798554 q 0, w020495 Y Φ q 0⟩ : Φ.O) =
      ⟨_, Φ.w621610 (.inr q)⟩ - ∑ j, v688224 P q j • (⟨_, Φ.w621610 (.inl j)⟩ : Φ.O) := by
    apply Subtype.ext
    simp [v938478.v798554]
  rw [h, map_sub, map_sum, Matrix.trace_sub, Matrix.trace_sum, Φ.w647850]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.trace_smul, Φ.w647850, smul_eq_mul]

end Points

section w647378
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι M : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (p : M → ι)

lemma w044417 (i : M) (q : ι) (f : K) : w226609 p i (P.x (.inr q) f) = 0 := by
  simp [w653614, w732826]

lemma w741097 (i : M) (e : ℕ) (q : ι) : w226609 p i ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ = 0 := by
  rw [w653614]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, w732826]
  simp

lemma w466903 (i : M) (c : P.L) : w226609 p i c = ∑ a, v821038 P (.inr (p i)) a * v239065 P a c := by
  simp only [w653614, v688224, w249123]
  simp only [w698396, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end w647378

section Main
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P) {e : ℕ} (Φ : w233111 Y e) (p : M → ι)

lemma w593518 (w811247 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (w191601 : ∀ q, w811247 q = w669333 (fun i => ⇑(w226609 p i)) q)
    (w390726 : Derivation ℚ (MvPolynomial 𝓑.v185394 P.L) (MvPolynomial 𝓑.v185394 P.L))
    (w789391 : ∀ q, w390726 q = w669333 (fun a => ⇑(w738236 (P := P) a)) q) (q : MvPolynomial 𝓑.v185394 P.L) :
    w578634 (fun i => v821038 P (.inr (p i))) (w181392 P q) = w811247 (w578634 (fun i => v821038 P (.inr (p i))) q) := by
  have hF : ∀ q, w181392 P q = w390726 q := fun q => (w789391 q).symm
  have w876650 : ∀ a, w811247 (w578634 (fun i => v821038 P (.inr (p i))) (MvPolynomial.X a)) = 0 := by
    intro a
    rw [w578634, MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, w064124 _ w811247 w191601, w531326 _ w811247 w191601]
    simp [v821038, w044417]
  induction q using MvPolynomial.induction_on
  next c =>
    rw [hF, w531326 _ w390726 w789391, w578634, w578634, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      w531326 _ w811247 w191601]
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, w466903,
      Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [show ∀ b c, w738236 (P := P) b c = v239065 P b c from fun _ _ => rfl]
      ring
  next f g hf hg =>
    rw [hF, map_add, ← hF, ← hF]
    simp only [w578634, map_add] at hf hg ⊢
    rw [hf, hg]
  next f a hf =>
    rw [hF, Derivation.leibniz, w064124 _ w390726 w789391, smul_zero, zero_add, smul_eq_mul, ← hF]
    have h := w876650 a
    simp only [w578634, map_mul] at hf h ⊢
    rw [hf, Derivation.leibniz, h, smul_zero, zero_add, smul_eq_mul]

lemma w035036 (w415780 : Derivation ℚ (MvPolynomial M Φ.O) (MvPolynomial M Φ.O))
    (w550570 : ∀ q, w415780 q = w669333 (fun i => ⇑(w766218 Y Φ p i)) q)
    (w811247 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (w191601 : ∀ q, w811247 q = w669333 (fun i => ⇑(w226609 p i)) q) (g : MvPolynomial M Φ.O) :
    w754141 Φ.mat.toRingHom (w415780 g) = (w754141 Φ.mat.toRingHom g).map w811247 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, w550570, w191601, w658178, w658178, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w752865, w710940, w710940, w385031 (⇑(w766218 Y Φ p i)) (map_zero _) _ (by simp),
    w385031 _ (by simp) (⇑(w226609 p i)) (map_zero _)]
  congr 2
  funext o
  exact w953495 Y Φ p i o a b

lemma w625771 :
    (w754141 Φ.mat.toRingHom (∑ i, MvPolynomial.X i * MvPolynomial.C
      (⟨Y.v798554 (p i) 0, w020495 Y Φ (p i) 0⟩ : Φ.O))).trace =
    (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) +
      ∑ i, MvPolynomial.X i * MvPolynomial.C (-∑ j, v688224 P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹) := by
  rw [map_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (w754141 Φ.mat.toRingHom (MvPolynomial.X i * MvPolynomial.C
      (⟨Y.v798554 (p i) 0, w020495 Y Φ (p i) 0⟩ : Φ.O))).trace =
      MvPolynomial.X i * MvPolynomial.C (Φ.mat ⟨Y.v798554 (p i) 0, w020495 Y Φ (p i) 0⟩).trace := by
    simp only [Matrix.trace, Matrix.diag, w752865, w161843, ← Finset.mul_sum, map_sum]
    rfl
  rw [h, w886494, sub_eq_add_neg, map_add]
  ring

end Main

section Trunc
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P) {e : ℕ} (Φ : w233111 Y e) (p : M → ι)

lemma w391128 (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L))
    (w354342 : Y.w011663 p κ γ) (T : PowerSeries (MvPolynomial M Φ.O))
    (hB : ∀ m β, ((PowerSeries.coeff m T).coeff β : Y.E) = (PowerSeries.coeff m (Y.w767877 p)).coeff β)
    (n : ℕ) (a b : Fin (𝓑.m + 1)) :
    PowerSeries.X ^ n ∣ (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n, γ l j •
      (Φ.v915987 (Y.v798554 (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a) :
        Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) (PowerSeries (MvPolynomial M P.L))) a b -
      PowerSeries.mk (fun m => w754141 Φ.mat.toRingHom (PowerSeries.coeff m T) a b) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  ext β
  rw [w710940, w772532 _ (by simp)]
  have hu : (PowerSeries.coeff m T).coeff β = algebraMap P.L Φ.O ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β •
        (⟨Y.v798554 (p l) j, w020495 Y Φ (p l) j⟩ : Φ.O) := by
    apply Subtype.ext
    rw [hB, w354342.2]
    simp
  have w841431 : ∀ l j, Φ.v915987 (Y.v798554 (p l) j) = Φ.mat ⟨_, w020495 Y Φ (p l) j⟩ := fun l j => by
    unfold w233111.v915987
    simp [w020495 Y Φ (p l) j]
  have w772902 : ∀ (q : MvPolynomial M P.L) (x : P.L) β, (q * MvPolynomial.C x).coeff β = q.coeff β * x :=
    fun q x β => by rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
  have hsum : ∀ F : M → ℕ → P.L, ∑ l, ∑ j ∈ range n, (PowerSeries.coeff m (γ l j)).coeff β * F l j =
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β * F l j := by
    intro F
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_subset (Finset.range_mono hm.le) fun j _ hj => ?_).symm
    have hz := PowerSeries.X_pow_dvd_iff.mp (w354342.1 l j) m (by simp at hj; omega)
    simp [hz]
  rw [hu]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, w841431, smul_eq_mul,
    map_add, map_sum, PowerSeries.coeff_mul_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, Matrix.algebraMap_matrix_apply, map_smul]
  by_cases hab : a = b
  · subst hab
    simp [hsum, w772902]
  · simp [hab, hsum, w772902]

end Trunc

end w147383

open w147383 in
theorem w720963 : w147383 := by
  intro w895881 hps k K _ _ _ _ 𝓑 ι M _ _ P Y e Φ p κ γ w354342 n
  obtain ⟨w415780, w550570⟩ := (hps Φ.O M (w766218 Y Φ p)).1
  obtain ⟨w811247, w191601⟩ := (hps P.L M (w226609 p)).1
  obtain ⟨w390726, w789391⟩ := (hps P.L 𝓑.v185394 (w738236 (P := P))).1
  set w196036 : MvPolynomial M Φ.O :=
    ∑ i, MvPolynomial.X i * MvPolynomial.C (⟨Y.v798554 (p i) 0, w020495 Y Φ (p i) 0⟩ : Φ.O) with w439759
  have hB : ∀ m β, ((PowerSeries.coeff m (v224228 w415780 w196036)).coeff β : Y.E) =
      (PowerSeries.coeff m (Y.w767877 p)).coeff β := by
    intro m β
    have h1 : v224228 (⇑w415780) w196036 = v224228 (w669333 fun i => ⇑(w766218 Y Φ p i)) w196036 := by
      congr 1
      funext q
      exact w550570 q
    have h2 : MvPolynomial.map Φ.O.val.toRingHom w196036 =
        ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.v798554 (p i) 0) := by
      simp [w439759]
    have h3 := (hps Φ.O M (w766218 Y Φ p)).2 Y.E (w013722 Y p) Φ.O.val.toRingHom (fun _ _ => rfl) w196036 m
    rw [h2] at h3
    have h4 := congrArg (fun q => q.coeff β) h3
    rw [MvPolynomial.coeff_map] at h4
    rw [h1]
    exact h4.symm
  obtain ⟨-, -, -, w557112⟩ := w895881 (MvPolynomial M Φ.O) w415780
  have hA := w557112 (MvPolynomial M P.L) (Fin (𝓑.m + 1)) w811247 (w754141 Φ.mat.toRingHom)
    (w035036 Y Φ p w415780 w550570 w811247 w191601) w196036
  obtain ⟨w168498, w242677, w402909, -⟩ := w895881 (MvPolynomial M P.L) w811247
  rw [w625771, w168498, w242677] at hA
  · have w573381 : w811247 (MvPolynomial.C (v597120 P e)) = (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, v688224 P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) * MvPolynomial.C (v597120 P e) := by
      rw [w531326 _ w811247 w191601, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [w653614, mul_assoc, ← map_mul]
      congr 2
      simp only [w166488, smul_eq_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have w387345 : ∀ (c : P.L) (q : MvPolynomial 𝓑.v185394 P.L),
        w578634 (fun i => v821038 P (.inr (p i))) (c • q) = c • w578634 (fun i => v821038 P (.inr (p i))) q :=
      fun c q => map_smul (MvPolynomial.aeval _) c q
    have hC : w578634 (fun i => v821038 P (.inr (p i))) (MvPolynomial.C (v597120 P e)) = MvPolynomial.C (v597120 P e) :=
      MvPolynomial.aeval_C _ _
    have w571671 : ∀ r q, w578634 (fun i => v821038 P (.inr (p i))) ((w181392 P)^[r] q) =
        (⇑w811247)^[r] (w578634 (fun i => v821038 P (.inr (p i))) q) := by
      intro r
      induction r with
      | zero => exact fun q => rfl
      | succ r ih =>
        intro q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', w593518 p w811247 w191601 w390726 w789391, ih]
    have hT : PowerSeries.C (MvPolynomial.C (v597120 P e)) * v224228 w811247 (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, v688224 P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) =
        w929602 P p (v597120 P e) := by
      ext m
      rw [PowerSeries.coeff_C_mul, w402909 _ _ m w573381, w929602, PowerSeries.coeff_mk, w593185, w387345, w571671, hC,
        ← algebraMap_smul P.L ((m.factorial : ℚ)⁻¹)]
      congr 1
      simp
    have key : ∀ c D₁ D₂ E t : PowerSeries (MvPolynomial M P.L), PowerSeries.X ^ n ∣ D₁ - D₂ → D₂ = E * t →
        PowerSeries.X ^ n ∣ c * D₁ - E * (c * t) := by
      intro c D₁ D₂ E t h h2
      rw [show c * D₁ - E * (c * t) = c * (D₁ - D₂) by rw [h2]; ring]
      exact dvd_mul_of_dvd_right h _
    rw [← hT]
    refine key _ _ _ _ _ ?_ hA
    rw [← Ideal.mem_span_singleton]
    refine w415496 _ _ _ fun a b => Ideal.mem_span_singleton.mpr ?_
    rw [Matrix.of_apply]
    exact w391128 Y Φ p κ γ w354342 _ hB n a b
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, w064124 _ w811247 w191601, w531326 _ w811247 w191601]
    simp [w741097]

end w387988.w897473
