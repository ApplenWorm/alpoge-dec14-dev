import P.M23824
import P.M44118
import P.M14500
import Q.M54411

open scoped BigOperators
noncomputable section

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

section Grading

variable (p : ℕ) (K : Type) [Field K]

private def w574913 {ι : Type} (dep : ι → ℕ) (v : v973332 dep) : ℤ := (p : ℤ) ^ v.1.2

private def w833786 {ι : Type} (dep : ι → ℕ) : w548559.w560912 (v129527 K dep) where
  F γ := (weightedHomogeneousSubmodule K (w574913 p dep) γ).toAddSubgroup
  one := isWeightedHomogeneous_one K _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem w971602 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) :
    Finsupp.weight (w574913 p dep) a = (w724118 p a : ℤ) := by
  simp [w724118, Finsupp.weight_apply, Finsupp.sum, w574913]

private theorem w295339 {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    w548559.w265716 (w833786 p K dep) 1 m (w317477 p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [w711854.w181528 h, one_mul]
    exact isWeightedHomogeneous_X K _ _
  · have h0 : (w317477 p dep K l).coeff j = 0 := by simp [w317477, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section w116301

variable {S : Type} [CommRing S]

private theorem w275487 (Φ : w548559.w560912 S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih => simpa [pow_succ, add_mul] using Φ.mul ih hx

private theorem w496498 (Φ : w548559.w560912 S) {σ : Type*} (s : Finset σ) (f : σ → S)
    (e : σ → ℕ) (γ : σ → ℤ) (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) :
    ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (w275487 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end w116301

section w504285

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
private theorem w942560 {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (Φ : w548559.w560912 S) {γ : ℤ} (z : w300491 p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j))
    (a : v174850 dep) : ev K dep z (monomial a 1) ∈ Φ.F (γ * w724118 p a) := by
  have e : γ * (w724118 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    simp only [w724118, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum,
      smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  change aeval (fun v : v973332 dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact w496498 Φ a.support _ a _ fun v _ => hz _ _

private theorem w073877 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : w300491 p ι S) (a : v174850 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ w724118 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, w548559.w704070, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [w724118, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

private theorem w761029 {ι : Type} {P : w759676.w330045 K n ι} {W : ℕ}
    (hP : P ∈ (w833786 p K fun _ : ι => n).F (W : ℤ)) :
    P ∈ w548977 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  change P ∈ restrictSupport K _
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (w574913 p _) a = (W : ℤ) := hP (mem_support_iff.1 ha)
  rw [w971602] at hw
  change v957260 p 1 a = _
  rw [w515961, show w724118 p a = W by exact_mod_cast hw]

end w504285

section Clear

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

omit [CharP K p] in
private theorem w476000 {ζ : Type} (k : ℕ) (R : w759676.w330045 K n
    ζ) (hn : 0 < n)
    (hR : R ∈ w271546 p _ K 1 k) : w053501 p K n k R ∈
      (w833786 p K fun _ : Option ζ => n).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : ∀ a ∈ R.support, v957260 p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | v957260 p 1 a ≤ (k : ℝ)} from hR) ha
  set Φ := w833786 p K fun _ : Option ζ => n
  set u := w317477 p (fun _ : Option ζ => n) K
  have hz : ∀ (w : ζ) (j : ℕ), (u (some w) * w426249 n (u none)).coeff j ∈
      Φ.F ((n : ℤ) * (p : ℤ) ^ j) := fun w j => by
    simpa using ((w295339 p K _ (some w) j).mul (w076990 n (w295339 p K _ none j))) j
      le_rfl
  have h0 : (u none).coeff 0 ∈ Φ.F 1 := by simpa using w295339 p K _ none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => Submodule.smul_mem (weightedHomogeneousSubmodule K _ _)
    _ ?_
  have hL := w552974 hn (hR' a ha)
  have h := Φ.mul (w275487 Φ h0 (n * (p ^ (n - 1) * k - w724118 p a)))
    (w942560 p K Φ (fun w => u (some w) * w426249 n (u none)) hz a)
  have e : ((n * (p ^ (n - 1) * k - w724118 p a) : ℕ) : ℤ) * 1 + n * (w724118 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

omit [CharP K p] in
private theorem w016310 {ζ : Type} (k : ℕ) (R : w759676.w330045 K n ζ) (hn : 0 <
    n)
    (hR : R ∈ w271546 p _ K 1 k) (S : Type) [CommRing S] [CharP S p] [Algebra K S]
    (x : w300491 p (Option ζ) S) (y : w300491 p ζ S) (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (w053501 p K n k R) =
      ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : ∀ a ∈ R.support, v957260 p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | v957260 p 1 a ≤ (k : ℝ)} from hR) ha
  let φ : w759676.w330045 K n (Option ζ) →+* S := ev K (fun _ : Option ζ => n) x
  have hu : ∀ l, WittVector.truncate n (WittVector.map φ (w317477 p (fun _ : Option ζ => n) K l)) =
      WittVector.truncate n (x l) :=
    fun l => w920867 (K := K) (dep := fun _ : Option ζ => n) x l
  have w579870 : ev K _ x ((w317477 p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    simpa [φ] using w711854.w763967.1 (hu none) 0 hn
  have hz : ∀ w, WittVector.truncate n (w300491.map φ
      (fun w => w317477 p (fun _ : Option ζ => n) K (some w) *
        w426249 n (w317477 p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    change WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, w807089, map_mul, hu, w409563 hn n (hu none),
      ← map_mul, hxy, show x none * y w * w426249 n (x none) =
        y w * (x none * w426249 n (x none)) by ring, map_mul,
      w287405, ← map_mul, ← map_pow, mul_comm]
  rw [w053501, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : n * (p ^ (n - 1) * k - w724118 p a) + n * w724118 p a =
      p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (w552974 hn (hR' a ha))]; ring
  rw [map_smul, map_mul, map_pow, w579870, w968919, w480998 hz, w073877, ← pow_mul,
    ← mul_assoc, ← pow_add, e, pow_mul, show monomial a (R.coeff a) =
      R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul,
    mul_smul_comm]

private theorem w853452 {ζ : Type} (k : ℕ) (R : w759676.w330045 K n ζ) (hn :
    0 < n)
    (hR : R ∈ w271546 p _ K 1 k) (h0 : R ≠ 0) : w053501 p K n k R ≠ 0 := by
  intro hc
  set F := FractionRing (w759676.w330045 K n ζ)
  let : Algebra K F := ((algebraMap (w759676.w330045 K n ζ) F).comp (algebraMap K
      (w759676.w330045 K n ζ))).toAlgebra
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let φ : w759676.w330045 K n ζ →ₐ[K] F := { algebraMap (w759676.w330045 K n ζ) F with
      commutes' := fun _ => rfl }
  have h := w016310 p K n k R hn hR F
    (fun o => o.elim 1 (w300491.map (φ : w759676.w330045 K n ζ →+* F) (w317477 p _ K)))
    (w300491.map (φ : w759676.w330045 K n ζ →+* F) (w317477 p _ K)) fun w => (one_mul _).symm
  rw [hc, map_zero, ← w968919, w323136] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  exact h0 (IsFractionRing.injective (w759676.w330045 K n ζ) F
      (by rw [map_zero]; exact h.symm))

end Clear

theorem clear (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    w759676.w166515 p K n := by
  intro ζ _ k R hn hR
  refine ⟨w053501 p K n k R, ?_, w853452 p K n k R hn hR, ?_⟩
  · have h := w761029 p K (w476000 p K n k R hn hR)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    convert h using 2
    push_cast
    field_simp
    ring
  · intro S _ _ x y _ hxy
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact w016310 p K n k R hn hR S x y hxy

end w403962.w785832
