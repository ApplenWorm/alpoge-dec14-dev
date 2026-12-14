module
public import P.M34589
public import P.M44118
public import P.M14500
public import Q.M54411

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem w123340 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem w544166 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * w588920 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := w123340 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) = D := by abel
  rw [e] at h
  exact h

theorem w637908 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : w548559.w582300.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have w462571 : ∀ m : ℕ, w548559.w582300.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact w548559.w582300.Z.mul ih h1
  exact w462571 n j hj

theorem w751048 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * w588920 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    w711854.w763967.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact w637908 n D hj
  rw [w544166, map_sub, hz, map_zero, sub_zero]

theorem w467773 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (w588920 n D) = w588920 n (WittVector.map f D) := by
  simp only [w588920, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem w396691 {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (w588920 n D) = WittVector.truncate m (w588920 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := w711854.w763967.1 h 0 hm
  simp only [w588920, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem w714471 {S : Type} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : w548559.w265716 Φ 1 m D) : w548559.w265716 Φ ((n : ℤ) - 1) m (w588920 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : w548559.w265716 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := w548559.w265716.w742607 h0
  have hs : w548559.w265716 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.v480196
  have hneg : w548559.w265716 Φ 0 m (-1 : WittVector p S) := (w548559.w265716.v122109 (Φ := Φ) (m := m)).v480196
  refine w548559.w265716.v078602 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).v712382 (by omega)

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def w807021 {ι : Type} (dep : ι → ℕ) (v : v973332 dep) : ℤ := (p : ℤ) ^ v.1.2

def w833786 {ι : Type} (dep : ι → ℕ) : w548559.w560912 (v129527 K dep) where
  F γ := (weightedHomogeneousSubmodule K (w807021 p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (w807021 p dep) (1 : v129527 K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

theorem w023754 {ι : Type} (dep : ι → ℕ) {P : v129527 K dep} {γ : ℤ} :
    P ∈ (w833786 p K dep).F γ ↔ IsWeightedHomogeneous (w807021 p dep) P γ := Iff.rfl

theorem w760643 {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : v129527 K dep}
    (h : P ∈ (w833786 p K dep).F γ) : c • P ∈ (w833786 p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (w807021 p dep) γ) c h

theorem w927021 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) :
    Finsupp.weight (w807021 p dep) a = (w724118 p a : ℤ) := by
  rw [w724118, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [w807021]

theorem w295339 {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    w548559.w265716 (w833786 p K dep) 1 m (w317477 p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [w711854.w181528 h, one_mul]
    exact (w023754 p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (w317477 p dep K l).coeff j = 0 := by simp [w317477, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section w116301
variable {S : Type} [CommRing S]

theorem w797579 (Φ : w548559.w560912 S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h

theorem w104459 (Φ : w548559.w560912 S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (w797579 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end w116301

section w504285
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

theorem w942560 {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : w548559.w560912 S) {γ : ℤ}
    (z : w300491 p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : v174850 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * w724118 p a) := by
  have w728137 := w104459 Φ a.support (fun v : v973332 dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (w724118 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [w724118, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : v973332 dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact w728137

theorem w073877 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : w300491 p ι S) (a : v174850 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ w724118 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, w548559.w704070, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [w724118, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

theorem w846341 {ι : Type} (a : v174850 fun _ : ι => n) :
    v957260 p 1 a = (w724118 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [v957260, w724118, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w269440, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem w316420 {ι : Type} (hn : 0 < n) {a : v174850 fun _ : ι => n} {k : ℕ} (h : v957260 p 1 a ≤ k) :
    w724118 p a ≤ p ^ (n - 1) * k := by
  rw [w846341] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (w724118 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (w724118 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (w724118 p a : ℝ) ≤ (p : ℝ) ^ m * k)

theorem w499415 {ι : Type} {P : w007973 K n ι} {W : ℕ}
    (hP : P ∈ (w833786 p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ w548977 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | v957260 p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (w807021 p _) a = (W : ℤ) := (w023754 p K _).1 hP (mem_support_iff.1 ha)
  rw [w927021] at hw
  have hW : w724118 p a = W := by exact_mod_cast hw
  show v957260 p 1 a = _
  rw [w846341, hW]

theorem w178966 (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end w504285

section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

theorem w565207 {ζ : Type} (k : ℕ) (R : w007973 K n ζ) (hn : 0 < n) (hR : R ∈ w271546 p _ K 1 k) :
    w082873 p K n k R ∈ (w833786 p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | v957260 p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (w317477 p (fun _ : Option ζ => n) K (some w) *
      w588920 n (w317477 p (fun _ : Option ζ => n) K none)).coeff j ∈
        (w833786 p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((w295339 p K (fun _ : Option ζ => n) (some w) j).mul
      (w714471 n (w295339 p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (w317477 p (fun _ : Option ζ => n) K none).coeff 0 ∈ (w833786 p K (fun _ : Option ζ => n)).F 1 := by
    simpa using w295339 p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => w760643 p K _ _ ?_
  have hL : w724118 p a ≤ p ^ (n - 1) * k := w316420 p hn (hR' ha)
  have hm := w942560 p K (w833786 p K (fun _ : Option ζ => n))
    (fun w => w317477 p (fun _ : Option ζ => n) K (some w) * w588920 n (w317477 p (fun _ : Option ζ => n) K none)) hz a
  have h := (w833786 p K (fun _ : Option ζ => n)).mul (w797579 _ h0 (n * (p ^ (n - 1) * k - w724118 p a))) hm
  have e : ((n * (p ^ (n - 1) * k - w724118 p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (w724118 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

theorem w467779 {ζ : Type} (k : ℕ) (R : w007973 K n ζ) (hn : 0 < n) (hR : R ∈ w271546 p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : w300491 p (Option ζ) S) (y : w300491 p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (w082873 p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | v957260 p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : w007973 K n (Option ζ) →+* S)
      (w317477 p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    w920867 (K := K) (dep := fun _ : Option ζ => n) x l
  have w579870 : ev K _ x ((w317477 p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := w711854.w763967.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (w300491.map (ev K (fun _ : Option ζ => n) x : w007973 K n (Option ζ) →+* S)
      (fun w => w317477 p (fun _ : Option ζ => n) K (some w) * w588920 n (w317477 p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, w467773, map_mul, hu, w396691 hn n (hu none), ← map_mul, hxy,
      show x none * y w * w588920 n (x none) = y w * (x none * w588920 n (x none)) by ring, map_mul,
      w751048, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : v174850 fun _ : ζ => n, ev K _ x (ev K _ (fun w => w317477 p (fun _ : Option ζ => n) K (some w) *
      w588920 n (w317477 p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * w724118 p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [w968919, w480998 (z := w300491.map (ev K (fun _ : Option ζ => n) x : w007973 K n (Option ζ) →+* S) (fun w => w317477 p (fun _ : Option ζ => n) K
      (some w) * w588920 n (w317477 p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      w073877, ← pow_mul]
  rw [w082873, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : w724118 p a ≤ p ^ (n - 1) * k := w316420 p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - w724118 p a) + n * w724118 p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, w579870, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

theorem w174772 {ζ : Type} (k : ℕ) (R : w007973 K n ζ) (hn : 0 < n) (hR : R ∈ w271546 p _ K 1 k) (h0 : R ≠ 0) :
    w082873 p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (w007973 K n ζ)) :=
    ((algebraMap (w007973 K n ζ) (FractionRing (w007973 K n ζ))).comp (algebraMap K (w007973 K n ζ))).toAlgebra
  haveI : CharP (FractionRing (w007973 K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (w007973 K n ζ))).injective p
  let φ : w007973 K n ζ →ₐ[K] FractionRing (w007973 K n ζ) :=
    { algebraMap (w007973 K n ζ) (FractionRing (w007973 K n ζ)) with commutes' := fun _ => rfl }
  have h := w467779 p K n k R hn hR (FractionRing (w007973 K n ζ))
    (fun o => o.elim 1 (w300491.map (φ : w007973 K n ζ →+* FractionRing (w007973 K n ζ)) (w317477 p _ K)))
    (w300491.map (φ : w007973 K n ζ →+* FractionRing (w007973 K n ζ)) (w317477 p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← w968919, w323136] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (w007973 K n ζ) (FractionRing (w007973 K n ζ)) R =
      algebraMap (w007973 K n ζ) (FractionRing (w007973 K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w439130.w966260.v542217.v462320 p K n := by
  intro p _ K _ _ n
  unfold w439130.w966260.v542217.v462320
  intro ζ _ k R hn hR
  refine ⟨w082873 p K n k R, ?_, w174772 p K n k R hn hR, ?_⟩
  · have h := w499415 p K (w565207 p K n k R hn hR)
    rwa [w178966 p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact w467779 p K n k R hn hR S x y hxy

end w439130.w966260.w279396
