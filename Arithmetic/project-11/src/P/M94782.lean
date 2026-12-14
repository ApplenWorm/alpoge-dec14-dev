import P.M78864
import P.M76977
import P.M44118
import P.M14500
import Q.M31110
section

noncomputable section
namespace w403962.w560503
open w357961.w560388.w846893 MvPolynomial

abbrev w530665 (K : Type) [Field K] (m N : ℕ) : Type := v129527 K fun _ : Fin (N + 1) => m + 1

abbrev w006079 (K : Type) [Field K] (m N : ℕ) : Type := v129527 (w530665 K m N) fun _ : Fin N => m + 1

def w072187 (m N : ℕ) : v973332 fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

def w877658 (p : ℕ) {ι : Type} {dep : ι → ℕ} (J : v174850 dep) : ℕ :=
  Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) J

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w205342 {ι : Type} {m : ℕ} (a : v174850 fun _ : ι => m + 1) :
    (w877658 p a : ℝ) = v957260 p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [w877658, v957260]
  | add a b ha hb =>
    have h1 : w877658 p (a + b) = w877658 p a + w877658 p b := map_add _ _ _
    have h2 : v957260 p 1 (a + b) = v957260 p 1 a + v957260 p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [w877658, v957260, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, w269440]
    push_cast
    field_simp
    ring

theorem w176302 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (c : B) (J : v174850 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C c : v129527 B dep) * w317477 p dep B l) (monomial J 1) =
      C (c ^ w877658 p J) * monomial J 1 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [w877658]
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : v129527 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have h : (monomial (a + b) 1 : v129527 B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have hw : w877658 p (a + b) = w877658 p a + w877658 p b := map_add _ _ _
    rw [hK, h, map_mul, ha, hb, hw, pow_add, map_mul]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
    simp only [map_pow, w695311]
    rw [w548559.w704070, w711854.w995281]
    simp only [w877658, Finsupp.weight_single, smul_eq_mul, map_pow]
    ring

theorem w137373 {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (w201609 : Matrix (Fin N) (Fin N) (WittVector p K)) (x : w300491 p (Fin N) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (w300491.map (ev K (fun _ : Fin N => m + 1) x : (v129527 K fun _ : Fin N => m + 1) →+* S)
          (w258180 p K m N w201609) i) =
      WittVector.truncate (m + 1) (∑ j, WittVector.map (algebraMap K S) (w201609 i j) * x j) := by
  have hC : ∀ c : WittVector p K,
      WittVector.map (ev K (fun _ : Fin N => m + 1) x : (v129527 K fun _ : Fin N => m + 1) →+* S)
        (WittVector.map (C : K →+* v129527 K fun _ : Fin N => m + 1) c) = WittVector.map (algebraMap K
            S) c := by
    intro c
    ext n
    simp only [WittVector.map_coeff, RingHom.coe_coe]
    exact (ev K (fun _ : Fin N => m + 1) x).commutes _
  simp only [w300491.map, w258180, map_sum, map_mul, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact w920867 (K := K) (dep := fun _ : Fin N => m + 1) x j

theorem w091360 {N m : ℕ} {S : Type} [CommRing S] [Algebra K S] (e : Fin N → ℕ)
    (W : w300491 p (Fin (N + 1)) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (w300491.map (ev K (fun _ : Fin (N + 1) => m + 1) W : (v129527 K fun _ : Fin (N + 1) => m + 1) →+* S)
          (w486480 p K m N e) i) =
      WittVector.truncate (m + 1) (W 0 ^ e i * W i.succ) := by
  simp only [w300491.map, w486480, map_mul, map_pow]
  congr 1
  · exact congrArg (· ^ e i) (w920867 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W 0)
  · exact w920867 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W i.succ

end

theorem w083629 : w909731 := by
  intro p _ K _ _ N r₁ m c w201609 e P σ w557112 he hQ I hI
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  set R := (m + 1) * r₁ with hR
  set k := ⌈σ * (p : ℝ) ^ m⌉₊
  set t : w530665 K m N := X (w072187 m N) with ht
  set Q : w530665 K m N := ev K _ (w486480 p K m N e) (ev K _ (w258180 p K m N w201609) P) with w880091
  have hQa : Q ∈ Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (w072187 m N) k}) := by
    rw [mem_ideal_span_monomial_image]
    rw [w610794, mem_restrictSupport_iff] at hQ
    intro a ha
    refine ⟨_, rfl, Finsupp.single_le_iff.2 (Nat.ceil_le.2 ?_)⟩
    have h := hQ (Finset.mem_coe.2 ha)
    exact (le_div_iff₀ hp).1 h
  set ι₀ : w530665 K m N →ₐ[K] w006079 K m N := IsScalarTower.toAlgHom K _ _
  have w481822 : ∀ b, ι₀ b = C b := fun b => rfl
  set w087680 : WittVector p (w006079 K m N) :=
    WittVector.map (ι₀ : w530665 K m N →+* w006079 K m N) (w317477 p (fun _ : Fin (N + 1) => m + 1) K
        0) with w281942
  set w393202 : Fin N → WittVector p (w006079 K m N) := fun j =>
    WittVector.map (ι₀ : w530665 K m N →+* w006079 K m N) (w317477 p (fun _ : Fin (N + 1) => m + 1) K
        j.succ)
  set τ : WittVector p (w006079 K m N) := WittVector.teichmuller p (ι₀ t) with hτ
  set w145145 : Matrix (Fin N) (Fin N) (WittVector p (w006079 K m N)) :=
    w201609.map (WittVector.map (algebraMap K (w006079 K m N)))
  set ε : w300491 p (Fin N) (w006079 K m N) := w317477 p (fun _ : Fin N => m + 1) (w530665 K m N)
  set ε' : Fin N → WittVector p (w006079 K m N) := Matrix.mulVec w145145⁻¹ ε with hε'
  set Y : Fin N → WittVector p (w006079 K m N) := fun j =>
    w393202 j + τ ^ ((m + 1) * (r₁ - e j)) * w229949 p (m + 1) w087680 ^ e j * ε' j with hY
  set W : w300491 p (Fin (N + 1)) (w006079 K m N) := Fin.cons w087680 Y
  set η : w300491 p (Fin N) (w006079 K m N) := fun l =>
    WittVector.teichmuller p (C (t ^ R) : w006079 K m N) * w317477 p (fun _ : Fin N => m + 1) (w530665 K
        m N) l with hη
  set w111714 : w300491 p (Fin N) (w006079 K m N) :=
    w300491.map (ev K (fun _ : Fin N => m + 1) (w300491.map (ι₀ : w530665 K m N →+* w006079 K m N) (w486480 p K
        m N e)) :
      (v129527 K fun _ : Fin N => m + 1) →+* w006079 K m N) (w258180 p K m N w201609) with w332046
  have w096369 : w087680.coeff 0 = ι₀ t := by
    rw [w281942, WittVector.map_coeff, ht]
    exact congrArg _ (w711854.w995281 (p := p) (K := K) (w072187 m N))
  have w254445 : WittVector.truncate (m + 1) w087680 * WittVector.truncate (m + 1) (w229949 p (m + 1)
      w087680) =
      WittVector.truncate (m + 1) τ ^ (m + 1) := by
    rw [← map_mul, ← map_pow, w711854.w763967]
    intro j hj
    rw [w721877 p _ (m + 1) w087680 j hj, w096369, hτ]
  have hunit : IsUnit w145145.det := by
    have h : w145145.det = WittVector.map (algebraMap K (w006079 K m N)) w201609.det := (RingHom.map_det _
        w201609).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ w557112).map _
  have hinv : ∀ i, ∑ j, w145145 i j * ε' j = ε i := by
    intro i
    have h : Matrix.mulVec w145145 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have w220495 : ∀ j, WittVector.truncate (m + 1) (w087680 ^ e j * Y j) =
      WittVector.truncate (m + 1) (w087680 ^ e j * w393202 j) +
        WittVector.truncate (m + 1) (τ ^ R) * WittVector.truncate (m + 1) (ε' j) := by
    intro j
    have w380164 : R = (m + 1) * e j + (m + 1) * (r₁ - e j) := by
      rw [hR, ← mul_add, Nat.add_sub_cancel' (he j)]
    have w135782 : WittVector.truncate (m + 1) τ ^ R =
        (WittVector.truncate (m + 1) w087680 * WittVector.truncate (m + 1) (w229949 p (m + 1)
            w087680)) ^ e j *
          WittVector.truncate (m + 1) τ ^ ((m + 1) * (r₁ - e j)) := by
      rw [w254445, ← pow_mul, ← pow_add, ← w380164]
    simp only [hY, mul_add, map_add, map_mul, map_pow]
    rw [w135782]
    ring
  have w135782 : WittVector.teichmuller p (C (t ^ R) : w006079 K m N) = τ ^ R := by
    have h : (C (t ^ R) : w006079 K m N) = ι₀ t ^ R := by rw [w481822, map_pow]
    rw [h, map_pow]
  have w167635 : ∀ i, WittVector.truncate (m + 1)
      (w300491.map (ev K (fun _ : Fin N => m + 1)
        (w300491.map (ev K (fun _ : Fin (N + 1) => m + 1) W : w530665 K m N →+* w006079 K m N) (w486480 p
            K m N e)) :
          (v129527 K fun _ : Fin N => m + 1) →+* w006079 K m N) (w258180 p K m N w201609) i) =
      WittVector.truncate (m + 1) ((w111714 + η) i) := by
    intro i
    have hz : WittVector.truncate (m + 1) (w111714 i) =
        ∑ j, WittVector.truncate (m + 1) (w145145 i j) * WittVector.truncate (m + 1) (w087680 ^ e j * w393202
            j) := by
      rw [w332046, w137373, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      simp only [w300491.map, w486480, map_mul, map_pow]
      rfl
    have w018422 : η i = τ ^ R * ε i := by rw [hη, w135782]
    calc _ = ∑ j, WittVector.truncate (m + 1) (w145145 i j) * WittVector.truncate (m + 1) (w087680 ^ e j * Y
           j) := by
          rw [w137373, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, w091360]
          rfl
      _ = ∑ j, (WittVector.truncate (m + 1) (w145145 i j) * WittVector.truncate (m + 1) (w087680 ^ e j * w393202
          j) +
            WittVector.truncate (m + 1) (τ ^ R) *
              (WittVector.truncate (m + 1) (w145145 i j) * WittVector.truncate (m + 1) (ε' j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [w220495 j]
          ring
      _ = WittVector.truncate (m + 1) ((w111714 + η) i) := by
          rw [Pi.add_apply, map_add, hz, w018422, map_mul, ← hinv i, map_sum, Finset.sum_add_distrib,
              Finset.mul_sum]
          simp only [map_mul]
  have hG : ev K (fun _ : Fin (N + 1) => m + 1) W Q = ev K (fun _ : Fin N => m + 1) (w111714 + η) P := by
    rw [w880091, w968919, w968919]
    exact DFunLike.congr_fun (w480998 w167635) P
  have hgen : ev K (fun _ : Fin (N + 1) => m + 1) W (monomial (Finsupp.single (w072187 m N) k) 1) =
      C (monomial (Finsupp.single (w072187 m N) k) 1) := by
    rw [← X_pow_eq_monomial, map_pow, map_pow, w695311]
    congr 1
  have w961278 : ev K (fun _ : Fin N => m + 1) (w111714 + η) P ∈
      Ideal.map (C : w530665 K m N →+* w006079 K m N)
        (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (w072187 m N) k})) := by
    have w447747 : ev K (fun _ : Fin (N + 1) => m + 1) W Q ∈
        Ideal.map (C : w530665 K m N →+* w006079 K m N)
          (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (w072187 m N) k})) := by
      have hQs : Q ∈ Ideal.span {(monomial (Finsupp.single (w072187 m N) k) 1 : w530665 K m N)} := by
        rw [← Set.image_singleton (f := fun s => monomial s (1 : K))]
        exact hQa
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hQs
      rw [show Q = f * monomial (Finsupp.single (w072187 m N) k) 1 from hf.symm, map_mul, hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl, rfl⟩))
    exact hG ▸ w447747
  have w808961 : ∀ J, ev K (fun _ : Fin N => m + 1) w111714 (D p K J P) =
      ι₀ (ev K _ (w486480 p K m N e) (ev K _ (w258180 p K m N w201609) (D p K J P))) := by
    intro J
    rw [w968919 ι₀ (w486480 p K m N e), w968919]
  have w404854 : ∀ J, ev K (fun _ : Fin N => m + 1) w111714 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (w486480 p K m N e) (ev K _ (w258180 p K m N w201609) (D p K J P)) *
        (t ^ R) ^ w877658 p J) := by
    intro J
    rw [w808961, hη, w176302, w481822, ← mul_assoc, ← map_mul, C_mul_monomial,
        mul_one]
  have w639332 : (ev K (fun _ : Fin N => m + 1) (w111714 + η) P).coeff I =
      ev K _ (w486480 p K m N e) (ev K _ (w258180 p K m N w201609) (D p K I P)) * (t ^
          R) ^ w877658 p I := by
    rw [v393700 w111714 η P (Finset.subset_insert I _), coeff_sum]
    simp only [w404854, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
  have w687786 := MvPolynomial.mem_map_C_iff.1 w961278 I
  rw [w639332, mem_ideal_span_monomial_image] at w687786
  rw [w610794, mem_restrictSupport_iff]
  intro a ha
  have hmem : a + Finsupp.single (w072187 m N) (R * w877658 p I) ∈
      (ev K _ (w486480 p K m N e) (ev K _ (w258180 p K m N w201609) (D p K I P)) *
        (t ^ R) ^ w877658 p I).support := by
    rw [mem_support_iff, ← pow_mul, ht, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.1 ha
  obtain ⟨s, hs, hle⟩ := w687786 _ hmem
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hk' : k ≤ a (w072187 m N) + R * w877658 p I := by
    simpa using Finsupp.single_le_iff.1 hle
  have h1 : σ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) ≤ a (w072187 m N) + ((m : ℝ) + 1) * r₁ * (v957260 p 1 I * (p : ℝ) ^ m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    rw [Nat.cast_add, Nat.cast_mul, w205342, hR] at h
    push_cast at h
    linarith
  have w795580 : ((m : ℝ) + 1) * r₁ * v957260 p 1 I ≤ (m + 1) * (r₁ + 1) * c := by
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * r₁ := by positivity
    calc ((m : ℝ) + 1) * r₁ * v957260 p 1 I ≤ ((m : ℝ) + 1) * r₁ * c := mul_le_mul_of_nonneg_left hI h0
      _ ≤ _ := by nlinarith
  change _ ≤ (a (w072187 m N) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right w795580 hp.le]

end w403962.w560503
