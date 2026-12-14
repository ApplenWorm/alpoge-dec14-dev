import P.M78864
import P.M94782
import P.M44118
import P.M14500
import Q.M31110
section

noncomputable section
namespace w403962.w560503
open w357961.w560388.w846893 MvPolynomial

def w455446 (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ) (a : v174850 dep) : ℕ :=
  Finsupp.weight (fun v : v973332 dep => s v.1.1 * p ^ v.1.2) a

abbrev w458525 (K : Type) [Field K] (m N : ℕ) : Type := Polynomial (v129527 K fun _ : Fin N => m + 1)

abbrev w916193 (K : Type) [Field K] (m N : ℕ) : Type := v129527 (w458525 K m N) fun _ : Fin N => m + 1

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def w241404 (m N : ℕ) (j : Fin N) : w300491 p (Fin N) (w458525 K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : w458525 K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    w300491.map ((Polynomial.CAlgHom : (v129527 K fun _ : Fin N => m + 1) →ₐ[K] w458525 K m N) :
      (v129527 K fun _ : Fin N => m + 1) →+* w458525 K m N) (w317477 p (fun _ : Fin N => m + 1) K) l

theorem w982418 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (τ : B) (s : ι → ℕ) (V : w300491 p ι B) (a : v174850 dep) :
    ev K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ w455446 p s a * ev K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [w455446]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : v129527 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have hw : w455446 p s (a + b) = w455446 p s a + w455446 p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, w695311]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, w548559.w704070]
    simp only [w455446, Finsupp.weight_single, smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem w122161 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (a : v174850
    dep) :
    ev K dep (w317477 p dep B) (monomial a 1 : v129527 K dep) = monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : v129527 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : v129527 B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, w695311, w711854.w995281]

theorem w034271 {ι : Type} {m : ℕ} (s : ι → ℕ) (a : v174850 fun _ : ι => m + 1) :
    (w455446 p s a : ℝ) = v957260 p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [w455446, v957260]
  | add a b ha hb =>
    have h1 : w455446 p s (a + b) = w455446 p s a + w455446 p s b := map_add _ _ _
    have h2 : v957260 p (fun l => (s l : ℝ)) (a + b) = v957260 p (fun l => (s l : ℝ)) a + v957260 p (fun l =>
        (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [w455446, v957260, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, w269440]
    push_cast
    field_simp
    ring

theorem w997361 {m N : ℕ} (j : Fin N) (b : v174850 fun _ : Fin N => m + 1) (r : K) :
    ev K _ (w241404 (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) * Polynomial.X ^ w455446 p (Pi.single j 1 : Fin N →
          ℕ) b := by
  have h1 : (monomial b r : v129527 K fun _ : Fin N => m + 1) = C r * monomial b 1 := by
      rw [C_mul_monomial, mul_one]
  have h2 : ev K _ (w241404 (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ w455446 p (Pi.single j 1 : Fin N → ℕ) b *
        ev K _ (w300491.map ((Polynomial.CAlgHom : (v129527 K fun _ : Fin N => m + 1) →ₐ[K] w458525 K m N) :
          (v129527 K fun _ : Fin N => m + 1) →+* w458525 K m N) (w317477 p (fun _ : Fin N => m + 1)
              K)) (monomial b 1) :=
    w982418 _ _ _ _
  have h3 : ev K _ (w241404 (p := p) (K := K) m N j) (C r) = algebraMap K (w458525 K m N) r :=
    (ev K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← w968919, w323136, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq,
    Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring

theorem w701256 {m N : ℕ} (j : Fin N) (R : v129527 K fun _ : Fin N => m + 1)
    (a : v174850 fun _ : Fin N => m + 1) :
    (Polynomial.coeff (ev K _ (w241404 (p := p) (K := K) m N j) R)
      (w455446 p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [w997361, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]

end

theorem w891132 : w484407 := by
  intro p _ K _ _ N m w201609 P δ c w557112 hP I hI j
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hsj : (fun l => ((Pi.single j 1 : Fin N → ℕ) l : ℝ)) = w502878 {j} := by
    funext l
    simp only [w502878, Finset.mem_singleton, Pi.single_apply]
    split_ifs <;> simp
  have h1f : (fun _ : Fin N => ((1 : ℕ) : ℝ)) = 1 := by
    funext l
    simp
  set k := ⌈δ * (p : ℝ) ^ m⌉₊ with hk
  set ι₂ : w458525 K m N →ₐ[K] w916193 K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have w398860 : ∀ b, ι₂ b = C b := fun b => rfl
  set w735378 : w916193 K m N := C Polynomial.X with w021880
  set τ : WittVector p (w916193 K m N) := WittVector.teichmuller p w735378 with hτ
  set w274113 : w300491 p (Fin N) (w916193 K m N) :=
    w300491.map (ι₂ : w458525 K m N →+* w916193 K m N) (w241404 (p := p) (K := K) m N
        j) with hxE
  set w145145 : Matrix (Fin N) (Fin N) (WittVector p (w916193 K m N)) :=
    w201609.map (WittVector.map (algebraMap K (w916193 K m N))) with w906346
  set ε : w300491 p (Fin N) (w916193 K m N) := w317477 p (fun _ : Fin N => m + 1) (w458525 K m N) with hε
  set ε' : Fin N → WittVector p (w916193 K m N) := Matrix.mulVec w145145⁻¹ ε with hε'
  set η : w300491 p (Fin N) (w916193 K m N) := fun l => τ * ε l with hη
  set w111714 : w300491 p (Fin N) (w916193 K m N) :=
    w300491.map (ev K (fun _ : Fin N => m + 1) w274113 : (v129527 K fun _ : Fin N => m + 1) →+* w916193 K m N)
      (w258180 p K m N w201609) with w332046
  set V : w300491 p (Fin N) (w916193 K m N) := fun l =>
    WittVector.map (ι₂ : w458525 K m N →+* w916193 K m N)
        (w300491.map ((Polynomial.CAlgHom : (v129527 K fun _ : Fin N => m + 1) →ₐ[K] w458525 K m N) :
          (v129527 K fun _ : Fin N => m + 1) →+* w458525 K m N) (w317477 p (fun _ : Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : w300491 p (Fin N) (w916193 K m N) := fun l => τ ^ (Pi.single j 1 : Fin N →
      ℕ) l * V l with hW
  have hWx : ∀ l, W l = w274113 l + τ * ε' l := by
    intro l
    simp only [hW, hV, hxE, w300491.map, w241404, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, w398860, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit w145145.det := by
    have h : w145145.det = WittVector.map (algebraMap K (w916193 K m
        N)) w201609.det := (RingHom.map_det _ w201609).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ w557112).map _
  have hinv : ∀ i, ∑ j', w145145 i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec w145145 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have w167635 : ∀ i, WittVector.truncate (m + 1)
      (w300491.map (ev K (fun _ : Fin N => m + 1) W : (v129527 K fun _ : Fin N => m + 1) →+* w916193 K m N)
        (w258180 p K m N w201609) i) = WittVector.truncate (m + 1) ((w111714 + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, w332046, w137373, w137373, ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [w906346, Matrix.map_apply]
    ring
  have hG : ev K _ W (ev K _ (w258180 p K m N w201609) P) = ev K (fun _ : Fin N => m + 1) (w111714 +
      η) P := by
    rw [w968919]
    exact DFunLike.congr_fun (w480998 w167635) P
  have w447747 : ev K _ W (ev K _ (w258180 p K m N w201609) P) ∈ Ideal.span {w735378 ^ k} := by
    set Q := ev K (fun _ : Fin N => m + 1) (w258180 p K m N w201609) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ w455446 p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ v957260 p (w502878 {j}) a := by
        have h := hP j
        rw [w360719, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := w034271 (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have w752705 : ev K _ W (monomial a 1) = w735378 ^ w455446 p (Pi.single j 1 : Fin N →
        ℕ) a * ev K _ V (monomial a 1) :=
      w982418 w735378 _ V a
    rw [show (monomial a (Q.coeff a) : v129527 K fun _ : Fin N => m + 1) = C (Q.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], map_mul, w752705, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self _)))
  have w220495 : ∀ J, ev K (fun _ : Fin N => m + 1) w111714 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (w241404 (p := p) (K := K) m N j) (ev K _ (w258180 p K m N w201609) (D p
          K J P)) *
        Polynomial.X ^ w455446 p (fun _ : Fin N => 1) J) := by
    intro J
    have w387727 : ev K _ η (monomial J 1) = w735378 ^ w455446 p (fun _ : Fin N =>
        1) J * ev K _ ε (monomial J 1) := by
      have h := w982418 (p := p) (K := K) w735378 (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [w332046, ← w968919, hxE, ← w968919, w387727, hε, w122161, w398860, w021880, ← C_pow, ← mul_assoc, ←
        C_mul,
      C_mul_monomial, mul_one]
  have w639332 : (ev K (fun _ : Fin N => m + 1) (w111714 + η) P).coeff I =
      ev K _ (w241404 (p := p) (K := K) m N j) (ev K _ (w258180 p K m N w201609) (D p K I P)) *
        Polynomial.X ^ w455446 p (fun _ : Fin N => 1) I := by
    rw [v393700 w111714 η P (Finset.subset_insert I _), coeff_sum]
    simp only [w220495, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, w779249⟩ := Ideal.mem_span_singleton.1 (hG ▸ w447747)
  have w416264 : ev K _ (w241404 (p := p) (K := K) m N j) (ev K _ (w258180 p K m N w201609) (D p K
      I P)) *
      Polynomial.X ^ w455446 p (fun _ : Fin N => 1) I = Polynomial.X ^ k * G.coeff I := by
    rw [← w639332, w779249, w021880, ← C_pow, coeff_C_mul]
  rw [w360719, mem_restrictSupport_iff]
  intro a ha
  have ha' : (ev K _ (w258180 p K m N w201609) (D p K I P)).coeff a ≠ 0 := mem_support_iff.1
      (Finset.mem_coe.1 ha)
  have w053627 : k ≤ w455446 p (Pi.single j 1 : Fin N → ℕ) a + w455446 p (fun _ : Fin N =>
      1) I := by
    by_contra hlt
    have h := congrArg (fun f => Polynomial.coeff f
      (w455446 p (Pi.single j 1 : Fin N → ℕ) a + w455446 p (fun _ : Fin N => 1) I)) w416264
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      if_neg hlt] at h
    apply ha'
    rw [← w701256 (p := p) j, h]
    simp
  have h3 := w034271 (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := w034271 (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have w911673 : (k : ℝ) ≤ (v957260 p (w502878 {j}) a + v957260 p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 w053627
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ v957260 p (w502878 {j}) a + v957260 p 1 I := le_of_mul_le_mul_right (h5.trans w911673) hp
  change δ - c ≤ v957260 p (w502878 {j}) a
  linarith

end w403962.w560503
