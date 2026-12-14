module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
variable {A : Type} [CommRing A]

abbrev w335606 (A : Type) [CommRing A] := MonoidAlgebra ℤ A
def w059037 (t : A) : w335606 A := MonoidAlgebra.single t 1
def v463679 (s t : A) : w335606 A := w059037 s + w059037 t - w059037 (s + t)
def w001567 (A : Type) [CommRing A] : Ideal (w335606 A) := Ideal.span {x | ∃ s t, x = v463679 s t}
def v384309 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : w335606 A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)

theorem w793777 : w059037 (1 : A) = 1 := rfl

theorem w559825 (s t : A) : w059037 (s * t) = w059037 s * w059037 t := by
  simp [w059037, MonoidAlgebra.single_mul_single]

theorem w382294 (t : A) (k : ℕ) : w059037 (t ^ k) = w059037 t ^ k := by
  simp [w059037, MonoidAlgebra.single_pow]

theorem w954732 (r s t : A) : w059037 r * v463679 s t = v463679 (r * s) (r * t) := by
  simp only [v463679, mul_sub, mul_add, ← w559825]

theorem w637632 (s t : A) : v463679 s t ∈ w001567 A :=
  Ideal.subset_span ⟨s, t, rfl⟩

theorem w193812 (p : ℕ) [Fact p.Prime] (t : A) :
    v384309 p A (w059037 t) = WittVector.teichmuller p t := by
  simp [v384309, w059037, MonoidAlgebra.lift_single]

private theorem w076287 (H : AddSubgroup (w335606 A)) (h : ∀ t, w059037 t ∈ H) (χ : w335606 A) : χ ∈ H :=
  MonoidAlgebra.induction_on χ h (fun _ _ => H.add_mem) fun r _ hf => H.zsmul_mem hf r

private theorem w287044 {χ : w335606 A} (h : χ ∈ w001567 A) :
    χ ∈ AddSubgroup.closure {x : w335606 A | ∃ s t, x = v463679 s t} := by
  have hb : ∀ x ∈ AddSubgroup.closure {x : w335606 A | ∃ s t, x = v463679 s t}, ∀ r,
      w059037 r * x ∈ AddSubgroup.closure {x : w335606 A | ∃ s t, x = v463679 s t} := fun x hx r => by
    induction hx using AddSubgroup.closure_induction with
    | mem _ h => obtain ⟨s, t, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨_, _, w954732 r s t⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | neg _ _ h1 => rw [mul_neg]; exact neg_mem h1
  induction h using Submodule.span_induction with
  | mem x h => exact AddSubgroup.subset_closure h
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul a x _ hx =>
    exact w076287 (.comap (AddMonoidHom.mulRight x) (.closure {x | ∃ s t, x = v463679 s t}))
      (hb x hx) a

private def ev (A : Type) [CommRing A] : w335606 A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem w052609 (t : A) : ev A (w059037 t) = t := by
  simp [ev, w059037, MonoidAlgebra.lift_single]

private def w402408 (A : Type) [CommRing A] : A →+ w335606 A ⧸ w001567 A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (w059037 t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact w637632 s t

private theorem w708458 {χ : w335606 A} (h : ev A χ = 0) : χ ∈ w001567 A := by
  have e : Ideal.Quotient.mk (w001567 A) χ = w402408 A (ev A χ) :=
    w076287 (AddMonoidHom.eqLocus (Ideal.Quotient.mk (w001567 A)).toAddMonoidHom
      ((w402408 A).comp (ev A).toAddMonoidHom)) (fun t => congrArg (w402408 A) (w052609 t).symm) χ
  rwa [h, map_zero, Ideal.Quotient.eq_zero_iff_mem] at e

private theorem w290572 (s t b : A) : v463679 s t = v463679 s b + v463679 (s + b) t - v463679 (s + t) b := by
  simp only [v463679, add_right_comm s b t]; abel

private theorem w988572 {ι K : Type} [Field K] [Infinite K] {χ : w335606 (ι → K)}
    (h : χ ∈ w001567 (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = v463679 s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (w287044 h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have g (u v : ι → K) (huv : ∀ i, u i + v i ≠ 0) :
      v463679 u v ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = v463679 s t} :=
    AddSubgroup.subset_closure ⟨u, v, huv, rfl⟩
  rw [w290572 s t b]
  refine sub_mem (add_mem (g _ _ fun i e => (hb i).1 ?_) (g _ _ fun i e => (hb i).2 ?_))
    (g _ _ fun i e => (hb i).2 ?_) <;>
    (try simp only [Pi.add_apply] at e) <;> linear_combination e

theorem w928778 {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : w335606 (ι → K)}
    (h : χ ∈ w001567 (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, v463679 (s j) (t j)} := by
  have h1 : (w001567 (ι → K)).restrictScalars ℤ ≤
      Submodule.span ℤ {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = v463679 s t} :=
    fun x hx => (Submodule.span_int_eq_addSubgroupClosure _).ge (w988572 hx)
  have h2 : χ ∈ Submodule.span ℤ _ ^ (n + 1) := pow_le_pow_left' h1 (n + 1)
    (by rw [← Submodule.restrictScalars_pow n.succ_ne_zero]; exact h)
  rw [Submodule.span_pow] at h2
  refine AddSubgroup.closure_mono ?_ ((Submodule.span_int_eq_addSubgroupClosure _).le h2)
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 hx
  simp only [Set.mem_ofPred_eq] at hf
  choose s t hst hf using hf
  exact ⟨s, t, hst, Finset.prod_congr rfl fun i _ => hf i⟩

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

private theorem w941369 : w001567 A ≤ w001567 A * w001567 A ⊔ Ideal.span {(p : w335606 A)} := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  have hp := (Fact.out : p.Prime)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (w059037 a) (w059037 b)
  obtain ⟨r', hr'⟩ := exists_add_pow_prime_eq hp (v463679 a b) (w059037 (a + b))
  rw [show v463679 a b + w059037 (a + b) = w059037 a + w059037 b from sub_add_cancel _ _] at hr'
  have e : v463679 (frobenius A p a) (frobenius A p b) = v463679 a b * v463679 a b * v463679 a b ^ (p - 2) +
      p * (v463679 a b * w059037 (a + b) * r' - w059037 a * w059037 b * r) := by
    rw [← sq, ← pow_add, Nat.add_sub_cancel' hp.two_le]
    show w059037 _ + w059037 _ - w059037 _ = _
    rw [frobenius_def, frobenius_def, ← add_pow_char, w382294, w382294, w382294]
    linear_combination hr' - hr
  rw [e]
  exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (w637632 a b)
    (w637632 a b)))) (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)))

private theorem w099209 (n : ℕ) : w001567 A ≤ w001567 A ^ n ⊔ Ideal.span {(p : w335606 A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (w941369 p).trans (sup_le ((Ideal.mul_mono_right ih).trans ?_) le_sup_right)
    rw [Ideal.mul_sup, pow_succ']
    exact sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _

omit [CharP A p] [PerfectRing A p] in
private theorem w461552 (χ : w335606 A) : (v384309 p A χ).coeff 0 = ev A χ := by
  have : WittVector.constantCoeff.toIntAlgHom.comp (v384309 p A) = ev A :=
    MonoidAlgebra.algHom_ext (fun t => by
      simp [v384309, ev, MonoidAlgebra.lift_single, WittVector.teichmuller_coeff_zero])
      (Subsingleton.elim _ _)
  exact AlgHom.congr_fun this χ

private theorem w201965 {n : ℕ} {χ : w335606 A} (h : χ ∈ w001567 A ^ n) :
    (p : WittVector p A) ^ n ∣ v384309 p A χ := by
  have hle : (w001567 A).map (v384309 p A) ≤ Ideal.span {(p : WittVector p A)} :=
    Ideal.map_le_of_le_comap <| Ideal.span_le.2 fun _ ⟨s, t, e⟩ => by
      rw [e, SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        w461552]
      simp [v463679, w052609]
  have := Ideal.pow_right_mono hle n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h :
    v384309 p A χ ∈ (w001567 A).map (v384309 p A) ^ n)
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

private theorem w885865 {n : ℕ} {χ : w335606 A} (h : (p : WittVector p A) ^ n ∣ v384309 p A χ) :
    χ ∈ w001567 A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hP : (p : w335606 A) ∈ w001567 A := w708458 (by simp)
    have h1 : χ ∈ w001567 A := w708458 <| by
      rw [← w461552 p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, _, hb, rfl⟩ := Submodule.mem_sup.1 (w099209 p (n + 1) h1)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    refine add_mem ha ?_
    rw [pow_succ]
    refine Ideal.mul_mem_mul (ih ?_) hP
    rw [map_add] at h
    obtain ⟨c, hc⟩ := (dvd_add_right (w201965 p ha)).1 h
    rw [map_mul, map_natCast, pow_succ] at hc
    exact ⟨c, sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ (by linear_combination hc))⟩

variable {p}

private theorem w466277 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
  have h1 : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub,
      map_neg WittVector.constantCoeff, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  ext k
  have h2 := dvd_sub_pow_of_dvd_sub h1 k
  rw [← map_pow, hodd.pow.neg_one_pow, hodd.pow.neg_one_pow, ← Ideal.mem_span_singleton,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h2
  exact h2 k k.lt_succ_self

def w998337 (n : ℕ) (h : ℤ) (ξ : WittVector p A) : w335606 A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) •
    (w059037 (ξ.coeff j ^ p ^ (n - 1 - j)) - w059037 (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh

private theorem w557340 (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    v384309 p A (w998337 n h ξ) -
      (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  have h3 : (p : WittVector p A) ^ n ∣ ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) -
      (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
    rcases n with _ | m
    · simp
    rw [← dvd_neg, neg_sub, Nat.add_sub_cancel]
    convert WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff (p := p) (R := A)
      ((WittVector.frobenius ^ m : WittVector p A →+* WittVector p A) ξ) m using 2
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [RingHom.coe_pow, WittVector.iterate_frobenius_coeff, ← iterateFrobeniusEquiv_symm,
      RingEquiv.eq_symm_apply, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)]
  have hneg (x : A) : WittVector.teichmuller p (-x) = -WittVector.teichmuller p x := by
    rw [neg_eq_neg_one_mul, map_mul, w466277 hp, neg_one_mul]
  have h2 : (p : WittVector p A) ^ n ∣ 2 * h - 1 := by
    simpa using map_dvd (Int.castRingHom (WittVector p A)) hh.symm.dvd
  have h1 : v384309 p A (w998337 n h ξ) = 2 * h * ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) := by
    simp only [w998337, map_sum, zsmul_eq_mul, map_sub, map_mul, map_intCast, w193812, hneg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [h1, show ∀ S x : WittVector p A, 2 * (h : WittVector p A) * S - x = (2 * h - 1) * S + (S - x)
    from fun _ _ => by ring]
  exact (h2.mul_right _).add h3

theorem w828810 (ξ ε : WittVector p A) :
    w998337 n h (ξ + ε) - (w998337 n h ξ + w998337 n h ε) ∈ w001567 A ^ n := by
  refine w885865 p ?_
  have := (w557340 hp hh (ξ + ε)).sub
    ((w557340 hp hh ξ).add (w557340 hp hh ε))
  rw [map_add] at this
  convert this using 1
  simp only [map_sub, map_add]
  ring

theorem w771015 (z : ℤ) : w998337 n h (z : WittVector p A) - z • w059037 1 ∈ w001567 A ^ n := by
  refine w885865 p ?_
  rw [map_sub, map_zsmul, w193812, map_one, zsmul_one]
  simpa using w557340 hp hh (z : WittVector p A)

end w357961.w560388
