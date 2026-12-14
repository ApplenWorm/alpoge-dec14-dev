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

theorem w559825 (s t : A) : w059037 (s * t) = w059037 s * w059037 t := by
  simp [w059037, MonoidAlgebra.single_mul_single]

theorem w793777 : w059037 (1 : A) = 1 := rfl

theorem w382294 (t : A) (k : ℕ) : w059037 (t ^ k) = w059037 t ^ k := by
  simp [w059037, MonoidAlgebra.single_pow]

theorem w954732 (r s t : A) : w059037 r * v463679 s t = v463679 (r * s) (r * t) := by
  simp only [v463679, ← mul_add, w559825, mul_sub]

theorem w637632 (s t : A) : v463679 s t ∈ w001567 A := Ideal.subset_span ⟨s, t, rfl⟩

theorem w193812 (p : ℕ) [Fact p.Prime] (t : A) : v384309 p A (w059037 t) = WittVector.teichmuller p t := by
  simp [v384309, w059037]

private theorem w076287 (H : AddSubgroup (w335606 A)) (h : ∀ t, w059037 t ∈ H) (χ : w335606 A) : χ ∈ H := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => exact H.add_mem hx hy
  | smul z _ hx => exact H.zsmul_mem hx z

private theorem w287044 {χ : w335606 A} (h : χ ∈ w001567 A) :
    χ ∈ AddSubgroup.closure {x : w335606 A | ∃ s t, x = v463679 s t} := by
  set H := AddSubgroup.closure {x : w335606 A | ∃ s t, x = v463679 s t}
  have w751357 (r : A) : H ≤ H.comap (AddMonoidHom.mulLeft (w059037 r)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, t, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * s, r * t, w954732 r s t⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact AddSubgroup.subset_closure hx
  | zero => exact H.zero_mem
  | add _ _ _ _ hx hy => exact H.add_mem hx hy
  | smul a x _ hx => exact w076287 (H.comap (AddMonoidHom.mulRight x)) (fun r => w751357 r hx) a

private def ev (A : Type) [CommRing A] : w335606 A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem w052609 (t : A) : ev A (w059037 t) = t := by simp [ev, w059037]

private def w402408 (A : Type) [CommRing A] : A →+ w335606 A ⧸ w001567 A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (w059037 t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact w637632 s t

private theorem w708458 {χ : w335606 A} (h : ev A χ = 0) : χ ∈ w001567 A := by
  have key : Ideal.Quotient.mk (w001567 A) χ = w402408 A (ev A χ) := by
    refine w076287 (AddMonoidHom.eqLocus (Ideal.Quotient.mk (w001567 A) : w335606 A →+ w335606 A ⧸ w001567 A)
      ((w402408 A).comp (ev A : w335606 A →+ A))) (fun t => ?_) χ
    change Ideal.Quotient.mk (w001567 A) (w059037 t) = w402408 A (ev A (w059037 t))
    rw [w052609]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

private theorem w290572 (s t b : A) : v463679 s t = v463679 s b + v463679 (s + b) t - v463679 (s + t) b := by
  simp only [v463679, add_right_comm s b t]
  abel

private theorem w988572 {ι K : Type} [Field K] [Infinite K] {χ : w335606 (ι → K)} (h : χ ∈ w001567 (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = v463679 s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (w287044 h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← add_eq_zero_iff_eq_neg'] at hb
  rw [w290572 s t b]
  refine sub_mem (add_mem ?_ ?_) ?_
  · exact AddSubgroup.subset_closure ⟨s, b, fun i => (hb i).1, rfl⟩
  · refine AddSubgroup.subset_closure ⟨s + b, t, fun i => ?_, rfl⟩
    rw [Pi.add_apply, add_right_comm]
    exact (hb i).2
  · exact AddSubgroup.subset_closure ⟨s + t, b, fun i => (hb i).2, rfl⟩

theorem w928778 {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : w335606 (ι → K)} (h : χ ∈ w001567 (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, v463679 (s j) (t j)} := by
  induction n generalizing χ with
  | zero =>
    refine AddSubgroup.closure_mono ?_ (w988572 (by simpa using h))
    rintro _ ⟨s, t, hst, rfl⟩
    exact ⟨fun _ => s, fun _ => t, fun _ => hst, by simp⟩
  | succ n ih =>
    set H := AddSubgroup.closure {x | ∃ s t : Fin (n + 1 + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, v463679 (s j) (t j)}
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun _ _ => add_mem
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulRight y))).2 ?_ (w988572 hx)
    rintro _ ⟨s₀, t₀, h₀, rfl⟩
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulLeft (v463679 s₀ t₀)))).2 ?_ (ih hy)
    rintro _ ⟨s, t, hst, rfl⟩
    refine AddSubgroup.subset_closure ⟨Fin.cons s₀ s, Fin.cons t₀ t, fun j => ?_, ?_⟩
    · exact Fin.cases h₀ hst j
    · rw [Fin.prod_univ_succ (n := n + 1)]
      rfl

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem w964676 : (p : w335606 A) ∈ w001567 A :=
  w708458 (by rw [map_natCast, CharP.cast_eq_zero])

private theorem w941369 : w001567 A ≤ w001567 A * w001567 A ⊔ Ideal.span {(p : w335606 A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (w059037 a) (w059037 b)
  obtain ⟨v, w573381⟩ := exists_add_pow_prime_eq hp (v463679 a b) (w059037 (a + b))
  have hsum : v463679 a b + w059037 (a + b) = w059037 a + w059037 b := by rw [v463679, sub_add_cancel]
  have key : v463679 (frobenius A p a) (frobenius A p b) =
      v463679 a b ^ p + p * (v463679 a b * w059037 (a + b) * v - w059037 a * w059037 b * u) := by
    rw [v463679, ← map_add]
    simp only [frobenius_def, w382294]
    rw [hsum] at w573381
    linear_combination w573381 - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (w637632 a b) p)

private theorem w099209 (n : ℕ) : w001567 A ≤ w001567 A ^ n ⊔ Ideal.span {(p : w335606 A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (w941369 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem w461552 (χ : w335606 A) : (v384309 p A χ).coeff 0 = ev A χ := by
  refine w076287 (AddMonoidHom.eqLocus
    ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp (v384309 p A : w335606 A →+ WittVector p A))
    (ev A : w335606 A →+ A)) (fun t => ?_) χ
  change (v384309 p A (w059037 t)).coeff 0 = ev A (w059037 t)
  rw [w193812, w052609, WittVector.teichmuller_coeff_zero]

private theorem w201965 {n : ℕ} {χ : w335606 A} (h : χ ∈ w001567 A ^ n) :
    (p : WittVector p A) ^ n ∣ v384309 p A χ := by
  have h₁ : (w001567 A).map (v384309 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, w461552]
    simp [v463679, w052609]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem w885865 {n : ℕ} {χ : w335606 A} (h : (p : WittVector p A) ^ n ∣ v384309 p A χ) :
    χ ∈ w001567 A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ w001567 A := by
      refine w708458 ?_
      rw [← w461552 p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (w099209 p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (w201965 p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : v384309 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (w964676 p)

private theorem w708352 (n : ℕ) (x : WittVector p A) :
    (p : WittVector p A) ^ n ∣ x ↔ ∀ j < n, x.coeff j = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

variable {p}

private theorem w466277 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd (k : ℕ) : Odd (p ^ k) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  have h₁ : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      map_neg WittVector.constantCoeff, map_one]
    rfl
  ext k
  have h₂ := dvd_sub_pow_of_dvd_sub h₁ k
  rw [← map_pow, (hodd k).neg_one_pow, (hodd k).neg_one_pow, w708352,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h₂
  exact h₂ k k.lt_succ_self

omit [PerfectRing A p] in
private theorem w391275 {n : ℕ} (t : Fin n → A) (j : Fin n) :
    (∑ i, WittVector.teichmuller p (t i) * (p : WittVector p A) ^ (i : ℕ)).coeff j = t j ^ p ^ (j : ℕ) := by
  rw [WittVector.sum_coeff_eq_coeff_sum, Finset.sum_eq_single j, WittVector.teichmuller_mul_pow_coeff]
  · exact fun i _ hi => WittVector.teichmuller_mul_pow_coeff_of_ne _ (Fin.val_ne_of_ne hi.symm)
  · simp
  · refine fun m => ⟨fun ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Subtype.ext (Fin.ext ?_)⟩
    have ha' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) ha
    have hb' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) hb
    exact ha'.symm.trans hb'

def w998337 (n : ℕ) (h : ℤ) (ξ : WittVector p A) : w335606 A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) • (w059037 (ξ.coeff j ^ p ^ (n - 1 - j)) - w059037 (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh
theorem w563726 (ξ : WittVector p A) {j : ℕ} (hj : j < n) :
    (v384309 p A (w998337 n h ξ)).coeff j = ξ.coeff j ^ p ^ (n - 1) := by
  set τ : Fin n → A := fun i => ξ.coeff i ^ p ^ (n - 1 - i) with hτ
  set S := ∑ i, WittVector.teichmuller p (τ i) * (p : WittVector p A) ^ (i : ℕ) with hS
  have w107972 : v384309 p A (w998337 n h ξ) = ((2 * h : ℤ) : WittVector p A) * S := by
    rw [w998337, map_sum, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub, w193812, w193812, ← neg_one_mul, map_mul, w466277 hp, zsmul_eq_mul]
    push_cast
    ring
  have hdvd : (p : WittVector p A) ^ n ∣ v384309 p A (w998337 n h ξ) - S := by
    obtain ⟨c, hc⟩ := hh.symm.dvd
    refine ⟨c * S, ?_⟩
    rw [w107972, eq_add_of_sub_eq hc]
    push_cast
    ring
  rw [w708352, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at hdvd
  rw [hdvd j hj, w391275 τ ⟨j, hj⟩, hτ]
  simp only
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)]

private theorem w557340 (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    v384309 p A (w998337 n h ξ) - (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  rw [w708352, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro j hj
  rw [w563726 hp hh ξ hj, RingHom.coe_pow, WittVector.iterate_frobenius_coeff]

theorem w828810 (ξ ε : WittVector p A) : w998337 n h (ξ + ε) - (w998337 n h ξ + w998337 n h ε) ∈ w001567 A ^ n := by
  refine w885865 p ?_
  have hsum := (w557340 hp hh (ξ + ε)).sub
    ((w557340 hp hh ξ).add (w557340 hp hh ε))
  convert hsum using 1
  simp only [map_sub, map_add]
  ring

theorem w771015 (z : ℤ) : w998337 n h (z : WittVector p A) - z • w059037 1 ∈ w001567 A ^ n := by
  refine w885865 p ?_
  have hz := w557340 hp hh (z : WittVector p A)
  rw [map_intCast] at hz
  rwa [map_sub, map_zsmul, w793777, map_one, zsmul_one]

end w357961.w560388
