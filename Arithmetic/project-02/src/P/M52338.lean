import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w846737

open w439130.V.w052580

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def v231836 (x : K) : Ω[K⁄L] := x⁻¹ • KaehlerDifferential.D L K x

lemma w773483 : v231836 L (1 : K) = 0 := by
  simp [v231836]

lemma w817935 : v231836 L (0 : K) = 0 := by
  simp [v231836]

lemma w624531 {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : v231836 L (a * b) = v231836 L a + v231836 L b := by
  simp only [v231836, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  rw [show a⁻¹ * b⁻¹ * a = b⁻¹ by rw [mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one],
    show a⁻¹ * b⁻¹ * b = a⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one], add_comm]

lemma w111236 {a : K} (ha : a ≠ 0) : v231836 L a⁻¹ = -v231836 L a := by
  have h := w624531 (L := L) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, w773483] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma w024743 {a : K} (ha : a ≠ 0) (n : ℕ) : v231836 L (a ^ n) = (n : K) • v231836 L a := by
  induction n with
  | zero => simp [w773483]
  | succ n ih =>
    rw [pow_succ, w624531 (pow_ne_zero n ha) ha, ih, Nat.cast_succ, add_smul, one_smul]

lemma w919745 {a : K} (ha : a ≠ 0) (j : ℤ) : v231836 L (a ^ j) = (j : K) • v231836 L a := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact w024743 ha n
  · rw [zpow_negSucc, w111236 (pow_ne_zero _ ha), w024743 ha, Int.cast_negSucc, neg_smul]

lemma w883336 {O : ValuationSubring K} {π y : K} (h : v454792 O π) (hy : y ≠ 0) :
    ∃ (j : ℤ) (w : K), O.valuation w = 1 ∧ v231836 L y = (j : K) • v231836 L π + v231836 L w := by
  obtain ⟨hu, hd⟩ := h
  have hπ : π ≠ 0 := hu.1
  obtain ⟨j, hj⟩ := hd y hy
  have w236690 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ
  have w600265 : π ^ j ≠ 0 := zpow_ne_zero j hπ
  refine ⟨j, y * (π ^ j)⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv₀, map_zpow₀, hj, mul_inv_cancel₀ (zpow_ne_zero j w236690)]
  · have hw : y * (π ^ j)⁻¹ ≠ 0 := mul_ne_zero hy (inv_ne_zero w600265)
    have hyw : y = π ^ j * (y * (π ^ j)⁻¹) := by
      rw [mul_left_comm, mul_inv_cancel₀ w600265, mul_one]
    conv_lhs => rw [hyw]
    rw [w624531 w600265 hw, w919745 hπ]

variable (L) in
def lam (n : ℕ) (v : Fin n → K) : ExteriorAlgebra K Ω[K⁄L] :=
  ExteriorAlgebra.ιMulti K n fun i => v231836 L (v i)

lemma w706879 (n : ℕ) (v : Fin (n + 1) → K) :
    lam L (n + 1) v = ExteriorAlgebra.ι K (v231836 L (v 0)) * lam L n (fun i => v i.succ) := by
  rw [lam, ExteriorAlgebra.ιMulti_succ_apply]
  rfl

lemma w304828 (n : ℕ) (c : K) (y : Fin n → K) :
    (((c / ∏ i, y i) • w172914 L n y : ⋀[K]^n Ω[K⁄L]) : ExteriorAlgebra K Ω[K⁄L]) =
      c • lam L n y := by
  rw [Submodule.coe_smul, w172914, exteriorPower.ιMulti_apply_coe, lam, div_eq_mul_inv,
    ← Finset.prod_inv_distrib, mul_smul]
  congr 1
  simp only [v231836]
  rw [AlternatingMap.map_smul_univ]

variable (L) in
def w681938 (O O' : ValuationSubring K) (π : K) (n : ℕ) (x : ExteriorAlgebra K Ω[K⁄L]) : Prop :=
  ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin n → K) (g' : Fin t' → K)
    (u' : Fin t' → Fin (n + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
    (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧
    x = ∑ a, g a • (ExteriorAlgebra.ι K (v231836 L π) * lam L n (u a)) + ∑ a, g' a • lam L (n + 1) (u' a)

variable {O O' : ValuationSubring K} {π : K} {n : ℕ}

lemma w842307 : w681938 L O O' π n 0 :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

lemma w806064 {x y : ExteriorAlgebra K Ω[K⁄L]} (hx : w681938 L O O' π n x) (hy : w681938 L O O' π n y) :
    w681938 L O O' π n (x + y) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  obtain ⟨s, s', f, v, f', v', w456038, w475049, rfl⟩ := hy
  refine ⟨t + s, t' + s', Fin.append g f, Fin.append u v, Fin.append g' f', Fin.append u' v',
    ?_, ?_, ?_⟩
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h1 a
    · simpa using w456038 a
  · intro a
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa using h2 a
    · simpa using w475049 a
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

lemma w427915 {c : K} (hc : c ∈ O') {x : ExteriorAlgebra K Ω[K⁄L]} (hx : w681938 L O O' π n x) :
    w681938 L O O' π n (c • x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  refine ⟨t, t', fun a => c * g a, u, fun a => c * g' a, u',
    fun a => ⟨mul_mem hc (h1 a).1, (h1 a).2⟩, fun a => ⟨mul_mem hc (h2 a).1, (h2 a).2⟩, ?_⟩
  simp only [smul_add, Finset.smul_sum, smul_smul]

lemma w435672 {ι : Type} (s : Finset ι) (x : ι → ExteriorAlgebra K Ω[K⁄L])
    (hx : ∀ a ∈ s, w681938 L O O' π n (x a)) : w681938 L O O' π n (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w842307
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w806064 (hx a (Finset.mem_insert_self a s))
      (ih fun b hb => hx b (Finset.mem_insert_of_mem hb))

lemma w238438 (h : v454792 O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    w681938 L O O' π m (ExteriorAlgebra.ι K (v231836 L y) * lam L m u) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [w817935] using (w842307 : w681938 L O O' π m 0)
  obtain ⟨j, w, hw, hdl⟩ := w883336 (L := L) h hy
  refine ⟨1, 1, ![(j : K)], ![u], ![1], ![Fin.cons w u], ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    exact ⟨intCast_mem O' j, hu⟩
  · intro a
    fin_cases a
    refine ⟨one_mem O', fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, w706879]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, one_smul, hdl, map_add,
      map_smul, add_mul, smul_mul_assoc]

lemma w833238 (h : v454792 O π) (y : K) (m : ℕ) (u : Fin m → K)
    (hu : ∀ i, O.valuation (u i) = 1) :
    w681938 L O O' π (m + 1)
      (ExteriorAlgebra.ι K (v231836 L y) * (ExteriorAlgebra.ι K (v231836 L π) * lam L m u)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [w817935] using (w842307 : w681938 L O O' π (m + 1) 0)
  obtain ⟨j, w, hw, hdl⟩ := w883336 (L := L) h hy
  refine ⟨1, 0, ![-1], ![Fin.cons w u], Fin.elim0, Fin.elim0, ?_, fun a => a.elim0, ?_⟩
  · intro a
    fin_cases a
    refine ⟨neg_mem (one_mem O'), fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hw
    · simpa using hu i
  · rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, w706879]
    simp only [Matrix.cons_val_zero, Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, hdl,
      map_add, map_smul, add_mul, smul_mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
      smul_zero, zero_add]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := K) (v231836 L w) (v231836 L π)),
      neg_mul]

lemma w849955 (h : v454792 O π) (y : K) {x : ExteriorAlgebra K Ω[K⁄L]}
    (hx : w681938 L O O' π n x) : w681938 L O O' π (n + 1) (ExteriorAlgebra.ι K (v231836 L y) * x) := by
  obtain ⟨t, t', g, u, g', u', h1, h2, rfl⟩ := hx
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine w806064 (w435672 _ _ fun a _ => ?_) (w435672 _ _ fun a _ => ?_)
  · rw [mul_smul_comm]
    exact w427915 (h1 a).1 (w833238 h y n (u a) (h1 a).2)
  · rw [mul_smul_comm]
    exact w427915 (h2 a).1 (w238438 h y (n + 1) (u' a) (h2 a).2)

lemma w561022 (h : v454792 O π) : ∀ (p : ℕ) (y : Fin (p + 1) → K), w681938 L O O' π p (lam L (p + 1) y)
  | 0, y => by
    rw [w706879]
    exact w238438 h (y 0) 0 _ (fun i => i.elim0)
  | p + 1, y => by
    rw [w706879]
    exact w849955 h (y 0) (w561022 h p _)

end w846737

theorem w846737 : v265048 := by
  intro L K _ _ _ p O O' π ω h w463900
  obtain ⟨t, c, y, hc, rfl⟩ := w463900
  have w800729 : w846737.w681938 L O O' π p
      ((v489398 L (fun a => c a / ∏ i, y a i) y : ⋀[K]^(p + 1) Ω[K⁄L]) :
        ExteriorAlgebra K Ω[K⁄L]) := by
    simp only [v489398, Submodule.coe_sum, w846737.w304828]
    exact w846737.w435672 _ _ fun a _ =>
      w846737.w427915 (hc a) (w846737.w561022 h p (y a))
  obtain ⟨t, t', g, u, g', u', h1, h2, he⟩ := w800729
  refine ⟨t, t', g, u, g', u', h1, h2, ?_⟩
  apply Subtype.ext
  rw [he]
  simp only [v489398, Submodule.coe_add, Submodule.coe_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [show π * ∏ i, u a i = ∏ i, (Fin.cons π (u a) : Fin (p + 1) → K) i by
      rw [Fin.prod_cons], w846737.w304828, w846737.w706879]
    simp only [Fin.cons_zero, Fin.cons_succ]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [w846737.w304828]

end w439130.w691679
