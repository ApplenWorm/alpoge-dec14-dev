import Mathlib
import P.M16410
import P.M13901
import P.M87824
import P.M62630
import P.M72770
import P.M96336
import P.M21854

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M.w819004

open MvPolynomial w733392 w733392.M w733392.E w733392.G IntermediateField w733392.M.w367814

noncomputable section

section w192698
variable {w871030 : Type} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030)

theorem w746053 {j : Fin 10} (hj : j.val + 1 < z) : η j ∈ w943568 z η :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

theorem w159824 (d : Derivation ℚ w871030 w871030)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) = 0) : ∀ x ∈ w943568 z η, d x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => exact d.map_algebraMap c
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem w035539 (d : Derivation ℚ w871030 w871030)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) ∈ w943568 z η) : ∀ x ∈ w943568 z η, d x ∈ w943568 z η := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => rw [d.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem w317472 (d : Derivation ℚ w871030 w871030) (hk : ∀ x ∈ w943568 z η, d x = 0) :
    ∃ w396367 : Derivation (w943568 z η) w871030 w871030, ⇑w396367 = ⇑d := by
  let L : w871030 →ₗ[w943568 z η] w871030 :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def]
        have : d (algebraMap (w943568 z η) w871030 c) = 0 := hk _ c.2
        rw [this, mul_zero, add_zero] }
  exact ⟨Derivation.mk' L fun a b => d.leibniz a b, rfl⟩

theorem w818040 (w : Fin 10) (d : Derivation ℚ w871030 w871030) (hk : ∀ x ∈ w943568 z η, d x ∈ w943568 z η)
    (hσ : d (η w) ∈ w943568 z η) : w409650 (κ := w943568 z η) (η w) (d.restrictScalars ℤ) := by
  intro p
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1),
    (Polynomial.C ⟨d (p.coeff j), hk _ (p.coeff j).2⟩ * Polynomial.X ^ j +
      Polynomial.C (p.coeff j * (j : w943568 z η) * ⟨d (η w), hσ⟩) * Polynomial.X ^ (j - 1)), ?_⟩
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Derivation.coe_restrictScalars, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_natCast,
    Algebra.algebraMap_self, RingHom.id_apply, IntermediateField.algebraMap_apply]
  rw [show (algebraMap ℕ w871030) j = (j : w871030) from rfl]
  ring

theorem w187341 (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (w943568 z η) {η w}).restrictScalars ℚ = w215002 z η := by
  refine (IntermediateField.adjoin_adjoin_left ℚ (η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  rw [w215002]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff, w009923]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j.val + 1 < z
    · exact Or.inl ⟨j, h, rfl⟩
    · right; congr 1; ext; omega

omit [CharZero w871030] in
theorem w458853 (nu : AddValuation w871030 (WithTop ℤ)) (e : ℕ) (d : Derivation ℤ w871030 w871030)
    (h : ∀ f : w871030, nu f ≤ nu (d f) + ((e : ℤ) : WithTop ℤ)) :
    ∀ (k : ℤ) (f : w871030), w961495 nu k f → w961495 nu (k - e) (d f) := by
  intro k f hf
  unfold w961495 at *
  have h1 := le_trans hf (h f)
  cases w641150 : nu (d f) with
  | top => exact le_top
  | coe b =>
    rw [w641150, ← WithTop.coe_add] at h1
    have : k ≤ b + e := by exact_mod_cast h1
    exact_mod_cast (show k - e ≤ b by omega)

end w192698

section Gen
variable {w871030 : Type} [Field w871030] [CharZero w871030]

theorem w205551 {k : ℤ} {x : WithTop ℤ} (h : ((k : ℤ) : WithTop ℤ) < x) : ((k + 1 : ℤ) : WithTop ℤ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe b => have : k < b := by exact_mod_cast h
             exact_mod_cast (show k + 1 ≤ b by omega)

theorem w487932 {z : ℕ} {η : Fin 10 → w871030} {σ : w871030} (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030)
    (w161318 : w932045 (κ := w943568 z η) σ nu π) : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ w871030 c) = 0 := by
  intro c hc
  have := w161318.1 (algebraMap ℚ (w943568 z η) c) (by simpa using hc)
  rwa [← IsScalarTower.algebraMap_apply] at this

theorem w444801 {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → w871030} (hG : w802876 z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030)
    (w161318 : w932045 (κ := w943568 z η) (η w) nu π) (p : MvPolynomial (Fin 10) ℤ) :
    w961495 nu 0 (aeval η p) := by
  have hQ := w487932 nu π w161318
  have hs : ∀ x ∈ w608704 z η, 0 ≤ nu x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      by_cases h : j.val + 1 < z
      · exact w733392.G.w530636.w454708 nu w161318.1 ⟨η j, w746053 z η h⟩
      · have : j = w := Fin.ext (by simp [w009923] at hj; omega)
        subst this; exact w161318.2.1
    | algebraMap c => exact w733392.G.w530636.w454708 nu hQ c
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (nu.map_add x y)
    | mul x y _ _ hx hy => rw [nu.map_mul]; exact add_nonneg hx hy
  have hη : ∀ i, w961495 nu 0 (η i) := fun i => by
    simpa [w961495] using w733392.G.w530636.v474436 nu (w608704 z η) hs (hG.2.2.1 i)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ w871030 a = algebraMap ℚ w871030 (a : ℚ) by simp]
    exact w030267 nu hQ _
  | add p q hp hq => rw [map_add]; exact w778331 nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using w058150 nu hp (hη n)

theorem transfer {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → w871030} (hG : w802876 z δ ξ m η)
    (G : MvPolynomial (Fin 10) ℤ) (h : aeval η G = 0) : aeval ξ G = 0 := by
  have := hG.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G)
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at this
  exact this h

theorem v378757 (p : w550267 ℤ) : map (algebraMap ℤ ℚ) (D ℤ p) = D ℚ (map (algebraMap ℤ ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : D ℤ (C a : w550267 ℤ) = 0 := by
      rw [show (C a : w550267 ℤ) = algebraMap ℤ (w550267 ℤ) a from rfl, Derivation.map_algebraMap]
    have h2 : D ℚ (C (algebraMap ℤ ℚ a) : w550267 ℚ) = 0 := by
      rw [show (C (algebraMap ℤ ℚ a) : w550267 ℚ) = algebraMap ℚ (w550267 ℚ) (algebraMap ℤ ℚ a) from rfl,
        Derivation.map_algebraMap]
    rw [h1, map_zero, map_C, h2]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    have hX : map (algebraMap ℤ ℚ) (D ℤ (X n)) = D ℚ (X n) := by
      fin_cases n <;> simp [w769092]
    rw [Derivation.leibniz, map_add, map_mul, map_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hX, hp, map_X]

theorem w946847 (y : Fin 5 → w871030) (j : ℕ) (i : Fin 5) :
    aeval y ((D ℤ)^[j] (X i)) = aeval y ((D ℚ)^[j] (X i)) := by
  have : ∀ p : w550267 ℤ, map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) = (D ℚ)^[j] (map (algebraMap ℤ ℚ) p) := by
    induction j with
    | zero => intro p; rfl
    | succ j ih => intro p; rw [Function.iterate_succ_apply', v378757, ih, Function.iterate_succ_apply']
  rw [← aeval_map_algebraMap ℚ, this, map_X]

theorem w652918 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030) (μ : ℕ) (i : Fin 5) :
    aeval η (bind₁ lam (w022117 μ i)) / (μ.factorial : w871030) =
      w656543 lam η i - ev (w140923 lam η) (w312948 lam η) μ (w917679 (X i)) := by
  have hf : (μ.factorial : w871030) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hf]
  simp only [w022117, ev, w917679, map_sub, map_mul, map_sum, map_pow, map_natCast, w827330, w171756,
    bind₁_X_right, PowerSeries.coeff_mk, map_smul, aeval_bind₁, aeval_X, w656543, w140923, w312948]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j.factorial ∣ μ.factorial :=
      Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hj)
    have w410702 : (j.factorial : w871030) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_div hj' w410702, w946847, Algebra.smul_def, map_inv₀, map_natCast]
    field_simp
    rw [mul_comm]; rfl

theorem w920308 (d : Derivation ℚ w871030 w871030) (η : Fin 10 → w871030) (p : MvPolynomial (Fin 10) ℤ) :
    d (aeval η p) = ∑ j, aeval η (pderiv j p) * d (η j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ w871030 a = algebraMap ℚ w871030 (a : ℚ) by simp, d.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

end Gen

section Main
open w733392.M.w697618

theorem w424323 (w273042 : w733392.E.w859153) (w208112 : w733392.E.w854122) (w123426 : w733392.E.w029105) (w722516 : w733392.M.w961068) :
    w733392.M.w030224 := by
  intro F _ _ y q w312585 w305340 w710418 z δ ξ lam mu m hδ hz hSt w871030 _ _ η d w282145 hr0 w637352 w hw w959680 i hi n n'
    hn hn' w143865 nu π w161318 w068953
  by_contra H
  push_neg at H
  set Y := w140923 lam η with w948063
  set Q := w656543 lam η with w308868
  have hQ := w487932 nu π w161318
  have hO := w444801 w282145 w hw nu π w161318
  have hy : ∀ j, w961495 nu 0 (Y j) := fun j => hO _
  have hq : ∀ j, w961495 nu 0 (Q j) := fun j => hO _
  have hr : ∀ Z : Fin 5 → w871030, aeval Z (w575353 ℤ) = 0 → 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 := by
    intro Z h; simp [w575353, w545725, w192082] at h; linear_combination h
  have w932241 := hr Y hr0.1
  have hrq := hr Q hr0.2
  have w713276 : ∀ Z : Fin 5 → w871030, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 0 ≠ 0 ∧ Z 0 ≠ 1 := by
    intro Z w512847
    exact ⟨fun h => by rw [h] at w512847; simp at w512847, fun h => by rw [h] at w512847; simp at w512847⟩
  have ht : w961495 nu 1 (Q 0 - Y 0) := by
    have h0 : ((0 : ℤ) : WithTop ℤ) < nu (Q 0 - Y 0) := w068953
    have := w205551 h0
    simpa [w961495] using this
  have hg : ∀ j ∈ ({2, 3, 4} : Finset (Fin 5)),
      w961495 nu ((w543874 δ : ℕ) + 1) (ev Y (Q 0 - Y 0) (w543874 δ) (w917679 (X j)) - Q j) := by
    intro j hj
    have h1 := H j hj
    rw [w652918] at h1
    have h3 := w621548 nu (w205551 (k := ((w543874 δ : ℕ) : ℤ)) (by exact_mod_cast h1))
    rw [neg_sub] at h3
    exact h3
  have hwz : w.val < z := by omega
  have w368782 : ∀ x ∈ w943568 z η, d w x = 0 := w159824 z η (d w) fun j hj => by
    rw [w637352 w hwz j (by omega), if_neg (fun h => by subst h; omega)]
  obtain ⟨w396367, w223204⟩ := w317472 z η (d w) w368782
  have hσ1 : d w (η w) = 1 := by rw [w637352 w hwz w hwz, if_pos rfl]
  have w592256 : Transcendental (w943568 z η) (η w) :=
    w733392.M.w668414.w267590 w396367 (by rw [w223204, hσ1]; exact one_ne_zero)
  have w099518 := w187341 z η w hw
  have hfin : FiniteDimensional (IntermediateField.adjoin (w943568 z η) {η w}) w871030 := by
    have h := w282145.2.2.2.2.1; rw [← w099518] at h; exact h
  have hrank : Module.finrank (IntermediateField.adjoin (w943568 z η) {η w}) w871030 ≤ w687699 δ := by
    have h := w282145.2.2.2.2.2.1; rw [← w099518] at h; exact h
  set e := Module.finrank (IntermediateField.adjoin (w943568 z η) {η w}) w871030
  have w700477 : ∀ j : Fin 10, j.val < z → ∀ (k : ℤ) (f : w871030), w961495 nu k f → w961495 nu (k - e) (d j f) := by
    intro j hj
    have hgen : ∀ l : Fin 10, l.val + 1 < z → d j (η l) ∈ w943568 z η := fun l hl => by
      rw [w637352 j hj l (by omega)]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    have hσ : d j (η w) ∈ w943568 z η := by
      rw [w637352 j hj w hwz]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    exact w458853 nu e ((d j).restrictScalars ℤ)
      (w733392.G.w972135 (w943568 z η) w871030 (η w) w592256 hfin nu π w161318 _
        (w818040 z η w (d j) (w035539 z η (d j) hgen) hσ))
  have w750152 : ∀ (Z : Fin 5 → F) (w996693 : Fin 5 → Fin 10), (∀ j, aeval ξ (lam (w996693 j)) = Z j) →
      aeval Z (v601280 ℤ) ≠ 0 → aeval η (bind₁ (fun j => lam (w996693 j)) (v601280 ℤ)) ≠ 0 := by
    intro Z w996693 w512847 w183632 h0
    apply w183632
    have := transfer w282145 _ h0
    rw [aeval_bind₁] at this
    have hf : (fun j => aeval ξ (lam (w996693 j))) = Z := funext w512847
    rwa [hf] at this
  have w221956 : ∀ j, aeval ξ (lam (Fin.castAdd 5 j)) = y j := fun j => by rw [hSt.2.2.1]; exact Fin.append_left y q j
  have w921384 : ∀ j, aeval ξ (lam (Fin.natAdd 5 j)) = q j := fun j => by
    rw [hSt.2.2.1]; exact Fin.append_right y q j
  have w991596 := w750152 y (Fin.castAdd 5) w221956 w312585.2
  have w600551 := w750152 q (Fin.natAdd 5) w921384 w305340.2
  have w797225 : aeval Y (v601280 ℤ) ≠ 0 := by rw [aeval_bind₁] at w991596; exact w991596
  have w936918 : aeval Q (v601280 ℤ) ≠ 0 := by rw [aeval_bind₁] at w600551; exact w600551
  have htne : Q 0 - Y 0 ≠ 0 := by
    intro h0; apply w710418
    have := transfer w282145 (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) (by rw [map_sub]; exact h0)
    rw [map_sub, w221956, w921384] at this; exact this
  have hΔ : aeval η (v774328 z m) ≠ 0 := by
    intro h0
    have := transfer w282145 _ h0
    simp only [v774328, map_prod] at this
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 this
    exact (hSt.2.2.2.2 j (by simpa [w534134] using hj)).2 hj0
  have w391890 : w916375 z lam m η ≠ 0 := mul_ne_zero (mul_ne_zero hΔ w797225) w936918
  obtain ⟨w110838, hnl, -⟩ := w733392.M.w461500 w871030 (d w) Y w797225
  have hC := w208112 F w871030 z δ ξ lam mu m η (by omega) hSt.2.1 hSt.2.2.2.1 w282145 w391890
  have w280487 : ∀ k φ ψ, φ ∈ w196953 z δ lam m η k → ψ ∈ w196953 z δ lam m η k → φ + ψ ∈ w196953 z δ lam m η k :=
    fun k φ ψ h1 h2 => ((hC.1 k).2 φ ψ h1 h2).1
  have w027993 : ∀ k φ, φ ∈ w196953 z δ lam m η k → -φ ∈ w196953 z δ lam m η k :=
    fun k φ h => ((hC.1 k).2 φ φ h h).2
  have w358874 : ∀ k φ ψ, φ ∈ w196953 z δ lam m η k → ψ ∈ w196953 z δ lam m η k → φ - ψ ∈ w196953 z δ lam m η k :=
    fun k φ ψ h1 h2 => by rw [sub_eq_add_neg]; exact w280487 k _ _ h1 (w027993 k _ h2)
  have w386288 : ∀ k, (0 : w871030) ∈ w196953 z δ lam m η k := fun k => (hC.1 k).1
  have w336052 : ∀ k k' φ, k ≤ k' → φ ∈ w196953 z δ lam m η k → φ ∈ w196953 z δ lam m η k' :=
    fun k k' φ h hφ => hC.2.2.1 k k' h hφ
  have w318516 : ∀ k k' k'' φ ψ, φ ∈ w196953 z δ lam m η k → ψ ∈ w196953 z δ lam m η k' → k + k' ≤ k'' →
      φ * ψ ∈ w196953 z δ lam m η k'' := fun k k' k'' φ ψ h1 h2 h3 => w336052 _ _ _ h3 (hC.2.1 k k' φ ψ h1 h2)
  have w510396 : ∀ k φ, φ ∈ w196953 z δ lam m η k → w396367 φ ∈ w196953 z δ lam m η (k + 2) := fun k φ h => by
    rw [w223204]; exact hC.2.2.2 (d w) w hwz (w637352 w hwz) k φ h
  have w784751 : ∀ (c : ℚ) k, algebraMap ℚ w871030 c ∈ w196953 z δ lam m η k := fun c k =>
    w336052 0 k _ (Nat.zero_le _) ⟨C c, by simp, by simp⟩
  have w585435 : ∀ j, (lam j).totalDegree ≤ 1 := fun j => (hSt.2.1.1 j).1.totalDegree_le
  have w675174 : (v601280 ℤ).totalDegree ≤ 3 := by
    unfold v601280 w987438 w891027; exact le_trans (w208890 (w631318 3 (v608009 _)) (w631318 2 (v608009 _))) (by norm_num)
  have w779334 : (v774328 z m).totalDegree ≤ 10 * δ := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j hj =>
      ((w733392.E.w062303.w585398 j (m j)).trans (Nat.sub_le _ _)).trans
        (hSt.2.2.2.1 j (by simpa [w534134] using hj)).2.1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hby : (bind₁ (fun j => lam (Fin.castAdd 5 j)) (v601280 ℤ)).totalDegree ≤ 3 :=
    (w032075 _ (fun j => w585435 _) _).trans w675174
  have hbq : (bind₁ (fun j => lam (Fin.natAdd 5 j)) (v601280 ℤ)).totalDegree ≤ 3 :=
    (w032075 _ (fun j => w585435 _) _).trans w675174
  set w525056 := v774328 z m * bind₁ (fun j => lam (Fin.castAdd 5 j)) (v601280 ℤ) *
    bind₁ (fun j => lam (Fin.natAdd 5 j)) (v601280 ℤ) with w140876
  have w379561 : aeval η w525056 = w916375 z lam m η := by
    simp only [w140876, map_mul, aeval_bind₁, w916375]; rfl
  have w479581 : w525056.totalDegree ≤ 10 * δ + 6 := (w683508 (w683508 w779334 hby) hbq).trans (by omega)
  have fint : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 19 * δ → aeval η p ∈ w196953 z δ lam m η 1 := by
    intro p hp
    refine ⟨map (algebraMap ℤ ℚ) (p * w525056), (w404248 _ _).trans ((w683508 hp w479581).trans (by omega)), ?_⟩
    rw [aeval_map_algebraMap, map_mul, w379561, pow_one, mul_div_assoc, div_self w391890, mul_one]
  have w722820 : Y 1 ∈ w196953 z δ lam m η 1 := fint _ ((w585435 _).trans (by omega))
  have w146387 : Q 1 ∈ w196953 z δ lam m η 1 := fint _ ((w585435 _).trans (by omega))
  have w038255 : Q 0 - Y 0 ∈ w196953 z δ lam m η 1 := by
    have := fint (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) ((w208890 (w585435 _) (w585435 _)).trans (by omega))
    rwa [map_sub] at this
  have w614528 : aeval Q (v601280 ℤ) ∈ w196953 z δ lam m η 1 := by
    have := fint _ (hbq.trans (by omega)); rwa [aeval_bind₁] at this
  choose G hG using w273042 F w871030 z δ ξ m η (d w) w (by omega) hSt.2.2.2.1 w282145 hΔ hwz (w637352 w hwz)
  have w197245 : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 1 → w396367 (aeval η p) ∈ w196953 z δ lam m η 1 := by
    intro p hp
    refine ⟨(∑ j, map (algebraMap ℤ ℚ) (pderiv j p) * G j) *
      map (algebraMap ℤ ℚ) (bind₁ (fun j => lam (Fin.castAdd 5 j)) (v601280 ℤ) *
        bind₁ (fun j => lam (Fin.natAdd 5 j)) (v601280 ℤ)), ?_, ?_⟩
    · refine (w683508 ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
        w683508 ((w404248 _ _).trans ((w733392.E.w062303.w585398 j p).trans (Nat.sub_le _ _)))
          (hG j).1)) ((w404248 _ _).trans (w683508 hby hbq))).trans ?_
      nlinarith
    · rw [pow_one, eq_div_iff w391890, ← w379561, w223204, w920308]
      simp only [w140876, map_mul, map_sum, aeval_map_algebraMap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hG j).2]; ring
  have w466101 : w396367 (Y 0) ∈ w196953 z δ lam m η 1 := w197245 _ (w585435 _)
  have w170704 : w396367 (Q 0) ∈ w196953 z δ lam m η 1 := w197245 _ (w585435 _)
  have hBK : ∀ Z : Fin 5 → w871030, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 1 ∈ w196953 z δ lam m η 1 →
      ∀ a b, w934579 (Z 0) a b ∈ w196953 z δ lam m η 1 := by
    intro Z w512847 w081952 a b
    rw [← w185829 nu hQ w512847]
    have hc : Z 1 * Z 0 * (Z 0 - 1) = 1 / 2 := by linear_combination w512847 / 2
    have h2 : (2 : w871030) ∈ w196953 z δ lam m η 0 := by simpa using w784751 2 0
    have hh : (2⁻¹ : w871030) ∈ w196953 z δ lam m η 1 := by simpa using w784751 2⁻¹ 1
    have h1 : (1 : w871030) ∈ w196953 z δ lam m η 1 := by simpa using w784751 1 1
    fin_cases a <;> fin_cases b <;> simp [w227202, w279570, w192082, w234395, w545725, hc] <;>
      (first | exact w386288 1 | exact w081952 | exact w027993 1 _ hh | exact w027993 1 _ h1 |
        exact w318516 0 1 1 _ _ h2 w081952 (by norm_num))
  have w349350 := hBK Y w932241 w722820
  have w407423 := hBK Q hrq w146387
  have hnab : ∀ Z : Fin 5 → w871030, (∀ a b, w934579 (Z 0) a b ∈ w196953 z δ lam m η 1) → w396367 (Z 0) ∈ w196953 z δ lam m η 1 →
      ∀ k (v : Fin 3 → w871030), (∀ r, v r ∈ w196953 z δ lam m η k) → ∀ r, w120220 w396367 (Z 0) v r ∈ w196953 z δ lam m η (k + 2) := by
    intro Z hB w579870 k v w573381 r
    simp only [w120220, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine w358874 _ _ _ (w510396 k _ (w573381 r)) (w318516 1 (k + 1) _ _ _ w579870 (w280487 _ _ _ (w280487 _ _ _
      (w318516 1 k _ _ _ (hB r 0) (w573381 0) (by omega)) (w318516 1 k _ _ _ (hB r 1) (w573381 1) (by omega)))
      (w318516 1 k _ _ _ (hB r 2) (w573381 2) (by omega))) (by omega))
  have w821403 : ∀ (M : Matrix (Fin 3) (Fin 3) w871030) (w450000 w456038 w475049 : ℕ), (∀ a, M a 0 ∈ w196953 z δ lam m η w450000) →
      (∀ a, M a 1 ∈ w196953 z δ lam m η w456038) → (∀ a, M a 2 ∈ w196953 z δ lam m η w475049) →
      M.det ∈ w196953 z δ lam m η (w450000 + w456038 + w475049) := by
    intro M w450000 w456038 w475049 h0 h1 h2
    have w823203 : ∀ (x y u : w871030) (w488808 w091031 w484959 : ℕ), x ∈ w196953 z δ lam m η w488808 → y ∈ w196953 z δ lam m η w091031 →
        u ∈ w196953 z δ lam m η w484959 → w488808 + w091031 + w484959 = w450000 + w456038 + w475049 → x * y * u ∈ w196953 z δ lam m η (w450000 + w456038 + w475049) :=
      fun x y u w488808 w091031 w484959 hx hy hu he => w318516 (w488808 + w091031) w484959 _ _ _ (w318516 w488808 w091031 _ _ _ hx hy le_rfl) hu (by omega)
    rw [Matrix.det_fin_three]
    refine w358874 _ _ _ (w280487 _ _ _ (w280487 _ _ _ (w358874 _ _ _ (w358874 _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact w823203 _ _ _ w450000 w456038 w475049 (h0 0) (h1 1) (h2 2) rfl
    · exact w823203 _ _ _ w450000 w475049 w456038 (h0 0) (h2 1) (h1 2) (by omega)
    · exact w823203 _ _ _ w456038 w450000 w475049 (h1 0) (h0 1) (h2 2) (by omega)
    · exact w823203 _ _ _ w456038 w475049 w450000 (h1 0) (h2 1) (h0 2) (by omega)
    · exact w823203 _ _ _ w475049 w450000 w456038 (h2 0) (h0 1) (h1 2) (by omega)
    · exact w823203 _ _ _ w475049 w456038 w450000 (h2 0) (h1 1) (h0 2) (by omega)
  have w509288 := w722516 F (w178212 y q) z δ ξ lam mu m w871030 η (d i) i hδ hSt w282145 w391890 hi (w637352 i hi)
  have w484146 : ∀ r, n r ∈ w196953 z δ lam m η 1 := w509288.1 n hn
  have w373132 : ∀ r, n' r ∈ w196953 z δ lam m η 1 := w509288.2 n' hn'
  have c1 := hnab Y w349350 w466101 1 n w484146
  have c2 := hnab Y w349350 w466101 _ _ c1
  have w915672 := hnab Y w349350 w466101 _ _ c2
  have w306810 := hnab Q w407423 w170704 1 n' w373132
  have w895170 := hnab Q w407423 w170704 _ _ w306810
  have w688658 := hnab Q w407423 w170704 _ _ w895170
  have w419782 : (w268184 w396367 (Y 0) n).det ∈ w196953 z δ lam m η 9 :=
    w821403 _ 1 3 5 (fun a => by simpa [w268184] using w484146 a) (fun a => by simpa [w268184] using c1 a)
      (fun a => by simpa [w268184] using c2 a)
  have w851643 : ∀ r, ((w268184 w396367 (Y 0) n).det • w120220 w396367 (Q 0) (w120220 w396367 (Q 0) (w120220 w396367 (Q 0) n')) -
      (w268184 w396367 (Q 0) n').mulVec ((w268184 w396367 (Y 0) n).adjugate.mulVec
        (w120220 w396367 (Y 0) (w120220 w396367 (Y 0) (w120220 w396367 (Y 0) n))))) r ∈ w196953 z δ lam m η 16 := by
    intro r
    rw [← Matrix.cramer_eq_adjugate_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cramer_apply]
    refine w358874 _ _ _ (w318516 9 7 _ _ _ w419782 (w688658 r) le_rfl) (w280487 _ _ _ (w280487 _ _ _ ?_ ?_) ?_)
    · refine w318516 1 15 _ _ _ (by simpa [w268184] using w373132 r) (w821403 _ 7 3 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, w268184] <;> first | exact w915672 a | exact c1 a | exact c2 a
    · refine w318516 3 13 _ _ _ (by simpa [w268184] using w306810 r) (w821403 _ 1 7 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, w268184] <;> first | exact w915672 a | exact w484146 a | exact c2 a
    · refine w318516 5 11 _ _ _ (by simpa [w268184] using w895170 r) (w821403 _ 1 3 7 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, w268184] <;> first | exact w915672 a | exact w484146 a | exact c1 a
  have hε := w123426 F w871030 z δ ξ lam mu m η w hw hδ hSt.2.1 hSt.2.2.2.1 w282145 w391890 nu π w161318
  have w739633 : ∀ φ (k : ℕ), φ ∈ w196953 z δ lam m η k → k ≤ 20 → φ ≠ 0 →
      ((-(w513320 δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((w513320 δ : ℕ) : ℤ) : WithTop ℤ) :=
    fun φ k h hk w713276 => hε φ (w336052 k 20 φ hk h) w713276
  have hnb : ∀ r, w961495 nu (-((w513320 δ : ℕ) : ℤ)) (n r) := by
    intro r
    by_cases h0 : n r = 0
    · rw [h0]; exact w874764 nu _
    · exact (w739633 _ 1 (w484146 r) (by norm_num) h0).1
  have w181343 : w192698 (η w) w396367 (Y 0) := ⟨w592256, hfin, by rw [w223204]; exact w959680, (w713276 Y w932241).1, (w713276 Y w932241).2⟩
  have w090100 := w733392.M.w327705 (w943568 z η) w871030 (η w) w396367 (Y 0) w181343 n w143865
  have w132538 : aeval Q (v601280 ℚ) = aeval Q (v601280 ℤ) := by simp [v601280, w987438, w891027]
  have hrk : e ≤ δ ^ 10 := hrank
  have hμ : δ ^ 28 = δ * δ ^ 27 := by ring
  have w020515 : δ ^ 10 ≤ δ ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine w171944 nu hQ w396367 π w161318.2.2 hy hq ht w932241 hrq (w543874 δ) ?_ hg (d i) (d w) w223204.symm e (w513320 δ)
    (w513320 δ) (w513320 δ) (w513320 δ) (w513320 δ) (w700477 i hi) (w700477 w hwz) n n' w110838 hn hn' hnl hnb ?_ ?_ w090100
    ?_ ?_ ?_ ?_
  · unfold w543874; exact le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
  · rw [w132538]; exact_mod_cast (w739633 _ 1 w614528 (by norm_num) w936918).2
  · exact_mod_cast (w739633 _ 1 w038255 (by norm_num) htne).2
  · exact_mod_cast (w739633 _ 9 w419782 (by norm_num) w090100).2
  · intro r w342705; exact_mod_cast (w739633 _ 16 (w851643 r) (by norm_num) w342705).2
  · intro Ψ hΨ
    exact w733392.M.w917723 (w943568 z η) w871030 (η w) w396367 (Y 0) (Q 0) w181343 (w713276 Q hrq).1 (w713276 Q hrq).2 Ψ hΨ
  · have hA : 1024 * δ ^ 27 ≤ δ ^ 28 := by rw [hμ]; exact Nat.mul_le_mul_right _ hδ
    have hp : 0 < δ ^ 27 := by positivity
    unfold w543874 w513320; linarith

end Main

end

end w733392.M.w819004
