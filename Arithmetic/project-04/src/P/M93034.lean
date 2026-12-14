module
public import P.M39924
public import P.M53852
import all P.M03446
import P.M75733
import P.M98548
import P.M76427
import P.M43155
import P.M39187
import P.M09011

@[expose] public section

namespace w387988.v622112

open UpperHalfPlane Matrix
open scoped NNReal MatrixGroups Manifold

private lemma w398225 {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K)
    (hx : IsIntegral (v'.integer.map K.subtype) (x : ℂ)) : v' x ≤ 1 := by
  obtain ⟨q, hqm, hq⟩ := hx
  let e := Subring.equivMapOfInjective v'.integer K.subtype K.subtype_injective
  have he : ∀ s, (((e.symm s : v'.integer) : K) : ℂ) = s := fun s => by
    conv_rhs => rw [← e.apply_symm_apply s]
    rfl
  refine (Valuation.integer.integers v').mem_of_integral ⟨q.map e.symm.toRingHom, hqm.map _, ?_⟩
  apply K.subtype_injective
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, ← hq]
  congr 1
  ext s
  exact he s

private lemma w732905 {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 :=
  le_antisymm ha (by
    calc 1 = a * b := h.symm
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb zero_le
      _ = a := mul_one a)

private lemma w431697 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) (n : ℕ) :
    v' (n : K) ≤ 1 :=
  (Valuation.mem_integer_iff _ _).1 (natCast_mem _ n)

private lemma w978173 {K : Subfield ℂ} {v' : Valuation K ℝ≥0} {p : ℕ}
    (w258551 : v' ((6 * p : ℕ) : K) = 1) : v' (2 : K) = 1 ∧ v' (p : K) = 1 := by
  have h2 : v' (2 : K) ≤ 1 := by simpa using w431697 v' 2
  have w444877 : v' ((3 * p : ℕ) : K) ≤ 1 := w431697 v' _
  have w911673 : v' (6 : K) ≤ 1 := by simpa using w431697 v' 6
  refine ⟨w732905 h2 w444877 ?_,
    w732905 (w431697 v' p) w911673 ?_⟩ <;>
  · rw [← map_mul, ← w258551]
    congr 1
    push_cast
    ring

private lemma w664238 {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K) (hx : v' x ≤ 1) :
    (x : ℂ) ∈ v'.integer.map K.subtype :=
  ⟨x, hx, rfl⟩

private lemma w267442 {p : ℕ} [Fact p.Prime] {K : Subfield ℂ}
    {v' : Valuation K ℝ≥0} (hcyc : ∀ x ∈ w012249 p, x ∈ K) :
    w012249 p ≤ v'.integer.map K.subtype := by
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hz : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := hcyc _ (Subring.subset_closure rfl)
  refine w664238 ⟨_, hz⟩ ?_
  have w462571 : (⟨_, hz⟩ : K) ^ p = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have h := congrArg v' w462571
  rw [map_pow, v'.map_one] at h
  exact ((pow_eq_one_iff_of_nonneg (by positivity) (Fact.out : p.Prime).ne_zero).1 h).le

private lemma w936095 (k : Fin 3) (p : ℕ) (τ : ℍ) : w709496 k p 0 τ = 0 := by
  fin_cases k <;> simp [w709496, w102959, w030968, PeriodPair.weierstrassP_zero]

private lemma w185990 {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : w012249 p ≤ S) {ι : Type} [Fintype ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ)
    (M : ℕ) (hf : ∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ w012249 p) ∧ w899367 p M (f a) β)
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) (τ : ℍ) (hj : w949631 τ ∈ S) (a : ι) :
    IsIntegral S (f a τ) := by
  classical
  obtain ⟨H, hH⟩ := w144604 (w012249 p) ι p M f (Fact.out : p.Prime).pos hf hinv
  let φ : MvPolynomial (Option ι) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun o => Option.elim o Polynomial.X fun b => if b = a then 1 else 0
  let Q := MvPolynomial.map (Polynomial.eval₂RingHom (w012249 p).subtype (w949631 τ)) H
  have hQ : φ Q = ∏ e ∈ Finset.univ.filter
      (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
      (Polynomial.X - Polynomial.C (f (e a) τ)) := by
    rw [show Q = _ from (hH τ).symm, map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [φ, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  have hcoeff : ∀ m, Q.coeff m ∈ S := by
    intro m
    rw [MvPolynomial.coeff_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    exact S.sum_mem fun i _ => S.mul_mem (hRS ((H.coeff m).coeff i).2) (S.pow_mem hj _)
  have hmem : φ Q ∈ Polynomial.lifts S.subtype := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Subsemiring.sum_mem _ fun d _ => Subsemiring.mul_mem _ ?_ ?_
    · exact ⟨Polynomial.C ⟨_, hcoeff d⟩, by simp⟩
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp only [Option.elim, hb, ite_true]; exact Subsemiring.one_mem _
        · simp only [Option.elim, hb, ite_false]; exact Subsemiring.zero_mem _
  have w295639 : (φ Q).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hmem w295639
  refine ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  change (q.map S.subtype).eval (f a τ) = 0
  rw [hq, hQ, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := 1) ?_ (by simp)
  simpa using ⟨1, fun b => one_smul _ b⟩

theorem w107608 {p : ℕ} [Fact p.Prime] (K : Subfield ℂ) (v' : Valuation K ℝ≥0)
    (hcyc : ∀ x ∈ w012249 p, x ∈ K) (w258551 : v' ((6 * p : ℕ) : K) = 1) (τ : ℍ)
    (hj : w949631 τ ∈ K) (w173450 : v' ⟨_, hj⟩ ≤ 1) (k : Fin 3) (a : Fin 2 → ZMod p)
    (ha : w709496 k p a τ ∈ K) : v' ⟨_, ha⟩ ≤ 1 := by
  classical
  let _ := w867089 p
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => (w258430 k p : ℂ) * w709496 k p x.1 σ
  have w354342 : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ w012249 p) ∧
      w899367 p p (f x) β := by
    intro x
    by_cases hx : x.1 = 0
    · have e : f x = fun _ => 0 := funext fun σ => by simp [f, hx, w936095]
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
    · exact w478533.2.2.1 k p x.1 hx
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    change (w258430 k p : ℂ) *
      w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1) (g • σ) = _
    rw [w478533.2.1]
  have hI := w185990 _ (w267442 (v' := v') hcyc) f p w354342 hinv
    τ (w664238 ⟨_, hj⟩ w173450) (a, a)
  have hm : v' ((w258430 k p : ℕ) : K) = 1 := by
    have e : ((w258430 k p : ℕ) : K) = (2 * ((6 * p : ℕ) : K)) ^ (k.val + 1) := by
      simp only [w258430]
      push_cast
      ring
    rw [e, map_pow, map_mul, (w978173 w258551).1, w258551, one_mul, one_pow]
  have hle : v' (((w258430 k p : ℕ) : K) * ⟨_, ha⟩) ≤ 1 :=
    w398225 _ (by simpa [f] using hI)
  rwa [map_mul, hm, one_mul] at hle

private lemma w473733 (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    (w709496 0 p a τ - w709496 0 p b τ) ^ 12 =
      w949631 τ ^ 4 * (w949631 τ - 1728) ^ 6 * w579167 p a b τ := by
  have hΔ := w803799 τ
  have hj : w949631 τ = w235363 τ ^ 3 / w062041 τ := (w506107 τ).symm
  have w963605 : w062041 τ = (w235363 τ ^ 3 - w325411 τ ^ 2) / 1728 := rfl
  have hj' : w949631 τ - 1728 = w325411 τ ^ 2 / w062041 τ := by
    rw [hj, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    rw [w963605]
    ring
  rw [hj', hj]
  simp only [w709496, w579167]
  field_simp

private lemma w817591 {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : w012249 p ≤ S) {τ : ℍ} (hj : w949631 τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    IsIntegral S ((p : ℂ) ^ 24 * w579167 p a b τ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ := w867089 p
  let good : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → Prop :=
    fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => if good x then (p : ℂ) ^ 24 * w579167 p x.1 x.2 σ else 0
  have w354342 : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ w012249 p) ∧
      w899367 p (2 * p) (f x) β := by
    intro x
    by_cases hx : good x
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
      obtain ⟨β, -, -, -, hβ, w819663, -⟩ := w158410 p x.1 x.2 h₁ h₂ h₃ h₄
      have e : f x = fun σ => (p : ℂ) ^ 24 * w579167 p x.1 x.2 σ :=
        funext fun σ => ite_eq_left (⟨h₁, h₂, h₃, h₄⟩)
      rw [e]
      exact ⟨fun n => PowerSeries.coeff n β, hβ, w819663.w634477 hp, w819663⟩
    · have e : f x = fun _ => 0 := funext fun σ => ite_eq_right hx
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
  have w926297 : ∀ (g : SL(2, ℤ)) x, good (g • x) ↔ good x := by
    intro g x
    set G := g.1.map ((↑) : ℤ → ZMod p) with hG
    have hi : Function.Injective (G *ᵥ ·) := w603146 p g
    have h0 : ∀ u, G *ᵥ u = 0 ↔ u = 0 := fun u =>
      ⟨fun h => hi (h.trans (mulVec_zero _).symm), fun h => by rw [h, mulVec_zero]⟩
    have h1 : ∀ u u', G *ᵥ u = G *ᵥ u' ↔ u = u' := fun u u' => hi.eq_iff
    have h2 : ∀ u u', G *ᵥ u = -(G *ᵥ u') ↔ u = -u' := fun u u' => by
      rw [← mulVec_neg]
      exact hi.eq_iff
    change good (G *ᵥ x.1, G *ᵥ x.2) ↔ _
    simp only [good, ne_eq, h0, h1, h2]
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    by_cases hx : good x
    · simp only [f]
      rw [ite_eq_left ((w926297 g x).2 hx), ite_eq_left hx]
      change (p : ℂ) ^ 24 * w579167 p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1)
        ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) (g • σ) = _
      rw [w803947]
    · simp only [f]
      rw [ite_eq_right (mt (w926297 g x).1 hx), ite_eq_right hx]
  have h := w185990 S hRS f (2 * p) w354342 hinv τ hj (a, b)
  have hfx : f (a, b) τ = (p : ℂ) ^ 24 * w579167 p a b τ :=
    ite_eq_left (⟨ha, hb, hab, hab'⟩)
  rwa [hfx] at h

private lemma w972180 {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : w012249 p ≤ S) {τ : ℍ} (hj : w949631 τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ m : ℕ, IsIntegral S ((p : ℂ) ^ m / w579167 p a b τ) := by
  classical
  obtain ⟨s, k, m, c, y, w994966, hk, hs, hc0, hy, w924030, w728137⟩ :=
    w926382 w144604 w202222 p a b ha hb hab hab'
  set t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℂ :=
    fun x => (p : ℂ) ^ 24 * w579167 p x.1 x.2 τ with ht
  have hpτ : (∏ x ∈ s, t x) ^ k = c := w728137 τ
  have hint : ∀ x ∈ s, IsIntegral S (t x) := fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs x hx
    exact w817591 S hRS hj h₁ h₂ h₃ h₄
  have hsplit : ∏ x ∈ s, t x = t (a, b) * ∏ x ∈ s.erase (a, b), t x :=
    (Finset.mul_prod_erase s t w994966).symm
  have w434411 : t (a, b) ≠ 0 := by
    intro h0
    apply hc0
    rw [← hpτ, hsplit, h0, zero_mul, zero_pow hk.ne']
  have w036682 : (p : ℂ) ^ m / t (a, b) ^ k = y * (∏ x ∈ s.erase (a, b), t x) ^ k := by
    rw [div_eq_iff (pow_ne_zero _ w434411), ← w924030, ← hpτ, hsplit, mul_pow]
    ring
  have hyI : IsIntegral S y := isIntegral_algebraMap (x := (⟨y, hRS hy⟩ : S))
  have hpI : ∀ n : ℕ, IsIntegral S ((p : ℂ) ^ n) := fun n => by
    exact_mod_cast isIntegral_natCast (R := S) (B := ℂ) (p ^ n)
  have hI1 : IsIntegral S ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [w036682]
    exact hyI.mul ((IsIntegral.prod _ fun x hx => hint x (Finset.mem_of_mem_erase hx)).pow k)
  have w462571 : ((p : ℂ) ^ m / t (a, b)) ^ k =
      ((p : ℂ) ^ m) ^ (k - 1) * ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [div_pow, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hk]
  have hz : IsIntegral S ((p : ℂ) ^ m / t (a, b)) := by
    refine IsIntegral.of_pow hk ?_
    rw [w462571, ← pow_mul]
    exact (hpI _).mul hI1
  have hU : w579167 p a b τ ≠ 0 := fun h => w434411 (by simp [ht, h])
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨m, ?_⟩
  have e : (p : ℂ) ^ m / w579167 p a b τ = (p : ℂ) ^ 24 * ((p : ℂ) ^ m / t (a, b)) := by
    simp only [ht]
    field_simp
  rw [e]
  exact (hpI 24).mul hz

theorem w868230 {p : ℕ} [Fact p.Prime] (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ w012249 p, x ∈ K) (w258551 : v' ((6 * p : ℕ) : K) = 1)
    (τ : ℍ) (hj : w949631 τ ∈ K) (w844594 : v' ⟨_, hj⟩ = 1) (w579875 : v' (⟨_, hj⟩ - 1728) = 1)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b)
    (hxa : w709496 0 p a τ ∈ K) (hxb : w709496 0 p b τ ∈ K) :
    v' (⟨_, hxa⟩ - ⟨_, hxb⟩) = 1 := by
  have hRS := w267442 (v' := v') hcyc
  have w839087 : w949631 τ ∈ v'.integer.map K.subtype := w664238 ⟨_, hj⟩ w844594.le
  have hp1 := (w978173 w258551).2
  have w632629 : (⟨_, hj⟩ : K) ≠ 0 := fun h => by simp [h] at w844594
  have hJ1 : (⟨_, hj⟩ : K) - 1728 ≠ 0 := fun h => by simp [h] at w579875
  have w031166 : w949631 τ ≠ 0 := fun h => w632629 (Subtype.ext h)
  have w188741 : w949631 τ - 1728 ≠ 0 := fun h => hJ1 (Subtype.ext (by push_cast; exact h))
  set u : K := (⟨_, hxa⟩ - ⟨_, hxb⟩) ^ 12 / ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6)
    with hu
  have w079495 : (u : ℂ) = w579167 p a b τ := by
    rw [hu]
    push_cast
    rw [w473733, show ((1728 : K) : ℂ) = 1728 from map_ofNat K.subtype 1728]
    field_simp
  have w416294 : w579167 p a b τ ≠ 0 := by
    have hx := (w478533.2.2.2.2.2.1 p a b ha hb hab hab').1 τ
    simp only [w579167]
    exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hx)) (pow_ne_zero _ (w803799 τ))
  have hu0 : u ≠ 0 := fun h => w416294 (by rw [← w079495, h]; rfl)
  have w399561 : v' ((p : K) ^ 24 * u) ≤ 1 := by
    refine w398225 _ ?_
    push_cast
    rw [w079495]
    exact w817591 _ hRS w839087 ha hb hab hab'
  obtain ⟨m, hI⟩ := w972180 _ hRS w839087 ha hb hab hab'
  have w400025 : v' ((p : K) ^ m / u) ≤ 1 := by
    refine w398225 _ ?_
    push_cast
    rw [w079495]
    exact hI
  rw [map_mul, map_pow, hp1, one_pow, one_mul] at w399561
  have w112245 : 1 ≤ v' u := by
    have e : u * ((p : K) ^ m / u) = (p : K) ^ m := by field_simp
    have h := congrArg v' e
    rw [map_mul, map_pow, hp1, one_pow] at h
    calc 1 = v' u * v' ((p : K) ^ m / u) := h.symm
      _ ≤ v' u * 1 := mul_le_mul_of_nonneg_left w400025 zero_le
      _ = v' u := mul_one _
  have hD : (⟨_, hxa⟩ - ⟨_, hxb⟩ : K) ^ 12 =
      u * ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6) := by
    rw [hu]
    field_simp
  have h := congrArg v' hD
  rw [map_pow, map_mul, map_mul, map_pow, map_pow, le_antisymm w399561 w112245, w844594, w579875] at h
  simp only [one_pow, mul_one] at h
  exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).1 h

end w387988.v622112
