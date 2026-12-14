module
public import P.M48802
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

noncomputable section
open scoped NNReal

namespace w439130.w611278.v274497
namespace w393740

variable {E N : Type*} [Field E] [Field N] [Algebra E N]

def w021292 (w : Valuation N ℝ≥0) (σ : N ≃ₐ[E] N) : AbsoluteValue N ℝ where
  toFun x := w (σ x)
  map_mul' x y := by simp
  nonneg' x := (w (σ x)).2
  eq_zero' x := by simp
  add_le' x y := by
    rw [map_add]
    exact_mod_cast (w.map_add _ _).trans (max_le_add_of_nonneg zero_le zero_le)

theorem w545674 (w : Valuation N ℝ≥0) (σ : N ≃ₐ[E] N) (x : N) : w021292 w σ x = w (σ x) := rfl

def w546601 (w : Valuation N ℝ≥0) : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | ∀ z, w (τ z) = w z}
  mul_mem' {a b} ha hb z := by rw [AlgEquiv.mul_apply, ha, hb]
  one_mem' _ := rfl
  inv_mem' {a} ha z := by
    have h := ha (a⁻¹ z)
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, eq_comm] at h

theorem w960081 [Algebra.IsIntegral E N] (w : Valuation N ℝ≥0)
    (h : ∀ e, w (algebraMap E N e) ≤ 1) (x : N) : w x ≤ 1 := by
  let f : E →+* w.integer := (algebraMap E N).codRestrict w.integer h
  obtain ⟨p, hp, hx⟩ := Algebra.IsIntegral.isIntegral (R := E) x
  have hO : IsIntegral w.integer x := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact hx⟩
  exact (Valuation.integer.integers w).mem_of_integral hO

theorem w384566 {ι : Type*} (w : Valuation N ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (s : Finset ι) (f : ι → N) (h : ∀ i ∈ s, w (f i - 1) < δ) : w (∏ i ∈ s, f i - 1) < δ := by
  induction s using Finset.cons_induction with
  | empty => simpa using hδ
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    have w741467 : w (f a) ≤ 1 := by
      calc w (f a) = w ((f a - 1) + 1) := by ring_nf
        _ ≤ max (w (f a - 1)) (w 1) := w.map_add _ _
        _ ≤ 1 := max_le (h.1.le.trans hδ₁) (by simp)
    rw [Finset.prod_cons,
      show f a * ∏ i ∈ s, f i - 1 = f a * (∏ i ∈ s, f i - 1) + (f a - 1) by ring]
    refine w.map_add_lt ?_ h.1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le w741467).trans_lt (ih h.2)

theorem w409602 [FiniteDimensional E N] (w : Valuation N ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ t : N, w (t - 1) < δ ∧ ∀ ρ : N ≃ₐ[E] N, ρ ∉ w546601 w → w (ρ t) < δ := by
  classical
  by_cases hE : ∃ e, 1 < w (algebraMap E N e)
  swap
  · push Not at hE
    have hle := w960081 w hE
    have w313712 : ∀ x, x ≠ 0 → w x = 1 := fun x hx => le_antisymm (hle x) <| by
      calc (1 : ℝ≥0) = w x * w x⁻¹ := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
        _ ≤ w x := mul_le_of_le_one_right zero_le (hle _)
    refine ⟨1, by simpa using hδ, fun ρ hρ => (hρ fun z => ?_).elim⟩
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [w313712 z hz, w313712 _ ((map_ne_zero ρ).2 hz)]
  obtain ⟨e, he⟩ := hE
  have he₀ : algebraMap E N e ≠ 0 := fun h0 => by simp [h0] at he
  have hA : ∀ σ : N ≃ₐ[E] N, w021292 w σ (algebraMap E N e) = w (algebraMap E N e) := fun σ => by
    rw [w545674, AlgEquiv.commutes]
  have hr : (1 : ℝ) < w (algebraMap E N e) := by exact_mod_cast he
  have heq : ∀ σ τ : N ≃ₐ[E] N, (w021292 w σ).IsEquiv (w021292 w τ) → w021292 w σ = w021292 w τ := by
    intro σ τ h
    obtain ⟨c, -, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 h
    have hc₁ : c = 1 := by
      have h' := congrFun hc (algebraMap E N e)
      simp only [hA] at h'
      exact (Real.rpow_right_inj (by linarith) hr.ne').1 (h'.trans (Real.rpow_one _).symm)
    ext x
    have h' := congrFun hc x
    simp only [hc₁, Real.rpow_one] at h'
    exact h'
  let ι := Set.range (w021292 w : (N ≃ₐ[E] N) → AbsoluteValue N ℝ)
  obtain ⟨z, hz₁, hz⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
    (v := ((↑) : ι → AbsoluteValue N ℝ))
    (by rintro ⟨_, σ, rfl⟩; exact ⟨_, he₀, by rw [hA]; exact hr.ne'⟩)
    (by rintro ⟨_, σ, rfl⟩ ⟨_, τ, rfl⟩ w713276 h; exact w713276 (Subtype.ext (heq σ τ h)))
    ⟨w021292 w 1, 1, rfl⟩
  have w364168 : 1 < w z := by simpa [w545674] using hz₁
  have hρ : ∀ ρ : N ≃ₐ[E] N, ρ ∉ w546601 w → w (ρ z) < 1 := fun ρ hρ => by
    have h := hz ⟨w021292 w ρ, ρ, rfl⟩ fun h => hρ fun x => by
      have h' := congrArg (fun a : ι => (a : AbsoluteValue N ℝ) x) h
      simpa [w545674] using h'
    simpa [w545674] using h
  set m : ℝ≥0 := max (w z)⁻¹
    (Finset.univ.sup fun ρ : N ≃ₐ[E] N => if ρ ∈ w546601 w then 0 else w (ρ z))
  have hm : m < 1 := max_lt (inv_lt_one_of_one_lt₀ w364168) <| (Finset.sup_lt_iff one_pos).2
    fun ρ _ => by split_ifs with h; exacts [one_pos, hρ ρ h]
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hδ hm
  have hmn : m ^ (n + 1) < δ := (pow_le_pow_of_le_one zero_le hm.le n.le_succ).trans_lt hn
  have hw1 : w (1 + z ^ (n + 1)) = w z ^ (n + 1) := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow]
    rw [map_one, map_pow]
    exact one_lt_pow₀ w364168 n.succ_ne_zero
  have w713276 : 1 + z ^ (n + 1) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hw1
    exact (pow_pos (one_pos.trans w364168) _).ne hw1
  refine ⟨z ^ (n + 1) * (1 + z ^ (n + 1))⁻¹, ?_, fun ρ w760471 => ?_⟩
  · have h : z ^ (n + 1) * (1 + z ^ (n + 1))⁻¹ - 1 = -(1 + z ^ (n + 1))⁻¹ := by
      field_simp
      ring
    rw [h, Valuation.map_neg, map_inv₀, hw1, ← inv_pow]
    exact (pow_le_pow_left₀ zero_le (le_max_left _ _) _).trans_lt hmn
  · have hle : w (ρ z) ≤ m := le_max_of_le_right <|
      Finset.le_sup_of_le (Finset.mem_univ ρ) (by simp [w760471])
    have h1 : w (1 + ρ z ^ (n + 1)) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left, map_one]
      rw [map_one, map_pow]
      exact pow_lt_one₀ zero_le (hρ ρ w760471) n.succ_ne_zero
    rw [map_mul, map_inv₀, map_add, map_one, map_pow, map_mul, map_inv₀, h1, inv_one, mul_one,
      map_pow]
    exact (pow_le_pow_left₀ zero_le hle _).trans_lt hmn

theorem w234314 (D : Subgroup (N ≃ₐ[E] N)) [Fintype D] :
    ∃ s : N, ∑ τ : D, (τ : N ≃ₐ[E] N) s = 1 := by
  classical
  have li := (linearIndependent_toLinearMap E N N).comp
    (fun τ : D => ((τ : N ≃ₐ[E] N) : N →ₐ[E] N))
    fun a b h => Subtype.ext (AlgEquiv.coe_toAlgHom_injective h)
  have hsum : (∑ τ : D, ((τ : N ≃ₐ[E] N) : N →ₐ[E] N).toLinearMap) ≠ 0 := fun h0 => by
    have := Fintype.linearIndependent_iff.1 li (fun _ => 1) (by simpa using h0) 1
    exact one_ne_zero this
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∑ τ : D, (τ : N ≃ₐ[E] N) s₀ ≠ 0 := by
    by_contra! h
    exact hsum (LinearMap.ext fun x => by simpa [LinearMap.sum_apply] using h x)
  set a := ∑ τ : D, (τ : N ≃ₐ[E] N) s₀
  have ha : ∀ ρ : D, (ρ : N ≃ₐ[E] N) a = a := fun ρ => by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun τ => rfl
  refine ⟨s₀ * a⁻¹, ?_⟩
  simp only [map_mul, map_inv₀, ha, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hs₀

theorem approx [FiniteDimensional E N] [IsGalois E N] (w : Valuation N ℝ≥0) (y : N)
    (hy : ∀ τ : N ≃ₐ[E] N, (∀ z, w (τ z) = w z) → τ y = y) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ c, w (y - algebraMap E N c) < ε := by
  classical
  set D := w546601 (E := E) w
  obtain ⟨s, hs⟩ := w234314 (E := E) D
  set B : ℝ≥0 := 1 + w y + ∑ σ : N ≃ₐ[E] N, w (σ y) * w (σ s)
  have hB : 0 < B := by positivity
  set δ : ℝ≥0 := min 1 (ε / B)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hB)
  have w740289 : ∀ a b : ℝ≥0, a ≤ B → b < δ → a * b < ε := fun a b ha hb =>
    calc a * b ≤ B * b := mul_le_mul_left ha b
      _ < B * δ := mul_lt_mul_of_pos_left hb hB
      _ ≤ B * (ε / B) := mul_le_mul_right (min_le_right _ _) B
      _ = ε := mul_div_cancel₀ ε hB.ne'
  obtain ⟨t, ht₁, ht⟩ := w409602 (E := E) w hδ
  set z := ∏ τ : D, (τ : N ≃ₐ[E] N) t
  have w201816 : ∀ τ ∈ D, τ z = z := fun τ hτ => by
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft ⟨τ, hτ⟩) _ _ fun ρ => rfl
  have hz₁ : w (z - 1) < δ := by
    refine w384566 w hδ (min_le_left _ _) _ _ fun τ _ => ?_
    simpa [map_sub, map_one] using (τ.2 (t - 1)).trans_lt ht₁
  have hz : ∀ σ ∉ D, w (σ z) < δ := fun σ hσ => by
    have hf : ∀ τ : D, w ((σ * τ) t) < δ := fun τ =>
      ht _ fun h => hσ (by simpa using D.mul_mem h (D.inv_mem τ.2))
    rw [map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one
      fun τ _ => (hf τ).le.trans (min_le_left _ _))).trans_lt ?_
    simpa using hf 1
  refine ⟨Algebra.trace E N (y * s * z), ?_⟩
  rw [trace_eq_sum_automorphisms, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D)]
  have hD : ∑ σ ∈ Finset.univ.filter (· ∈ D), σ (y * s * z) = y * z := by
    rw [Finset.sum_congr rfl fun σ hσ => show σ (y * s * z) = y * z * σ s by
      rw [Finset.mem_filter] at hσ
      rw [map_mul, map_mul, hy σ hσ.2, w201816 σ hσ.2]
      ring, ← Finset.mul_sum,
      Finset.sum_subtype (p := (· ∈ D)) _ (by simp) fun σ : N ≃ₐ[E] N => σ s, hs, mul_one]
  rw [hD, show y - (y * z + ∑ σ ∈ Finset.univ.filter (· ∉ D), σ (y * s * z)) =
    y * (1 - z) - ∑ σ ∈ Finset.univ.filter (· ∉ D), σ (y * s * z) by ring]
  refine (w.map_sub _ _).trans_lt (max_lt ?_ (w.map_sum_lt hε.ne' fun σ hσ => ?_))
  · rw [map_mul, Valuation.map_sub_swap]
    exact w740289 _ _ (le_add_self.trans (le_self_add)) hz₁
  · rw [Finset.mem_filter] at hσ
    rw [map_mul, map_mul, map_mul, map_mul]
    exact w740289 _ _ ((Finset.single_le_sum (f := fun σ : N ≃ₐ[E] N => w (σ y) * w (σ s))
      (fun _ _ => zero_le) (Finset.mem_univ σ)).trans
      le_add_self) (hz σ hσ.2)

end w393740

public theorem w756840 : v628191 := by
  intro E N _ _ _ _ _ w y hy ε hε
  exact w393740.approx w y hy ε hε

end w439130.w611278.v274497
