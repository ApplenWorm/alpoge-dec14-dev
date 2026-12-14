module

public import P.M85138

@[expose] public section

open Polynomial Matrix Module
open scoped BigOperators
noncomputable section
namespace w357961.w904492.w175413
variable {K : Type} [Field K]

theorem w366266 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) (hc : Fintype.card ι + Fintype.card μ ≤ Fintype.card κ) :
    Function.Surjective t.mulVec := by
  have h₁ := t.mulVecLin.finrank_range_add_finrank_ker
  have h₂ : finrank K (LinearMap.ker t.mulVecLin) ≤ finrank K (LinearMap.range s.mulVecLin) :=
    Submodule.finrank_mono fun x hx => h x hx
  have h₃ := s.mulVecLin.finrank_range_le
  have h₄ := (LinearMap.range t.mulVecLin).finrank_le
  rw [finrank_fintype_fun_eq_card] at h₁ h₃ h₄
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range t.mulVecLin) ?_)
  rw [finrank_fintype_fun_eq_card]
  omega

theorem w553436 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h₀ : t * s = 0) (hs : ∀ y, s *ᵥ y = 0 → y = 0) (ht : Function.Surjective t.mulVec)
    (hc : Fintype.card κ ≤ Fintype.card ι + Fintype.card μ) (x : κ → K) (hx : t *ᵥ x = 0) : ∃ y, s *ᵥ y = x := by
  have h₁ := t.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := s.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 ht, finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at h₁
  rw [LinearMap.ker_eq_bot'.2 hs, finrank_bot, finrank_fintype_fun_eq_card] at h₂
  have hle : LinearMap.range s.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    change t *ᵥ (s *ᵥ y) = 0
    rw [mulVec_mulVec, h₀, zero_mulVec]
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).ge hx

section One
variable {g : Matrix (Fin 2) (Fin 2) K}

theorem w882336 (hg : g.det ≠ 0) (q : ℕ) {e : ℕ} (y : Fin e → K) :
    w194193 g q e *ᵥ (w741098 g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [w194193, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (w879700 hg e).isUnit, Matrix.mul_one]

theorem w085674 {q e : ℕ} {y : Fin e → K} : trunc K q e *ᵥ y = 0 ↔ ∀ j : Fin e, j < q → y j = 0 := by
  simp only [funext_iff, mulVec, dotProduct, trunc, ite_mul, one_mul, zero_mul, Pi.zero_apply]
  constructor
  · intro h j hj
    simpa [Fin.val_inj] using h ⟨j, hj⟩
  · exact fun h i => Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun hij => h j (hij ▸ i.2)

theorem w024960 (hg : g.det ≠ 0) {e : ℕ} (x : Fin e → K) : ∃ y, x = w741098 g e *ᵥ y :=
  ⟨(w741098 g e)⁻¹ *ᵥ x, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (w879700 hg e).isUnit, one_mulVec]⟩

theorem w346564 (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (y : Fin e → K) :
    (∑ j, C (y j) * (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j))).degree < e := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun j _ => ?_)
  exact w437831 (m := 0) (natDegree_C (y j)).le (w087731 g j)

theorem w871312 (hg : g.det ≠ 0) {q m : ℕ} {f : K[X]} (hf : f.degree < (m + q : ℕ))
    (h : w194193 g q (m + q) *ᵥ v325187 (m + q) f = 0) : ∃ u : K[X], u.degree < m ∧ f = w881701 g 0 ^ q * u := by
  obtain ⟨y, hy⟩ := w024960 hg (v325187 (m + q) f)
  rw [hy, w882336 hg, w085674] at h
  rw [w335132] at hy
  refine ⟨_, w346564 g fun j : Fin m => y (Fin.addNat j q), ?_⟩
  rw [w139590 hf (w346564 g y) hy, Finset.mul_sum, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.map (Fin.addNatEmb q))), Finset.sum_map]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.addNatEmb_apply, Fin.val_addNat, show m + q - 1 - (j + q) = m - 1 - j by omega]
    ring
  · intro j _ hj
    rw [h j, map_zero, zero_mul]
    by_contra hq
    exact hj (Finset.mem_map.2 ⟨⟨j - q, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)

theorem w983590 (hg : g.det ≠ 0) (q : ℕ) {m : ℕ} {u : K[X]} (hu : u.degree < m) :
    w194193 g q (m + q) *ᵥ v325187 (m + q) (w881701 g 0 ^ q * u) = 0 := by
  obtain ⟨y, hy⟩ := w024960 hg (v325187 m u)
  rw [w335132] at hy
  rw [w139590 hu (w346564 g y) hy, Finset.mul_sum]
  have : v325187 (m + q) (∑ j : Fin m, w881701 g 0 ^ q * (C (y j) * (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (m - 1 - j)))) =
      ∑ j : Fin m, w741098 g (m + q) *ᵥ Pi.single (Fin.addNat j q) (y j) := by
    funext i
    rw [v325187, finsetSum_coeff, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, coeff_C_mul, ← mul_assoc, ← pow_add, add_comm q, mulVec_single, Pi.smul_apply]
    simp [w741098, show m + q - 1 - (j + q) = m - 1 - j by omega, mul_comm]
  rw [this, mulVec_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [w882336 hg, w085674]
  exact fun i hi => Pi.single_eq_of_ne (fun h => by simp [h] at hi) _

theorem w168982 (hg : g.det ≠ 0) : w881701 g 0 ≠ 0 := fun h => by
  have h₀ := congrArg (coeff · 0) h
  have h₁ := congrArg (coeff · 1) h
  simp [w881701] at h₀ h₁
  simp [det_fin_two, h₀, h₁] at hg

theorem w754047 {g' : Matrix (Fin 2) (Fin 2) K} (h : g 0 0 * g' 0 1 ≠ g 0 1 * g' 0 0) :
    IsCoprime (w881701 g 0) (w881701 g' 0) := by
  have hc := inv_mul_cancel₀ (sub_ne_zero.2 h)
  refine ⟨-C ((g 0 0 * g' 0 1 - g 0 1 * g' 0 0)⁻¹ * g' 0 0), C ((g 0 0 * g' 0 1 - g 0 1 * g' 0 0)⁻¹ * g 0 0), ?_⟩
  rw [← C_1, ← hc]
  simp only [w881701, map_mul, map_sub]
  ring
end One

section w462979
variable {k : ℕ} {g : Fin k → Matrix (Fin 2) (Fin 2) K} (hg : ∀ v, (g v).det ≠ 0) (q : Fin k → ℕ)

theorem w135905 (v : Fin k) :
    (∏ w ∈ Finset.univ.erase v, w881701 (g w) 0 ^ q w).natDegree ≤ ∑ w ∈ Finset.univ.erase v, q w :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => w628479 _ _ _)

include hg in
theorem w354132 {e : ℕ} {u : K[X]} (hu : u.degree < e) (v : Fin k) :
    w194193 (g v) (q v) (e + ∑ w, q w) *ᵥ v325187 _ ((∏ w, w881701 (g w) 0 ^ q w) * u) = 0 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← add_assoc,
    mul_assoc]
  exact w983590 (hg v) _ (w437831 (w135905 q v) hu)

include hg in
theorem w771319 (w560302 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < (e + ∑ w, q w : ℕ)) (h : ∀ v, w194193 (g v) (q v) (e + ∑ w, q w) *ᵥ v325187 _ f = 0) :
    ∃ u : K[X], u.degree < e ∧ f = (∏ w, w881701 (g w) 0 ^ q w) * u := by
  have w573381 : ∀ v, ∃ u : K[X], u.degree < (e + ∑ w ∈ Finset.univ.erase v, q w : ℕ) ∧ f = w881701 (g v) 0 ^ q v * u := by
    intro v
    have h' := h v
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← add_assoc] at h' hf
    exact w871312 (hg v) hf h'
  obtain ⟨u, rfl⟩ : ∏ w, w881701 (g w) 0 ^ q w ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (w754047 (w560302 hvw)).pow) fun v =>
      let ⟨u, _, hu⟩ := w573381 v; ⟨u, hu⟩
  refine ⟨u, ?_, rfl⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hP : ∀ s : Finset (Fin k), (∀ w ∈ s, g w 0 0 ≠ 0) → (∏ w ∈ s, w881701 (g w) 0 ^ q w).degree = (∑ w ∈ s, q w : ℕ) :=
    fun s hs => by
      rw [degree_prod, Nat.cast_sum]
      exact Finset.sum_congr rfl fun w hw => by rw [degree_pow, w881701, degree_linear (hs w hw)]; simp
  have key : ∀ n : ℕ, (n : WithBot ℕ) + u.degree < (e + n : ℕ) → u.degree < e := fun n hn => by
    rw [degree_eq_natDegree hu] at hn ⊢
    norm_cast at hn ⊢
    omega
  by_cases h₀ : ∀ v, g v 0 0 ≠ 0
  · rw [degree_mul, hP _ fun w _ => h₀ w] at hf
    exact key _ hf
  · obtain ⟨v, hv₀⟩ : ∃ v, g v 0 0 = 0 := by simpa using h₀
    obtain ⟨u', hu', e'⟩ := w573381 v
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc] at e'
    rw [← mul_left_cancel₀ (pow_ne_zero _ (w168982 (hg v))) e', degree_mul,
      hP _ fun w hw hw₀ => w560302 (Finset.ne_of_mem_erase hw) (by rw [hv₀, hw₀, zero_mul, mul_zero])] at hu'
    exact key _ hu'
end w462979

end w357961.w904492.w175413
