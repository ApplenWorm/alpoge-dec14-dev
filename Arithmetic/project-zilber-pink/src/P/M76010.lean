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
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := Submodule.finrank_mono (show LinearMap.ker t.mulVecLin ≤ LinearMap.range s.mulVecLin from h)
  have h3 := LinearMap.finrank_range_le s.mulVecLin
  have h4 := Submodule.finrank_le (LinearMap.range t.mulVecLin)
  simp only [finrank_fintype_fun_eq_card] at h1 h3 h4
  exact (LinearMap.range_eq_top (f := t.mulVecLin)).1 (Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega))

theorem w553436 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h₀ : t * s = 0) (hs : ∀ y, s *ᵥ y = 0 → y = 0) (ht : Function.Surjective t.mulVec)
    (hc : Fintype.card κ ≤ Fintype.card ι + Fintype.card μ) (x : κ → K) (hx : t *ᵥ x = 0) : ∃ y, s *ᵥ y = x := by
  have hle : LinearMap.range s.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    simp [mulVec_mulVec, h₀]
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot' (f := s.mulVecLin)).2 hs))
  rw [LinearMap.range_eq_top.2 ht, finrank_top] at h1
  simp only [finrank_fintype_fun_eq_card] at h1 h2
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega) ▸ hx : x ∈ LinearMap.range s.mulVecLin)

section One
variable {g : Matrix (Fin 2) (Fin 2) K}

theorem w882336 (hg : g.det ≠ 0) (q : ℕ) {e : ℕ} (y : Fin e → K) :
    w194193 g q e *ᵥ (w741098 g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [w194193, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (w879700 hg e)),
    Matrix.mul_one]

theorem w085674 {q e : ℕ} {y : Fin e → K} : trunc K q e *ᵥ y = 0 ↔ ∀ j : Fin e, j < q → y j = 0 := by
  constructor
  · intro h j hj
    simpa [trunc, mulVec, dotProduct, Fin.val_inj] using congrFun h ⟨j, hj⟩
  · intro h
    funext i
    show ∑ j, trunc K q e i j * y j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [trunc]
    split_ifs with hij
    · rw [h j (by have := i.2; omega), mul_zero]
    · rw [zero_mul]

theorem w024960 (hg : g.det ≠ 0) {e : ℕ} (x : Fin e → K) : ∃ y, x = w741098 g e *ᵥ y :=
  ⟨(w741098 g e)⁻¹ *ᵥ x, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (w879700 hg e)), one_mulVec]⟩

theorem w346564 (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (y : Fin e → K) :
    (∑ j, C (y j) * (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j))).degree < e := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (w087731 g j))

private theorem w900144 {m q : ℕ} (y : Fin (m + q) → K) (hy : ∀ j : Fin (m + q), j < q → y j = 0) :
    ∑ i, C (y i) * (w881701 g 0 ^ (i : ℕ) * w881701 g 1 ^ (m + q - 1 - i)) =
      w881701 g 0 ^ q * ∑ j : Fin m, C (y (j.addNat q)) * (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (m - 1 - j)) := by
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective (Fin.addNat · q) (fun a b hab => by simpa [Fin.ext_iff] using hab) _ _
    (fun i hi => ?_) fun j => ?_).symm
  · have := i.2
    rw [hy i (by by_contra h; exact hi ⟨⟨i - q, by omega⟩, Fin.ext (by simp; omega)⟩), C_0, zero_mul]
  · simp only [Fin.val_addNat, show m + q - 1 - ((j : ℕ) + q) = m - 1 - j by omega, pow_add]
    ring

theorem w871312 (hg : g.det ≠ 0) {q m : ℕ} {f : K[X]} (hf : f.degree < (m + q : ℕ))
    (h : w194193 g q (m + q) *ᵥ v325187 (m + q) f = 0) : ∃ u : K[X], u.degree < m ∧ f = w881701 g 0 ^ q * u := by
  obtain ⟨y, hy⟩ := w024960 hg (v325187 (m + q) f)
  have hz := (w085674 (q := q)).1 (by rw [← w882336 hg, ← hy, h])
  exact ⟨_, w346564 g _, (w139590 hf (w346564 g y) (by rw [hy, w335132])).trans (w900144 y hz)⟩

theorem w983590 (hg : g.det ≠ 0) (q : ℕ) {m : ℕ} {u : K[X]} (hu : u.degree < m) :
    w194193 g q (m + q) *ᵥ v325187 (m + q) (w881701 g 0 ^ q * u) = 0 := by
  obtain ⟨z, hz⟩ := w024960 hg (v325187 m u)
  let y : Fin (m + q) → K := fun i => if h : q ≤ (i : ℕ) then z ⟨i - q, by have := i.2; omega⟩ else 0
  have hy : ∀ j : Fin (m + q), j < q → y j = 0 := fun j hj => by simp [y, show ¬ q ≤ (j : ℕ) by omega]
  have key : w881701 g 0 ^ q * u = ∑ i, C (y i) * (w881701 g 0 ^ (i : ℕ) * w881701 g 1 ^ (m + q - 1 - i)) := by
    rw [w900144 y hy, w139590 hu (w346564 g z) (by rw [hz, w335132])]
    simp [y]
  rw [key, ← w335132, w882336 hg, w085674]
  exact hy

theorem w168982 (hg : g.det ≠ 0) : w881701 g 0 ≠ 0 := fun h => hg <| by
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp [w881701] at h0 h1
  simp [det_fin_two, h0, h1]

theorem w754047 {g' : Matrix (Fin 2) (Fin 2) K} (h : g 0 0 * g' 0 1 ≠ g 0 1 * g' 0 0) :
    IsCoprime (w881701 g 0) (w881701 g' 0) := by
  set c := g' 0 0 * g 0 1 - g 0 0 * g' 0 1 with hc'
  have hc : c ≠ 0 := fun h0 => h (by rw [hc'] at h0; linear_combination -h0)
  refine ⟨C (g' 0 0 / c), C (-g 0 0 / c), ?_⟩
  have e1 := congrArg C (show g' 0 0 / c * g 0 0 + -g 0 0 / c * g' 0 0 = 0 by ring)
  have e2 := congrArg C (show g' 0 0 / c * g 0 1 + -g 0 0 / c * g' 0 1 = 1 by rw [← div_self hc, hc']; ring)
  simp only [map_add, map_mul, map_zero, map_one] at e1 e2
  simp only [w881701]
  linear_combination X * e1 + e2
end One

section w462979
variable {k : ℕ} {g : Fin k → Matrix (Fin 2) (Fin 2) K} (hg : ∀ v, (g v).det ≠ 0) (q : Fin k → ℕ)

theorem w135905 (v : Fin k) :
    (∏ w ∈ Finset.univ.erase v, w881701 (g w) 0 ^ q w).natDegree ≤ ∑ w ∈ Finset.univ.erase v, q w :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => w628479 _ _ _)

include hg in
theorem w354132 {e : ℕ} {u : K[X]} (hu : u.degree < e) (v : Fin k) :
    w194193 (g v) (q v) (e + ∑ w, q w) *ᵥ v325187 _ ((∏ w, w881701 (g w) 0 ^ q w) * u) = 0 := by
  have hs : e + ∑ w, q w = (e + ∑ w ∈ Finset.univ.erase v, q w) + q v := by
    rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  rw [hs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc]
  exact w983590 (hg v) (q v) (w437831 (w135905 q v) hu)

include hg in
theorem w771319 (w560302 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < (e + ∑ w, q w : ℕ)) (h : ∀ v, w194193 (g v) (q v) (e + ∑ w, q w) *ᵥ v325187 _ f = 0) :
    ∃ u : K[X], u.degree < e ∧ f = (∏ w, w881701 (g w) 0 ^ q w) * u := by
  classical
  by_cases w029106 : f = 0
  · exact ⟨0, by simp, by simp [w029106]⟩
  have w157548 : ∀ v, ∃ u : K[X], u.degree < (e + ∑ w ∈ Finset.univ.erase v, q w : ℕ) ∧ f = w881701 (g v) 0 ^ q v * u := by
    intro v
    have hN : e + ∑ w ∈ Finset.univ.erase v, q w + q v = e + ∑ w, q w := by
      rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    exact w871312 (hg v) (q := q v) (m := e + ∑ w ∈ Finset.univ.erase v, q w)
      (hN ▸ hf) (hN ▸ h v)
  obtain ⟨u, hu⟩ : (∏ w, w881701 (g w) 0 ^ q w) ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (w754047 (w560302 hvw)).pow)
      fun v => let ⟨u, _, hu⟩ := w157548 v; ⟨u, hu⟩
  refine ⟨u, ?_, hu⟩
  have hP : ∀ w, w881701 (g w) 0 ^ q w ≠ 0 := fun w => pow_ne_zero _ (w168982 (hg w))
  have hu0 : u ≠ 0 := by rintro rfl; exact w029106 (by rw [hu, mul_zero])
  have w795580 : ∀ w, (w881701 (g w) 0).natDegree = if g w 0 0 = 0 then 0 else 1 := fun w => by
    split_ifs with h0 <;> simp [w881701, h0]
  have hfd : f.natDegree = ∑ w, q w * (w881701 (g w) 0).natDegree + u.natDegree := by
    rw [hu, natDegree_mul (Finset.prod_ne_zero_iff.2 fun w _ => hP w) hu0, natDegree_prod _ _ fun w _ => hP w]
    simp only [natDegree_pow]
  rw [← natDegree_lt_iff_degree_lt hu0]
  have hlt := (natDegree_lt_iff_degree_lt w029106).2 hf
  by_cases hinf : ∃ v, g v 0 0 = 0
  · obtain ⟨v, w573381⟩ := hinf
    obtain ⟨u', hu', w067244⟩ := w157548 v
    have w343311 : u' ≠ 0 := by rintro rfl; exact w029106 (by rw [w067244, mul_zero])
    have h1 : f.natDegree = u'.natDegree := by
      simp [w067244, natDegree_mul (hP v) w343311, w795580, w573381]
    have h2 := (natDegree_lt_iff_degree_lt w343311).2 hu'
    have h3 : ∑ w, q w * (w881701 (g w) 0).natDegree = ∑ w ∈ Finset.univ.erase v, q w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), w795580, if_pos w573381, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun w hw => ?_
      have w713276 : g w 0 0 ≠ 0 := fun h0 => w560302 (Finset.ne_of_mem_erase hw) (by simp [h0, w573381])
      rw [w795580, if_neg w713276, mul_one]
    omega
  · push Not at hinf
    have h3 : ∑ w, q w * (w881701 (g w) 0).natDegree = ∑ w, q w :=
      Finset.sum_congr rfl fun w _ => by rw [w795580, if_neg (hinf w), mul_one]
    omega
end w462979

end w357961.w904492.w175413
