module
public import P.M53833

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E] [Algebra w687479 Ω] {s : w267866}

public theorem w577525 {v : Valuation F ℝ≥0} (w573381 : ∀ c, v (algebraMap w687479 F c) = s.v c) (l : List F)
    (hl : ∀ x ∈ l, v x ≤ 1) : ∃ (m : ℕ) (z : Fin m → F),
      (∀ c : Fin m → w687479, v (∑ j, c j • z j) = Finset.univ.sup fun j => s.v (c j)) ∧
      ∀ x ∈ l, ∃ c : Fin m → w687479, v (x - ∑ j, c j • z j) < 1 := by
  have w942729 : ∀ (c : w687479) (x : F), v (c • x) = s.v c * v x := fun c x => by rw [Algebra.smul_def, map_mul, w573381]
  induction l with
  | nil => exact ⟨0, Fin.elim0, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨m, z, hz, h⟩ := ih fun y hy => hl y (.tail _ hy)
    by_cases k : ∃ c : Fin m → w687479, v (x - ∑ j, c j • z j) < 1
    · exact ⟨m, z, hz, List.forall_mem_cons.2 ⟨k, h⟩⟩
    refine ⟨m + 1, Fin.cons x z, fun c => ?_, List.forall_mem_cons.2 ⟨⟨Fin.cons 1 0, by simp [Fin.sum_univ_succ]⟩,
      fun y hy => (h y hy).elim fun c hc => ⟨Fin.cons 0 c, by simpa [Fin.sum_univ_succ] using hc⟩⟩⟩
    have le : v (c 0 • x) ≤ s.v (c 0) := w942729 _ _ ▸ mul_le_of_le_one_right' (hl x (.head _))
    rw [Fin.sum_univ_succ, Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change _ = s.v (c 0) ⊔ Finset.univ.sup fun j : Fin m => s.v (c j.succ)
    rw [← hz]
    obtain lt | ge := lt_or_ge (s.v (c 0)) (v (∑ j, c j.succ • z j))
    · rw [v.map_add_eq_of_lt_right (le.trans_lt lt), sup_of_le_right lt.le]
    rw [sup_of_le_left ge]
    refine le_antisymm (v.map_add_le le ge) ?_
    obtain c₀ | c₀ := eq_or_ne (c 0) 0
    · simp [c₀]
    have := mul_le_mul_right (not_lt.1 fun q => k ⟨fun j => -(c j.succ / c 0), q⟩) (s.v (c 0))
    rw [mul_one, ← w942729, smul_sub, Finset.smul_sum] at this
    simpa [smul_smul, mul_div_cancel₀ _ c₀] using this

private theorem v277543 {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω} {w w' : Valuation Ω ℝ≥0} (hw : v767183 s w)
    (f : v810589 s w a b) (f' : v810589 s w' a b) (ha : ∀ x, w' (a x) = w (a x)) (hb : ∀ y, w' (b y) = w (b y)) {r : Ω}
    (hr : r ∈ Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1})) : w' r ≤ 1 ∧ (w' r < 1 ↔ w r < 1) := by
  obtain ⟨n, x, y, h, rfl⟩ : ∃ (n : ℕ) (x : Fin n → F) (y : Fin n → E), (∀ i, w (a (x i)) ≤ 1 ∧ w (b (y i)) ≤ 1) ∧
      r = ∑ i, a (x i) * b (y i) := by
    induction hr using Subring.closure_induction with
    | mem r h =>
      obtain ⟨x, h, rfl⟩ | ⟨y, h, rfl⟩ := h
      exacts [⟨1, ![x], ![1], by simpa using h, by simp⟩, ⟨1, ![1], ![y], by simpa using h, by simp⟩]
    | zero => exact ⟨0, ![], ![], by simp, by simp⟩
    | one => exact ⟨1, ![1], ![1], by simp, by simp⟩
    | add _ _ _ _ p q =>
      obtain ⟨n, x, y, h, rfl⟩ := p
      obtain ⟨n', x', y', h', rfl⟩ := q
      exact ⟨n + n', Fin.append x x', Fin.append y y', fun i => i.addCases (by simpa using h) (by simpa using h'),
        by simp [Fin.sum_univ_add]⟩
    | neg _ _ p =>
      obtain ⟨n, x, y, h, rfl⟩ := p
      exact ⟨n, -x, y, by simpa using h, by simp⟩
    | mul _ _ _ _ p q =>
      obtain ⟨n, x, y, h, rfl⟩ := p
      obtain ⟨n', x', y', h', rfl⟩ := q
      refine ⟨n * n', fun k => x k.divNat * x' k.modNat, fun k => y k.divNat * y' k.modNat, fun k => ?_, ?_⟩
      · simp only [map_mul]
        exact ⟨mul_le_one' (h _).1 (h' _).1, mul_le_one' (h _).2 (h' _).2⟩
      · rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]
        exact Finset.sum_congr rfl fun k _ => by simp [mul_mul_mul_comm]
  refine ⟨w'.map_sum_le fun i _ => by rw [map_mul, ha, hb]; exact mul_le_one' (h i).1 (h i).2, ?_⟩
  obtain ⟨m, z, hz, hc⟩ := w577525 (v := w578634 w a) (fun c => (congrArg w (a.commutes c)).trans (hw.1 c))
    (List.ofFn x) (List.forall_mem_ofFn_iff.2 fun i => (h i).1)
  choose c hc using List.forall_mem_ofFn_iff.1 hc
  have e : ∑ i, a (x i) * b (y i) = ∑ j, a (z j) * b (∑ i, c i j • y i) + ∑ i, a (x i - ∑ j, c i j • z j) * b (y i) := by
    simp only [map_sub, map_sum, map_smul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
    rw [Finset.sum_comm, add_sub_cancel]
  have key : ∀ u : Valuation Ω ℝ≥0, (∀ x, u (a x) = w (a x)) → (∀ y, u (b y) = w (b y)) → v810589 s u a b →
      (u (∑ i, a (x i) * b (y i)) < 1 ↔ (Finset.univ.sup fun j => w (b (∑ i, c i j • y i))) < 1) := fun u ha hb f => by
    have small : u (∑ i, a (x i - ∑ j, c i j • z j) * b (y i)) < 1 := u.map_sum_lt one_ne_zero fun i _ => by
      rw [map_mul, ha, hb]
      exact mul_lt_one_of_lt_of_le (hc i) (h i).2
    simp only [← hb]
    rw [← f m z (fun d => (ha _).trans (hz d))]
    exact ⟨fun q => eq_sub_of_add_eq e.symm ▸ (u.map_sub _ _).trans_lt (max_lt q small),
      fun q => e ▸ u.map_add_lt q small⟩
  rw [key w' ha hb f', key w (fun _ => rfl) (fun _ => rfl) f]

public theorem w110089 : w361082 := by
  intro _ hR F E Ω _ _ _ _ _ _ a b s w hw g w' hw' p c f f' ha hb
  have L := @v277543 _ _ _ _ _ _ _ _ _ _ a b w w' hw f f' (DFunLike.congr_fun ha) (DFunLike.congr_fun hb)
  refine Valuation.ext fun x => ?_
  obtain rfl | x₀ := eq_or_ne x 0
  · simp
  obtain ⟨d, hd⟩ := hw.2 x
  have d₀ : s.v d ≠ 0 := hd ▸ (map_ne_zero w).2 x₀
  have one : w (x / algebraMap w687479 Ω d) = 1 := by rw [map_div₀, hw.1, hd, div_self d₀]
  obtain ⟨r, hr, t, ht, u, e⟩ := (hR F E Ω a b s w hw g p c f).1 _ trivial one.le
  have unit : ∀ {r}, r ∈ _ → w r = 1 → w' r = 1 := fun h q => (L h).1.antisymm (not_lt.1 fun k => ((L h).2.1 k).ne q)
  have := congrArg w' e
  rwa [map_mul, unit ht u, unit hr (by rw [← e, map_mul, one, u, one_mul]), mul_one, map_div₀, hw'.1,
    div_eq_one_iff_eq d₀, ← hd] at this

end w439130.w611278.w561494
