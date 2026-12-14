import P.M31453

namespace w439130.v240138.w749911
open Polynomial Module
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem w965236 (U₀ : ValuationSubring L) (h : ∀ a ∈ W, algebraMap K L a ∈ U₀) :
    ∃ U : ValuationSubring L, w652623 W U ∧ ∀ x, U₀.valuation x < 1 → U.valuation x < 1 := by
  have le : ∀ a ∈ W, U₀.valuation (algebraMap K L a) ≤ 1 := fun a c => (U₀.valuation_le_one_iff _).2 (h a c)
  have mul : ∀ {x y : L} {a b : K}, a ∈ W → b ∈ W → U₀.valuation (x - algebraMap K L a) < 1 →
      U₀.valuation (y - algebraMap K L b) < 1 → U₀.valuation (x * y - algebraMap K L (a * b)) < 1 := by
    intro x y a b ha hb hx hy
    have : x * y - algebraMap K L (a * b) = (x - algebraMap K L a) * (y - algebraMap K L b) +
      (algebraMap K L a * (y - algebraMap K L b) + algebraMap K L b * (x - algebraMap K L a)) := by
      rw [map_mul]; ring
    rw [this]
    refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_) <;> rw [map_mul]
    exacts [(mul_le_of_le_one_left' hx.le).trans_lt hy, (mul_le_of_le_one_left' (le a ha)).trans_lt hy,
      (mul_le_of_le_one_left' (le b hb)).trans_lt hx]
  have add : ∀ {x y : L} {a b : K}, U₀.valuation (x - algebraMap K L a) < 1 →
      U₀.valuation (y - algebraMap K L b) < 1 → U₀.valuation (x + y - algebraMap K L (a + b)) < 1 := by
    intro x y a b hx hy
    rw [map_add, add_sub_add_comm]
    exact Valuation.map_add_lt _ hx hy
  let A : Subring L :=
    { carrier := {x | ∃ a ∈ W, U₀.valuation (x - algebraMap K L a) < 1}
      mul_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨_, mul_mem ha hb, mul ha hb hx hy⟩
      add_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨_, add_mem ha hb, add hx hy⟩
      one_mem' := ⟨1, one_mem _, by simp⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := fun ⟨a, ha, hx⟩ => ⟨-a, neg_mem ha, by rwa [map_neg, ← neg_sub', Valuation.map_neg]⟩ }
  let J : Ideal A :=
    { carrier := {x | ∃ a, W.valuation a < 1 ∧ U₀.valuation (x.1 - algebraMap K L a) < 1}
      add_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨_, Valuation.map_add_lt _ ha hb, add hx hy⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := fun ⟨_, a, ha, hx⟩ _ ⟨b, hb, hy⟩ => ⟨a * b, by
        rw [map_mul]; exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 ha)).trans_lt hb,
        mul ha ((W.valuation_le_one_iff _).1 hb.le) hx hy⟩ }
  have w513829 : J ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    rintro ⟨b, hb, hx⟩
    have e : W.valuation (1 - b) = 1 := Valuation.map_one_sub_of_lt _ hb
    have e0 : 1 - b ≠ 0 := fun z => by simp [z] at e
    have := le (1 - b)⁻¹ ((W.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one]))
    have hx' : U₀.valuation (algebraMap K L (1 - b)) < 1 := by simpa using hx
    have := (mul_le_of_le_one_left' this).trans_lt hx'
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ e0] at this
    simp at this
  obtain ⟨U, hA, hU⟩ := J.image_subset_nonunits_valuationSubring w513829
  have key : ∀ x a, W.valuation a < 1 → U₀.valuation (x - algebraMap K L a) < 1 → U.valuation x < 1 :=
    fun x a ha hx => U.mem_nonunits_iff.1 (hU ⟨⟨x, a, (W.valuation_le_one_iff _).1 ha.le, hx⟩, ⟨a, ha, hx⟩, rfl⟩)
  refine ⟨U, fun a => ⟨fun c => ?_, fun c => hA ⟨a, c, by simp⟩⟩, fun x hx => key x 0 (by simp) (by simpa using hx)⟩
  by_contra n
  have a0 : a ≠ 0 := fun z => n (z ▸ zero_mem _)
  have h1 : 1 < W.valuation a := not_le.1 fun c => n ((W.valuation_le_one_iff _).1 c)
  have := key (algebraMap K L a⁻¹) a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1) (by simp)
  have := (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 c)).trans_lt this
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ a0] at this
  simp at this

theorem v263823 [IsAlgClosed K] (U : ValuationSubring L) {φ : L} {p : K[X]} (hp : p.Monic)
    (hW : ∀ i, p.coeff i ∈ W) (h : U.valuation (aeval φ p) < 1) : ∃ a ∈ W, U.valuation (φ - algebraMap K L a) < 1 := by
  by_contra! n
  have e := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  refine h.not_ge ?_
  rw [e, map_multiset_prod, map_multiset_prod]
  refine Multiset.one_le_prod_of_one_le fun x hx => ?_
  simp only [Multiset.mem_map] at hx
  obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩ := hx
  have : p ∈ lifts (algebraMap W K) := (lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hW i⟩, rfl⟩
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic this hp
  have : IsIntegral W a := ⟨q, hm, by rw [← eval_map, hq]; exact (mem_roots hp.ne_zero).1 ha⟩
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  simpa using n b b.2

theorem w724149 {k ι : Type} [Field k] {n : ℕ} (v : ι → Fin n → k)
    (h : ∀ c : Fin n → k, (∀ i, ∑ a, c a * v i a = 0) → c = 0) :
    ∃ σ : Fin n → ι, (Matrix.of fun a a' => v (σ a') a).det ≠ 0 := by
  have top : Submodule.span k (Set.range v) = ⊤ := by
    by_contra c
    obtain ⟨l, w702372, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := h (fun a => l fun j => if a = j then 1 else 0) fun i => by
      have : l (v i) = 0 := hl (Submodule.subset_span ⟨i, rfl⟩)
      rw [l.pi_apply_eq_sum_univ (v i)] at this
      simpa only [smul_eq_mul, mul_comm] using this
    refine w702372 (LinearMap.ext fun x => ?_)
    rw [l.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun a _ => by rw [congrFun this a]; simp
  obtain ⟨f, hf, -, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range v)
  have e : n = finrank k (Submodule.span k (Set.range v)) := by rw [top]; simp
  choose σ hσ using hf
  refine ⟨fun a => σ (a.cast e), ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  convert hi.comp _ (Fin.cast_injective e) using 1
  ext a a'
  simp [hσ]

theorem w422261 (R : Subring K) (φ : L) : gen R {φ} ≤ w163803 R φ := fun x hx =>
  w832222.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : gen R {φ})))

theorem w510790 {m : ℕ} (c : w289150 K L m) {B : Subring L} {p : K[X][Y]} (hφ : c.φ ∈ B) (hz : c.z ∈ B)
    (hp : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ B) : c.val p ∈ B := by
  rw [w289150.val, p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem hz _)
  rw [Algebra.smul_def]
  exact mul_mem (hp i j) (pow_mem hφ _)

end w439130.v240138.w749911
