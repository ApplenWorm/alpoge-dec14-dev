import Mathlib

set_option autoImplicit false

namespace w581521.v974137.T
open MvPolynomial

variable {k σ : Type*} [Field k] (V : ValuationSubring k)
def w076845 (a : MvPolynomial σ k) : Prop := ∀ d, a.coeff d ∈ V
def v785893 (a : MvPolynomial σ k) : Prop := w076845 V a ∧ ∃ d, V.valuation (a.coeff d) = 1
variable {V}

theorem w495953 {a : MvPolynomial σ k} : w076845 V a ↔ a ∈ (map V.subtype : MvPolynomial σ V →+* _).range := by
  refine ⟨fun h => ?_, by rintro ⟨b, rfl⟩ d; rw [coeff_map]; exact (b.coeff d).2⟩
  rw [a.as_sum]
  exact sum_mem fun d _ => ⟨monomial d ⟨_, h d⟩, map_monomial ..⟩

theorem w677203 {b : MvPolynomial σ V} : v785893 V (map V.subtype b) ↔ map (IsLocalRing.residue V) b ≠ 0 := by
  rw [v785893, and_iff_right (w495953.mpr ⟨b, rfl⟩), ne_zero_iff]
  refine exists_congr fun d => ?_
  rw [coeff_map, coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit, V.valuation_eq_one_iff]; rfl

theorem v785893.mul {a b : MvPolynomial σ k} (ha : v785893 V a) (hb : v785893 V b) : v785893 V (a * b) := by
  obtain ⟨a, rfl⟩ := w495953.mp ha.1
  obtain ⟨b, rfl⟩ := w495953.mp hb.1
  rw [← map_mul, w677203, map_mul]
  exact mul_ne_zero (w677203.mp ha) (w677203.mp hb)

theorem v785893.v164908 {a : MvPolynomial σ k} (ha : v785893 V a) : a ≠ 0 := by
  rintro rfl; simpa using ha.2

theorem w052512 (d : σ →₀ ℕ) : v785893 V (monomial d (1 : k)) := by
  rw [← map_one V.subtype, ← map_monomial, w677203]; simp

theorem w076845.smul {a : MvPolynomial σ k} (ha : w076845 V a) {c : k} (hc : c ∈ V) : w076845 V (c • a) :=
  fun d => mul_mem hc (ha d)

theorem v046139 (V : ValuationSubring k) {a : MvPolynomial σ k} (h : a ≠ 0) : ∃ c : k, c ≠ 0 ∧ v785893 V (c • a) := by
  obtain ⟨d, hd, m⟩ := a.support.exists_max_image (fun d => V.valuation (a.coeff d)) (support_nonempty.mpr h)
  have n := mem_support_iff.mp hd
  refine ⟨_, inv_ne_zero n, fun e => (V.valuation_le_one_iff _).mp ?_, d, by simp [n]⟩
  rw [coeff_smul, smul_eq_mul, map_mul, map_inv₀]
  refine inv_mul_le_one_of_le₀ ?_ zero_le'
  by_cases he : e ∈ a.support
  · exact m e he
  · simp [notMem_support_iff.mp he]

theorem w076845.v058612 {a b : MvPolynomial σ k} (hb : v785893 V b) (h : w076845 V (a * b)) : w076845 V a := by
  by_cases a0 : a = 0
  · intro d; simp [a0]
  obtain ⟨c, c0, hc⟩ := v046139 V a0
  obtain ⟨d, hd⟩ := (hc.mul hb).2
  rw [smul_mul_assoc, coeff_smul, smul_eq_mul, map_mul] at hd
  rw [← inv_smul_smul₀ c0 a]
  refine hc.1.smul ((V.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hd]
  exact (V.valuation_le_one_iff _).mpr (h d)

variable (V σ) (F : Type*) [Field F] [Algebra (MvPolynomial σ k) F] [IsFractionRing (MvPolynomial σ k) F] [Algebra k F]
  [IsScalarTower k (MvPolynomial σ k) F]
local notation "ι" => algebraMap (MvPolynomial σ k) F

omit [IsFractionRing (MvPolynomial σ k) F] in
variable {σ F} in
theorem w241275 (c : k) (a : MvPolynomial σ k) : ι (c • a) = c • ι a :=
  map_smul (IsScalarTower.toAlgHom k (MvPolynomial σ k) F) c a

theorem w752823 {f : F} (h : f ≠ 0) : ∃ (c : k) (a b : MvPolynomial σ k), c ≠ 0 ∧ v785893 V a ∧ v785893 V b ∧ (c • f) * ι b = ι a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) f
  obtain ⟨c, c0, hc⟩ := v046139 V (a := a) fun e => h (by simp [e])
  obtain ⟨c', w090228, hc'⟩ := v046139 V (nonZeroDivisors.ne_zero hb)
  refine ⟨c / c', _, _, div_ne_zero c0 w090228, hc, hc', ?_⟩
  rw [w241275, w241275, smul_mul_smul_comm, div_mul_cancel₀ _ w090228, div_mul_cancel₀ _ (div_ne_zero_iff.mp h).2]

def w290733 : ValuationSubring F where
  carrier := {f | ∃ a b : MvPolynomial σ k, w076845 V a ∧ v785893 V b ∧ f * ι b = ι a}
  mul_mem' := fun ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨a * a', b * b',
    w495953.mpr (mul_mem (w495953.mp ha) (w495953.mp ha')), hb.mul hb', by rw [map_mul, map_mul, ← e, ← e']; ring⟩
  add_mem' := fun ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨a * b' + a' * b, b * b', w495953.mpr (add_mem
    (mul_mem (w495953.mp ha) (w495953.mp hb'.1)) (mul_mem (w495953.mp ha') (w495953.mp hb.1))), hb.mul hb', by
      rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
  one_mem' := ⟨1, 1, (w052512 0).1, w052512 0, one_mul _⟩
  zero_mem' := ⟨0, 1, fun _ => zero_mem _, w052512 0, by simp⟩
  neg_mem' := fun ⟨a, b, ha, hb, e⟩ => ⟨-a, b, w495953.mpr (neg_mem (w495953.mp ha)), hb, by rw [map_neg, ← e, neg_mul]⟩
  mem_or_inv_mem' f := by
    by_cases h : f = 0
    · exact .inl ⟨0, 1, fun _ => zero_mem _, w052512 0, by simp [h]⟩
    obtain ⟨c, a, b, c0, ha, hb, e⟩ := w752823 σ V F h
    refine (V.mem_or_inv_mem c).symm.imp (fun m => ⟨_, b, ha.1.smul m, hb, ?_⟩) fun m => ⟨_, a, hb.1.smul m, ha, ?_⟩
    · rw [w241275, ← e, smul_mul_assoc, inv_smul_smul₀ c0]
    · rw [w241275, ← e, smul_mul_assoc, mul_smul_comm, inv_mul_cancel_left₀ h]
variable {V σ F}

theorem w220690 {a : MvPolynomial σ k} : ι a ∈ w290733 σ V F ↔ w076845 V a :=
  ⟨fun ⟨_, _, ha, hb, e⟩ => .v058612 hb (IsFractionRing.injective _ F ((map_mul ..).trans e) ▸ ha),
    fun h => ⟨a, 1, h, w052512 0, by simp⟩⟩

theorem w764372 {a b : MvPolynomial σ k} (ha : w076845 V a) (hb : v785893 V b) : ι a / ι b ∈ w290733 σ V F :=
  ⟨a, b, ha, hb, div_mul_cancel₀ _ (by simpa using hb.v164908)⟩

theorem w526298 (f : F) : ∃ c : k, c ≠ 0 ∧ c • f ∈ w290733 σ V F := by
  by_cases h : f = 0
  · exact ⟨1, one_ne_zero, by simp [h]⟩
  obtain ⟨c, a, b, c0, ha, hb, e⟩ := w752823 σ V F h
  exact ⟨c, c0, a, b, ha.1, hb, e⟩

theorem w603871 (W : Submodule k F) (fg : W.FG) (f : F →ₗ[k] k) :
    ∃ c, ∀ y ∈ W, y ∈ w290733 σ V F → V.valuation (f y) ≤ V.valuation c := by
  classical
  obtain ⟨s, rfl⟩ := fg
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (MvPolynomial σ k)) s
  obtain ⟨c, c0, hc⟩ := v046139 V (nonZeroDivisors.ne_zero q.2)
  choose! a ha using hq
  have key : ∀ y ∈ Submodule.span k (s : Set F), ∃ r ∈ restrictSupport k (s.biUnion fun y => (a y).support : Set (σ →₀ ℕ)),
      ι r = y * ι (c • q.1) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => exact ⟨c • a y, Submodule.smul_mem _ _ fun d hd => Finset.mem_biUnion.mpr ⟨y, hy, hd⟩, by
        rw [w241275, w241275, ha y hy, mul_smul_comm, mul_comm, Algebra.smul_def q.1]⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨r, m, e⟩ := hy
      obtain ⟨r', m', e'⟩ := hz
      exact ⟨r + r', add_mem m m', by rw [map_add, e, e', add_mul]⟩
    | smul t y _ hy =>
      obtain ⟨r, m, e⟩ := hy
      exact ⟨t • r, Submodule.smul_mem _ _ m, by rw [w241275 t, e, smul_mul_assoc]⟩
  obtain ⟨d, -, hd⟩ := (insert 0 (s.biUnion fun y => (a y).support)).exists_max_image
    (fun d => V.valuation (f (ι (monomial d 1) / ι (c • q.1)))) (Finset.insert_nonempty ..)
  refine ⟨f (ι (monomial d 1) / ι (c • q.1)), fun y hy m => ?_⟩
  obtain ⟨r, hr, e⟩ := key y hy
  have ci : w076845 V r := w220690.mp (e ▸ mul_mem m (w220690.mpr hc.1))
  rw [eq_div_of_mul_eq (by simpa using hc.v164908) e.symm, r.as_sum, map_sum, Finset.sum_div, map_sum]
  refine V.valuation.map_sum_le fun x hx => ?_
  rw [← mul_one (r.coeff x), ← smul_eq_mul, ← smul_monomial, w241275 (r.coeff x), smul_div_assoc, map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (ci x))).trans (hd x (Finset.mem_insert_of_mem (hr hx)))

end w581521.v974137.T
