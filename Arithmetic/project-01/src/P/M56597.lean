import Mathlib

set_option autoImplicit false
namespace w341306.w399263
open Set
variable {K L V ι : Type} [Field K] [Field L] [AddCommGroup V] [Module K V]

theorem w083519 [Finite ι] (O : ValuationSubring K) (v : ι → V) : ∃ T : Finset ι, LinearIndependent K (fun i : T => v i) ∧ ∀ i, v i ∈ Submodule.span O.toSubring (v '' T) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨T, hT, w544947⟩ := (measure Finset.card).wf.has_min {T : Finset ι | ∀ i, v i ∈ Submodule.span O.toSubring (v '' T)}
    ⟨Finset.univ, fun i => Submodule.subset_span ⟨i, Finset.mem_coe.2 (Finset.mem_univ i), rfl⟩⟩
  refine ⟨T, Fintype.linearIndependent_iff.2 fun g e i => by_contra fun gi => ?_, hT⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (g i)) ⟨i, Finset.mem_univ i⟩
  have p : 0 < O.valuation (g a) := (O.valuation.pos_iff.2 gi).trans_le (ha i (Finset.mem_univ i))
  have a0 := O.valuation.pos_iff.1 p
  refine w544947 (T.erase a) (fun i => Submodule.span_le.2 ?_ (hT i)) (Finset.card_erase_lt_of_mem a.2)
  rintro _ ⟨b, hb, rfl⟩
  by_cases h : b = a
  · have : v a = -∑ i ∈ Finset.univ.erase a, (g i / g a) • v i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at e
      rw [← inv_smul_smul₀ a0 (v a), eq_neg_of_add_eq_zero_left e, smul_neg, Finset.smul_sum]
      simp only [smul_smul, div_eq_inv_mul]
    rw [h, this]
    refine neg_mem (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ (⟨g i / g a, (O.valuation_le_one_iff _).1 ?_⟩ : O.toSubring)
      (Submodule.subset_span ⟨i, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun c => Finset.ne_of_mem_erase hi (Subtype.ext c), i.2⟩), rfl⟩))
    rw [map_div₀]; exact (div_le_one₀ p).2 (ha i (Finset.mem_univ i))
  · exact Submodule.subset_span ⟨b, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hb⟩), rfl⟩

theorem v757872 {q : ℕ} (φ : Fin q → V →ₗ[K] K) (h : LinearIndependent K φ) : ∃ D : Fin q → V, ∀ l l', φ l' (D l) = if l = l' then 1 else 0 := by
  have s : LinearMap.range (LinearMap.pi φ) = ⊤ := by
    by_contra c
    obtain ⟨μ, w310890, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have z := Fintype.linearIndependent_iff.1 h (fun i => μ fun j => if i = j then 1 else 0) (LinearMap.ext fun x => by
      have := (μ.pi_apply_eq_sum_univ (LinearMap.pi φ x)).symm.trans (le ⟨x, rfl⟩)
      simpa [mul_comm] using this)
    exact w310890 (LinearMap.ext fun x => by rw [μ.pi_apply_eq_sum_univ]; simp [z])
  choose D hD using fun l => LinearMap.range_eq_top.1 s fun l' => if l = l' then 1 else 0
  exact ⟨D, fun l l' => congrFun (hD l) l'⟩

theorem v469795 [Finite ι] (O : ValuationSubring K) (f : ι → V →ₗ[K] K) : ∃ (q : ℕ) (e : Fin q → ι) (D : Fin q → V), (∀ i l, f i (D l) ∈ O) ∧
    ∀ x i, f i (x - ∑ l, f (e l) x • D l) = 0 := by
  obtain ⟨T, li, sp⟩ := w083519 O f
  obtain ⟨D, hD⟩ := v757872 _ (li.comp _ T.equivFin.symm.injective)
  have key : ∀ (S : Submodule O.toSubring K) x, (∀ l, f (T.equivFin.symm l) x ∈ S) → ∀ i, f i x ∈ S := fun S x h i =>
    Submodule.span_induction (p := fun g _ => g x ∈ S) (by rintro _ ⟨j, hj, rfl⟩; simpa using h (T.equivFin ⟨j, hj⟩)) S.zero_mem (fun _ _ _ _ => S.add_mem)
      (fun a _ _ => S.smul_mem a) (sp i)
  simp only [Function.comp_apply] at hD
  refine ⟨_, fun l => T.equivFin.symm l, D, fun i l => ?_, fun x => key ⊥ _ fun l => by simp [hD]⟩
  obtain ⟨a, ha⟩ := Submodule.mem_one.1 (key 1 (D l) (fun l' => by
    rw [hD]
    split_ifs
    exacts [Submodule.mem_one.2 ⟨1, map_one _⟩, zero_mem _]) i)
  exact ha ▸ a.2

theorem v761929 [Algebra K L] {J : Type} [Finite J] [Nonempty J] {p m : ℕ} (m0 : 0 < m) (O : ValuationSubring K) (O' : J → ValuationSubring L) (s : J → L) (q : J → ℕ)
    (f : (Σ j, Fin (q j)) → V →ₗ[K] K) (g : Fin p → V →ₗ[K] K) (c : ∀ j, Fin p → Fin (q j) → L) (M : J → Matrix (Fin p) (Fin p) L)
    (up : ∀ j, ∀ x ∈ O, algebraMap K L x ∈ O' j) (s0 : ∀ j, s j ≠ 0) (hc : ∀ j b i, c j b i ∈ O' j)
    (h : ∀ x j b, ∑ a, M j b a * algebraMap K L (g a x) = ∑ i, c j b i * algebraMap K L (f ⟨j, i⟩ x)) (hs : ∀ j, (O' j).valuation (s j) ≤ (O' j).valuation (M j).det ^ m) :
    ∃ (ρ : K) (r : ℕ) (e : Fin r → Σ j, Fin (q j)) (t : Fin p → Fin r → K), (∀ x a, g a x = ∑ l, t a l * f (e l) x) ∧
      (∀ I : Fin p → Fin r, O.valuation (Matrix.of fun a b => t a (I b)).det ≤ O.valuation ρ) ∧ ∀ j, s j * algebraMap K L ρ ^ m ∈ O' j := by
  obtain ⟨r, e, D, hO, h0⟩ := v469795 O f
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have d0 : (M j₀).det ≠ 0 := fun z => ((O' j₀).valuation.pos_iff.2 (s0 j₀)).not_ge ((hs j₀).trans_eq (by rw [z, map_zero, zero_pow m0.ne']))
  have fr : ∀ x a, g a x = ∑ l, g a (D l) * f (e l) x := fun x a => by
    have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero d0 (v := fun a => algebraMap K L (g a (x - ∑ l, f (e l) x • D l)))
      (funext fun b => (h _ j₀ b).trans (Finset.sum_eq_zero fun i _ => by rw [h0, map_zero, mul_zero]))) a
    rw [Pi.zero_apply, map_eq_zero, map_sub, sub_eq_zero, map_sum] at this
    simpa only [map_smul, smul_eq_mul, mul_comm] using this
  rcases isEmpty_or_nonempty (Fin p → Fin r) with E | E
  · exact ⟨0, r, e, _, fr, E.elim, fun j => by rw [map_zero, zero_pow m0.ne', mul_zero]; exact zero_mem _⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin p → Fin r => O.valuation (Matrix.of fun a b => g a (D (I b))).det
  refine ⟨_, r, e, fun a l => g a (D l), fr, hI, fun j => ((O' j).valuation_le_one_iff _).1 ?_⟩
  have mem : (M j).det * algebraMap K L (Matrix.of fun a b => g a (D (I b))).det ∈ O' j := by
    rw [RingHom.map_det, ← Matrix.det_mul, Matrix.det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
    rw [Matrix.mul_apply]
    exact (congrArg (· ∈ O' j) (h (D (I b)) j (σ b))).mpr (sum_mem fun i _ => mul_mem (hc j _ i) (up j _ (hO _ _)))
  rw [map_mul, map_pow]
  refine (mul_le_mul' (hs j) le_rfl).trans ?_
  rw [← mul_pow, ← map_mul]
  exact pow_le_one' (((O' j).valuation_le_one_iff _).2 mem) m

def ev (k : Type) [Field k] [Algebra k K] (x y : K) : Derivation k K K →ₗ[K] K where
  toFun D := D x / y
  map_add' _ _ := add_div _ _ _
  map_smul' _ _ := mul_div_assoc _ _ _
theorem w362701 (k : Type) [Field k] [Algebra k K] (x y : K) (D : Derivation k K K) : ev k x y D = D x / y := rfl
end w341306.w399263
