import P.M86899
import P.M87254
import P.M76646

set_option autoImplicit false
noncomputable section
namespace w258468.w332925
open MvPolynomial Set Module Submodule
open w803620 (w392597 w161820 w588642 ht)
open w803620.w449964 (w602523)
open w955610 (Over)
open Fintype (card)
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K]
section
variable {V W : Submodule k K} {y : σ → K}
theorem w602732 (s : Finset ι) {f : ι → K} {U : ι → Submodule k K} (h : ∀ i, f i ∈ U i) : ∏ i ∈ s, f i ∈ ∏ i ∈ s, U i :=
  Finset.prod_hom_rel (r := fun (a : K) (U : Submodule k K) => a ∈ U) (one_le.1 le_rfl) fun a _ _ => mul_mem_mul (h a)
theorem w132371 (h1 : 1 ∈ W) (hy : ∀ i, y i ∈ W) {p : MvPolynomial σ k} {d : ℕ} (h : p.totalDegree ≤ d) : aeval y p ∈ W ^ d := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun α m => ?_
  rw [← Algebra.smul_def]
  refine smul_mem _ _ (pow_le_pow_right' (one_le.2 h1) ((le_totalDegree m).trans h) ?_)
  rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact w602732 _ fun i => pow_mem_pow W (hy i) _
theorem all (h1 : 1 ∈ W) {r m c : ℕ} {q : Fin r → K} (hq : ∀ i, q i ∈ W ^ m) {w : K} {i : Fin r} (h : q i * w ∈ W ^ c) : (∏ i, q i) * w ∈ W ^ (r + (c + r * m)) := by
  have a := Submodule.mul_mem_mul h (w602732 (Finset.univ.erase i) hq)
  rw [mul_right_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_const, ← pow_mul', ← _root_.pow_add] at a
  exact pow_le_pow_right' (one_le.2 h1) (le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right m ((Finset.card_le_univ _).trans_eq (Fintype.card_fin r))) c)) a
theorem w618541 [Module.Finite k V] {B : ℕ} (h : finrank k V ≤ B) : ∃ U : Fin B → K, span k (range U) = V := by
  refine ⟨fun i => if q : i < finrank k V then finBasis k V ⟨i, q⟩ else 0, le_antisymm (span_le.2 (range_subset_iff.2 fun i => ?_)) ?_⟩
  · split_ifs
    exacts [Subtype.prop _, V.zero_mem]
  · refine (map_subtype_top V).ge.trans ?_
    rw [← (finBasis k V).span_eq, map_span]
    refine span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.castLE h, dite_eq_left i.2⟩
theorem w995028 (fg : W.FG) {e : K} (e0 : e ≠ 0) (h : ∀ a ∈ V, e * a ∈ W) : Module.Finite k V ∧ finrank k V ≤ finrank k W := by
  have := Module.Finite.iff_fg.2 fg
  have i : Function.Injective ((LinearMap.mulLeft k e).restrict h) := fun a b q => Subtype.ext (mul_left_cancel₀ e0 (congrArg Subtype.val q))
  exact ⟨.of_injective _ i, LinearMap.finrank_le_finrank_of_injective i⟩
theorem lead {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {A : ℕ} {q : Fin A → K} {f : K} (h : ∑ α, q α * f ^ α.1 = 0) {a : Fin A} (top : ∀ α, q α ≠ 0 → α ≤ a)
    {H : Γ} (b : ∀ α, v (q α) ≤ H) : v (q a * f) ≤ H := by
  refine le_of_not_gt fun lt => ?_
  rw [map_mul] at lt
  have f1 : 1 < v f := lt_of_not_ge fun l => lt.not_ge ((mul_le_of_le_one_right' l).trans (b a))
  have p : ∀ n, 0 < v f ^ n := pow_pos (zero_lt_one.trans f1)
  have p' : 0 < v (q a) * v f ^ a.1 := mul_pos (zero_lt_iff.2 (left_ne_zero_of_mul (zero_le.trans_lt lt).ne')) (p _)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_eq_zero_iff_neg_eq] at h
  refine (v.map_sum_lt p'.ne' fun α m => ?_).ne ((congrArg v h).symm.trans (by rw [v.map_neg, map_mul, map_pow]))
  by_cases z : q α = 0
  · rwa [z, zero_mul, map_zero]
  rw [map_mul, map_pow]
  refine (mul_lt_mul_of_pos_right ((b α).trans_lt lt) (p _)).trans_le ?_
  rw [mul_assoc, ← pow_succ']
  exact mul_le_mul' le_rfl (pow_le_pow_right' f1.le ((top α z).lt_of_ne (Finset.ne_of_mem_erase m)))
variable [Fintype σ]
theorem v616128 (fg : V.FG) (A B : ℕ) (f : K) {e : K} (e0 : e ≠ 0) (hm : ∀ α ≤ A, ∀ β : σ → ℕ, (∀ i, β i ≤ B) → e * (f ^ α * ∏ i, y i ^ β i) ∈ V) (lt : finrank k V < (A + 1) * (B + 1) ^ card σ) :
    ∃ p : Fin (A + 1) → MvPolynomial σ k, {α | p α ≠ 0}.Nonempty ∧ (∀ α, (p α).totalDegree ≤ card σ * B) ∧ ∑ α, aeval y (p α) * f ^ α.1 = 0 := by
  classical
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨c, hc, ⟨α, β⟩, c0⟩ := Fintype.not_linearIndependent_iff.1 fun h : LinearIndependent k fun z : Fin (A + 1) × (σ → Fin (B + 1)) =>
    (⟨_, hm z.1 z.1.is_le (fun i => z.2 i) fun i => (z.2 i).is_le⟩ : V) => lt.not_ge (by simpa using h.fintype_card_le_finrank)
  refine ⟨fun α => ∑ β : σ → Fin (B + 1), monomial (Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)) (c (α, β)), ⟨α, fun z => c0 ?_⟩,
    fun α => totalDegree_finsetSum_le fun β _ => (totalDegree_monomial_le _ _).trans ?_, mul_left_cancel₀ e0 ?_⟩
  · have := congrArg (·.coeff (Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ))) z
    beta_reduce at this
    rw [coeff_sum, Finset.sum_eq_single β (fun β' _ n => by
      rw [coeff_monomial, ite_eq_right fun q => n (_root_.funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective q) i))]) (by simp)] at this
    simpa using this
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (Finset.sum_le_card_nsmul _ _ B fun i _ => (β i).is_le).trans_eq (by simp)
  · have := congrArg V.subtype hc
    simp only [map_sum, map_smul, subtype_apply, map_zero, Fintype.sum_prod_type] at this
    rw [mul_zero, ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Algebra.smul_def]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    ring
theorem w885870 [Fintype ι] {x : ι → K} {s : ℕ} (h : v667774 k s x) (tb : IsTranscendenceBasis k y) (hy : ∀ i, y i ∈ span k (range x)) (le : card σ ≤ card ι) {θ : K} (m : θ ∈ span k (range x)) :
    ∃ P ≠ (0 : MvPolynomial (Option σ) k), P.totalDegree ≤ s ∧ aeval (Option.elim · θ y) P = 0 := by
  obtain ⟨P, p0, d, z⟩ := h _ ((Fintype.card_option (α := σ)).trans_le (Nat.succ_le_succ le)) ((Option.elim · θ y) ∘ (Fintype.equivFin (Option σ)).symm)
    (fun i => by
      rw [Function.comp_apply]
      cases (Fintype.equivFin (Option σ)).symm i
      exacts [m, hy _])
    fun a => (AlgebraicIndependent.option_iff.1 ((algebraicIndependent_equiv _).1 a)).2 (tb.isAlgebraic.isAlgebraic θ)
  exact ⟨rename _ P, fun q => p0 (rename_injective _ (Fintype.equivFin (Option σ)).symm.injective (q.trans (map_zero _).symm)), (totalDegree_rename_le _ P).trans d, (aeval_rename ..).trans z⟩
end
theorem v952775 {n s j : ℕ} (h : n ≤ s) : 0 < (s * (j + 1)) ^ s ∧ (s * (j + 1)) ^ n ≤ (s * (j + 1)) ^ s := by
  rcases s.eq_zero_or_pos with rfl | p
  · simp [Nat.le_zero.1 h]
  · exact ⟨by positivity, Nat.pow_le_pow_right (by positivity) h⟩
variable [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {m m' : ℕ} {a b : K}
theorem w353355 (h : a ∈ w392597 D m) (h' : b ∈ w392597 D m') : a * b ∈ w392597 D (m + m') := w602523.2 fun O d => ((w602523.1 h O d).mul (w602523.1 h' O d)).mono (mul_one _).le
theorem v129402 (h : a ∈ w392597 D m) (n : ℕ) : a ^ n ∈ w392597 D (n * m) := w602523.2 fun O d => ((w602523.1 h O d).pow n).mono (one_pow _).le
theorem w392675 (h : a ∈ w392597 D m) (h' : a * b ∈ w392597 D m) {e E : ℕ} (l : e ≤ E) : a ^ E * b ^ e ∈ w392597 D (E * m) := by
  have := w353355 (v129402 h (E - e)) (v129402 h' e)
  rwa [mul_pow, ← mul_assoc, ← _root_.pow_add, ← add_mul, Nat.sub_add_cancel l] at this
theorem v537254 (fg : ∀ m, (w392597 D m).FG) {s l j : ℕ} (hs : card σ ≤ s) (w907786 : ∀ b > 0, finrank k (w392597 D (l * b)) ≤ (s * b) ^ card σ) {c t t' : K} {y : σ → K} (c0 : c ≠ 0) (hc : c ∈ w392597 D l)
    (hy : ∀ i, c * y i ∈ w392597 D l) (w271445 : 0 < j) (mt : t ∈ w392597 D (l * j)) (mt' : t' ∈ w392597 D (l * j)) : ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ s * (s * (s + 1)) ^ s * j ∧
      ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (s * (s * (s + 1)) ^ s * j) := by
  by_cases t0 : t' = 0
  · exact ⟨1, one_ne_zero, by simp, fun O _ => by simp [t0]⟩
  obtain ⟨w160042, hA⟩ := v952775 (j := s) hs
  replace hA := (Nat.pow_le_pow_left (Nat.mul_le_mul_left s (Nat.succ_le_succ hs)) _).trans hA
  generalize (s * (s + 1)) ^ s = A at w160042 hA ⊢
  obtain ⟨p, p0, d, z⟩ := v616128 (y := y) (fg (l * ((card σ + 1) * (A * j)))) A (A * j) (t / t') (e := t' ^ A * ∏ _ : σ, c ^ (A * j))
    (mul_ne_zero (pow_ne_zero _ t0) (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ c0)) (fun α l₁ β l₂ => by
      have := w353355 (w392675 mt' ((mul_div_cancel₀ t t0).symm ▸ mt) l₁) (w602523.2 fun O d => (w803620.w611169 Finset.univ fun i _ => w602523.1 (w392675 hc (hy i) (l₂ i)) O d).mono Finset.prod_const_one.le)
      rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      convert this using 2
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      ring) ((w907786 _ (by positivity)).trans_lt (by
      rw [← mul_assoc, mul_pow]
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_succ_of_le hA) (Nat.pow_le_pow_left (Nat.le_succ _) _) (by positivity)))
  obtain ⟨α, a0, top⟩ := exists_max_image _ id (toFinite _) p0
  replace d := fun α => ((d α).trans (Nat.mul_le_mul_right _ hs)).trans_eq (mul_assoc _ _ _).symm
  exact ⟨p α, a0, d α, fun O o => lead O.valuation z (fun α q => top α fun e => q (by rw [e, map_zero])) fun α =>
    w803620.w719281.w280421 o (w132371 (subset_span (mem_insert _ _)) (fun i => subset_span (mem_insert_of_mem _ (mem_range_self i))) (d α))⟩
theorem w990268 [Fintype ι] {x : ι → K} {y : σ → K} {O : ValuationSubring K} (h : w588642 D O 1 1 (ht y O ^ (2 * card σ))) (r : range y ⊆ range x) {M : ℕ} (lt : card σ < M)
    (v : O.valuation a ≤ ht y O ^ m) : w588642 D O m a (ht x O ^ (2 * M * m)) := by
  have := (h.pow m).smul (g' := a) (γ' := ht x O ^ (2 * M * m)) ((mul_le_mul' v le_rfl).trans (by
    rw [← pow_mul, ← _root_.pow_add]
    exact (pow_le_pow_left' (w803620.w942054 r) _).trans (pow_le_pow_right' (w803620.w017923 x O) (by nlinarith))))
  rwa [one_pow, mul_one, mul_one] at this
theorem w825663 [Fintype ι] {x : ι → K} {u : K} {l s c : ℕ} (hu : w161820 D l (fun O => (ht x O)⁻¹) u) (w222759 : m < l) (cs : c ≤ s) (h : w161820 D (l - m) (fun O => ht x O ^ s) a)
    (h' : w161820 D m (fun O => ht x O ^ c) b) : u ^ (2 * s) * a * b ∈ w392597 D (l * (2 * s + 1)) := by
  have := w803620.w449964.v407508 hu (c := 2 * s) fun O d => ((h O d).mul (h' O d)).mono ((_root_.pow_add _ _ _).ge.trans (pow_le_pow_right' (w803620.w017923 x O) (by omega)))
  rwa [Nat.sub_add_cancel w222759.le, ← mul_assoc (u ^ (2 * s)), show l + 2 * s * l = l * (2 * s + 1) by ring] at this
end w258468.w332925
