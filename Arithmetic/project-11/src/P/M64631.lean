import P.M97494

section

noncomputable section
namespace w403962.w820376.w552837
open Polynomial

namespace w693130

variable {L : Type} [Field L] [CharZero L]

def w645215 (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
    (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧ ∀ i j, PowerSeries.coeff 0 (a i) =
        PowerSeries.coeff 0 (a j) → a i = a j

omit [CharZero L] in
theorem w058801 {n : ℕ} {g : (PowerSeries L)[X]} (hg : w645215 n g)
    {r : PowerSeries L}
    (hr : g.eval r = 0) (h0 : PowerSeries.constantCoeff r = 0) : r = 0 := by
  obtain ⟨a, rfl, ha, -⟩ := hg
  rw [eval_prod, Finset.prod_eq_zero_iff] at hr
  obtain ⟨i, -, hi⟩ := hr
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  rw [hi] at h0 ⊢
  exact ha i (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])

theorem w167279 {R : Type} [CommRing R] [Algebra ℚ R] (n : ℕ) (g : R[X]) :
    C ((n : R) + 1) * w254519 n g = derivative g := by
  have h : C ((n : R) + 1) = algebraMap ℚ R[X] ((n : ℚ) + 1) := by
    rw [Polynomial.algebraMap_apply]; simp
  rw [h, ← Algebra.smul_def, w254519, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem w113018 {R : Type} [CommRing R] [Algebra ℚ R] (n m : ℕ) (g : R[X]) :
    (w254519 n g).coeff m = ((n + 1 : ℚ)⁻¹ * (m + 1)) • g.coeff (m + 1) := by
  rw [w254519, coeff_smul, coeff_derivative, mul_smul]
  congr 1
  rw [Algebra.smul_def, mul_comm]
  simp

theorem w182199 {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {n : ℕ}
    {g : R[X]}
    (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (w254519 n g).Monic ∧ (w254519 n g).natDegree = n := by
  have hle : (w254519 n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [w113018, coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
      smul_zero]
  have hn : (w254519 n g).coeff n = 1 := by
    rw [w113018, ← hd, hg.coeff_natDegree, inv_mul_cancel₀ (by positivity), one_smul]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hn,
      natDegree_eq_of_le_of_coeff_ne_zero hle (by simp [hn])⟩

theorem w999158 {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] (n k : ℕ)
    (g : R[X]) :
    (w364608 n k g).Monic ∧ (w364608 n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [w364608, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem w253844 {p : L[X]} {α : L} {m : ℕ} (hm : m < rootMultiplicity α p) :
    (hasseDeriv m p).eval α = 0 := by
  have h := isRoot_iterate_derivative_of_lt_rootMultiplicity hm
  rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast m.factorial_ne_zero)

theorem w031388 {n : ℕ} {g : (PowerSeries L)[X]} {b : Fin n → PowerSeries L}
    (hb : w254519 n g = ∏ j, (X - C (b j))) {α : L}
    (hα : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α) :
    ∃ j, PowerSeries.constantCoeff (b j) = α := by
  rw [derivative_map, ← w167279, hb, IsRoot.def, eval_map, eval₂_mul,
    eval₂_finsetProd, mul_eq_zero, Finset.prod_eq_zero_iff] at hα
  rcases hα with h | ⟨j, -, hj⟩
  · have h' : (n : L) + 1 = 0 := by simpa using h
    exact absurd h' (Nat.cast_add_one_ne_zero n)
  · rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩

theorem w264853 (hC : w558153) {n : ℕ} (k : ℕ) {g : (PowerSeries L)[X]}
    {b : Fin n → PowerSeries L} (hb : w254519 n g = ∏ j, (X - C (b j))) (j : Fin n) :
    (w364608 n k g).eval ((hasseDeriv k g).eval (b j)) = 0 := by
  rw [w364608, hb, hC (PowerSeries L) n b (hasseDeriv k g), eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

theorem w694481 (n : ℕ) (g : (PowerSeries L)[X])
    (hs : ∀ s ∈ v446644 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) :
    (∀ i ≤ n, PowerSeries.coeff 0 (g.coeff i) = 0 → g.coeff i = 0) ∧
      (∀ s ∈ v446644 n (w254519 n g), PowerSeries.coeff 0 s = 0 → s = 0) ∧
      ∀ k ≤ n, ∀ s ∈ v446644 n (w364608 n k g), PowerSeries.coeff 0 s = 0 → s = 0 := by
  rw [v446644] at hs
  refine ⟨fun i hi => hs _ ?_, fun s h => hs s ?_, fun k hk s h => hs s ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), h⟩)

theorem v768555 (hS : w107927) (hC : w558153) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ v446644 n g, PowerSeries.coeff 0 s = 0 → s = 0) → w645215 n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ v446644 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) {α : L}
    (hα : (g.map PowerSeries.constantCoeff).IsRoot α) :
    ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ rootMultiplicity α (g.map PowerSeries.constantCoeff) ∣ g := by
  obtain ⟨-, w361782, w890153⟩ := w694481 n g hs
  have w713276 : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  by_cases w197245 : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α
  · obtain ⟨hm, w424745⟩ := w182199 hg hd
    obtain ⟨b, hb, -, -⟩ := ih _ hm w424745 w361782
    obtain ⟨j, hj⟩ := w031388 hb w197245
    refine ⟨b j, hj, (le_rootMultiplicity_iff hg.ne_zero).mp ?_⟩
    have hμ : rootMultiplicity α (g.map PowerSeries.constantCoeff) ≤ n + 1 := by
      classical
      rw [← count_roots, ← hd, ← hg.natDegree_map PowerSeries.constantCoeff]
      exact (Multiset.count_le_card _ _).trans (card_roots' _)
    obtain ⟨m, hm'⟩ : ∃ m, rootMultiplicity α (g.map PowerSeries.constantCoeff) = m + 1 :=
      ⟨_ - 1, (Nat.succ_pred_eq_of_pos ((rootMultiplicity_pos w713276).mpr hα)).symm⟩
    rw [hm', Nat.succ_le_iff]
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hg.ne_zero
        (fun i hi => ?_)
      (mem_nonZeroDivisors_of_ne_zero ?_)
    · have hc : (hasseDeriv i g).eval (b j) = 0 := by
        obtain ⟨w672386, hcd⟩ := w999158 n i g
        refine w058801 (ih _ w672386 hcd (w890153 i (by omega)))
            (w264853 hC i hb j) ?_
        rw [← eval₂_hom, ← eval_map, ← hasseDeriv_map, hj]
        exact w253844 (by omega)
      rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, hc, smul_zero]
    · intro h
      have h' := congrArg PowerSeries.constantCoeff h
      rw [map_natCast, map_zero] at h'
      exact m.factorial_ne_zero (by exact_mod_cast h')
  · obtain ⟨η, hη, w543687⟩ := hS L g α hα w197245
    refine ⟨η, w543687, (pow_dvd_pow _ ?_).trans (by rw [pow_one]; exact dvd_iff_isRoot.mpr hη)⟩
    exact not_lt.mp fun h => w197245 ((one_lt_rootMultiplicity_iff_isRoot w713276).mp h).2

omit [CharZero L] in
theorem w217067 [IsAlgClosed L] [DecidableEq L] {g : (PowerSeries L)[X]} (hg : g.Monic)
    (β : L → PowerSeries L)
    (hβ : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, PowerSeries.constantCoeff (β α) = α ∧
      (X - C (β α)) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g) :
    g = (((g.map PowerSeries.constantCoeff).roots.map β).map fun r => X - C r).prod := by
  refine eq_of_monic_of_dvd_of_natDegree_le
      (monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r) hg ?_ ?_
  · rw [Multiset.map_map, Finset.prod_multiset_map_count]
    refine Finset.prod_dvd_of_coprime (fun α hα α' hα' w713276 => ?_)
      fun α hα => (hβ α (Multiset.mem_toFinset.mp hα)).2
    simp only [Function.onFun, Function.comp_apply]
    refine IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub ?_)
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, (hβ α (Multiset.mem_toFinset.mp hα)).1,
      (hβ α' (Multiset.mem_toFinset.mp hα')).1]
    exact (sub_ne_zero.mpr w713276).isUnit
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
      IsAlgClosed.card_roots_eq_natDegree, hg.natDegree_map]

omit [CharZero L] in
theorem v145570 (M : Multiset (PowerSeries L)) {m : ℕ} (hm : M.card = m) :
    ∃ a : Fin m → PowerSeries L, (M.map fun r => X - C r).prod = ∏ i, (X - C (a i)) ∧ ∀ i,
        a i ∈ M := by
  obtain ⟨l, rfl⟩ : ∃ l : List (PowerSeries L), (l : Multiset (PowerSeries L)) = M :=
    ⟨M.toList, Multiset.coe_toList M⟩
  have hl : l.length = m := by simpa using hm
  subst hl
  refine ⟨fun i => l[i], ?_, fun i => Multiset.mem_coe.mpr (List.getElem_mem _)⟩
  rw [Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l fun r => X - C r).symm

theorem w991375 [IsAlgClosed L] (hS : w107927) (hC : w558153) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ v446644 n g, PowerSeries.coeff 0 s = 0 → s = 0) → w645215 n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ v446644 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) : w645215 (n + 1) g := by
  classical
  have w713276 : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  have hlift : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g := fun α hα => by
    rw [count_roots]
    exact v768555 hS hC ih hg hd hs ((mem_roots w713276).mp hα)
  choose! β hβ using hlift
  have w728137 := w217067 hg β hβ
  have hcard : ((g.map PowerSeries.constantCoeff).roots.map β).card = n + 1 := by
    rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hg.natDegree_map, hd]
  obtain ⟨a, ha, hmem⟩ := v145570 _ hcard
  have w432456 : ∀ i, ∃ α ∈ (g.map PowerSeries.constantCoeff).roots,
      β α = a i ∧ PowerSeries.constantCoeff (a i) = α := fun i => by
    obtain ⟨α, hα, h⟩ := Multiset.mem_map.mp (hmem i)
    exact ⟨α, hα, h, h ▸ (hβ α hα).1⟩
  refine ⟨a, w728137.trans ha, fun i h0 => ?_, fun i j hij => ?_⟩
  · obtain ⟨α, hα, hβα, hα0⟩ := w432456 i
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0] at h0
    subst h0
    have hc0 : g.coeff 0 = 0 := by
      refine (w694481 n g hs).1 0 (Nat.zero_le n) ?_
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_map, coeff_zero_eq_eval_zero]
      exact (mem_roots w713276).mp hα
    have hg0 : g.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hc0]
    rw [w728137, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hg0
    simp only [Multiset.map_map, Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub,
      neg_eq_zero, Multiset.mem_map] at hg0
    obtain ⟨α', hα', h'⟩ := hg0
    have w918091 : α' = 0 := by rw [← (hβ α' hα').1, h', map_zero]
    rw [← hβα, ← w918091, h']
  · obtain ⟨α, -, hβα, hα⟩ := w432456 i
    obtain ⟨α', -, w725468, hα'⟩ := w432456 j
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hα, hα'] at hij
    rw [← hβα, ← w725468, hij]

theorem w804874 [IsAlgClosed L] (hS : w107927) (hC : w558153) (n : ℕ) :
    ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ v446644 n g, PowerSeries.coeff 0 s = 0 → s = 0) → w645215 n g := by
  induction n with
  | zero =>
    intro g hg hd _
    refine ⟨Fin.elim0, ?_, fun i => i.elim0, fun i => i.elim0⟩
    rw [eq_one_of_monic_natDegree_zero hg hd, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih => exact fun g hg hd hs => w991375 hS hC ih hg hd hs

end w693130

theorem w811615 : w693130 := fun hS hC _ _ _ _ n g hg hd hs =>
  w693130.w804874 hS hC n g hg hd hs

end w403962.w820376.w552837
