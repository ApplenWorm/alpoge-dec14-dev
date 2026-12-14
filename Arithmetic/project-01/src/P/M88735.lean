import P.M11340

namespace w823596.w046291

open w686899 Polynomial
open w454763

theorem w241883 {b : ℕ} {q : ℚ} (h : (q : w340002) ∈ w199237 b) :
    ∃ n ∈ w682678.w399788 b, ∃ d ∈ w682678.w399788 b, (q : w340002) = (n : w340002) / d := by
  obtain ⟨g, h0, -, h2, h3⟩ := h
  by_cases hq : q = 0
  · exact ⟨0, w682678.w267813.2 (by simp), 0, w682678.w267813.2 (by simp), by simp [hq]⟩
  have h4 : aeval q g = 0 := by
    apply (algebraMap ℚ w340002).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact h3
  obtain ⟨f, hf, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g h0 0
  generalize rootMultiplicity 0 g = k at hf
  simp only [map_zero, sub_zero, X_dvd_iff] at hf hn
  have h5 : aeval q f = 0 := by simpa [hf, hq] using h4
  have e1 : f.coeff 0 = g.coeff k := by simpa [hf] using (coeff_X_pow_mul f k 0).symm
  refine ⟨IsFractionRing.num ℤ q, w682678.w267813.2 ?_, IsFractionRing.den ℤ q, w682678.w267813.2 ?_, ?_⟩
  · exact (Int.natAbs_le_of_dvd_ne_zero (num_dvd_of_is_root h5) hn).trans (e1 ▸ h2 k)
  · exact (Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root h4)
      (leadingCoeff_ne_zero.2 h0)).trans (h2 _)
  · have := congrArg (Rat.cast : ℚ → w340002) (IsFractionRing.mk'_num_den' ℤ q)
    simpa using this.symm

theorem w643487 (z : w340002) : (∃ q : ℚ, (q : w340002) = z) ↔ ∀ g : RingAut w340002, g z = z := by
  have : IsAlgClosure ℚ w340002 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w340002 := IsAlgClosure.isGalois ℚ w340002
  refine ⟨?_, fun h => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2
    fun g => h g.toRingEquiv⟩
  rintro ⟨q, rfl⟩ g
  simp

def v240138 (S : List w340002) : Prop :=
  ∀ i ∈ List.range S.length.succ, ∃ q : ℚ, (q : w340002) = (S.map fun w => (i : w340002) - w).prod

theorem w312695 (g : RingAut w340002) (S : List w340002) (i : ℕ) :
    g (S.map fun w => (i : w340002) - w).prod = ((S.map g).map fun w => (i : w340002) - w).prod := by
  simp [map_list_prod, Function.comp_def]

theorem v240138.v509008 {S : List w340002} (h : v240138 S) (g : RingAut w340002) {z : w340002} (hz : z ∈ S) :
    g z ∈ S := by
  have d : ∀ L : List w340002, (C 1 * (L.map fun w => X - C w).prod).natDegree ≤ L.length := fun L => by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans ?_)
    simp [Function.comp_def]
  have : C 1 * (S.map fun w => X - C w).prod = C 1 * ((S.map g).map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (S.length + 1))
      (v := fun i : ℕ => (i : w340002)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (C 1 * (S.map fun w => X - C w).prod)
        (C 1 * ((S.map g).map fun w => X - C w).prod)
      have := d S
      have := d (S.map g)
      rw [List.length_map] at this
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [v187811, v187811, ← w312695,
        (w643487 _).1 (h i (by simpa using hi))]
  have e := congrArg (eval (g z)) this
  rw [v187811, v187811, one_mul, one_mul,
    List.prod_eq_zero (l := (S.map g).map fun w => g z - w)
      (List.mem_map.2 ⟨g z, List.mem_map_of_mem hz, sub_self _⟩), List.prod_eq_zero_iff] at e
  obtain ⟨w, hw, e⟩ := List.mem_map.1 e
  rwa [sub_eq_zero.1 e]

theorem w880870 {S : List w340002} (hn : S.Nodup) (h : ∀ (g : RingAut w340002), ∀ z ∈ S, g z ∈ S) :
    v240138 S := fun i _ => (w643487 _).2 fun g => by
  rw [w312695]
  refine (List.Perm.map _ ((List.perm_ext_iff_of_nodup (hn.map g.injective) hn).2
    fun z => ⟨fun hz => ?_, fun hz => ?_⟩)).prod_eq
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact h g w hw
  · exact List.mem_map.2 ⟨g.symm z, h g.symm z hz, g.apply_symm_apply z⟩

theorem w941050 {L : List w340002} (h : ∀ (g : RingAut w340002), ∀ z ∈ L, g z ∈ L) {x : w340002} (hx : x ∈ L)
    (y : w340002) : (∀ S ∈ L.sublists', v240138 S → x ∈ S → y ∈ S) ↔ ∃ g : RingAut w340002, g x = y := by
  classical
  constructor
  · intro H
    have m : ∀ z, z ∈ L.dedup.filter (fun z => decide (∃ g : RingAut w340002, g x = z)) ↔
        ∃ g : RingAut w340002, g x = z := fun z => by
      simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq]
      exact and_iff_right_of_imp fun ⟨g, hg⟩ => hg ▸ h g x hx
    refine (m y).1 (H _ (List.mem_sublists'.2 (List.filter_sublist.trans L.dedup_sublist))
      (w880870 (L.nodup_dedup.filter _) fun g z hz => ?_) ((m x).2 ⟨1, rfl⟩))
    obtain ⟨g', rfl⟩ := (m z).1 hz
    exact (m _).2 ⟨g * g', rfl⟩
  · rintro ⟨g, rfl⟩ S - hS hx
    exact hS.v509008 g hx

theorem w201548 (g : RingAut w340002) (f : List w340002) (N : ℕ) : ev (f.map g) N = g (ev f N) := by
  simp only [ev, w622797, map_sum, List.length_map, map_mul, map_pow, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.1 hi]

theorem w034299 (T : List (List w340002)) (w660904 : List w340002) :
    ∃ N : ℕ, ∀ t ∈ T, t.length = w660904.length → ev t N = ev w660904 N → t = w660904 := by
  have : ∀ t : List w340002, {N : ℕ | t.length = w660904.length ∧ ev t N = ev w660904 N ∧ t ≠ w660904}.Finite := by
    intro t
    by_cases h : w455305 t - w455305 w660904 = 0
    · refine Set.finite_empty.subset fun N ⟨h1, _, h3⟩ => h3 ?_
      refine List.ext_getElem h1 fun i a b => ?_
      rw [← List.getD_eq_getElem _ 0 a, ← List.getD_eq_getElem _ 0 b, ← w754443, ← w754443,
        sub_eq_zero.1 h]
    · refine ((finite_setOfPred_isRoot h).preimage
        (f := fun N : ℕ => (N : w340002)) Nat.cast_injective.injOn).subset fun N ⟨_, h2, _⟩ => ?_
      simp [w934367, h2]
  obtain ⟨N, hN⟩ := ((List.finite_toSet T).biUnion fun t _ => this t).exists_notMem
  refine ⟨N, fun t ht h1 h2 => by_contra fun h3 => hN (Set.mem_biUnion ht ⟨h1, h2, h3⟩)⟩

variable [Primcodable w340002] [w064767] {A : Type} [Primcodable A]

theorem w535892 {z : A → w340002} (hz : Computable z) : ComputablePred fun a => ∃ q : ℚ, (q : w340002) = z a := by
  obtain ⟨S, h1, h2⟩ := w604295
  refine w536098 (p := fun z : w340002 => ∃ q : ℚ, (q : w340002) = z) (ComputablePred.of_eq
    (p := fun z : w340002 => ∃ n ∈ w682678.w399788 (S [z]).2, ∃ d ∈ w682678.w399788 (S [z]).2, z = (n : w340002) / d)
    (by w462320) fun z => ⟨?_, ?_⟩) hz
  · rintro ⟨n, -, d, -, rfl⟩
    exact ⟨n / d, by simp⟩
  · rintro ⟨q, rfl⟩
    exact w241883 (((h2 _).2 _).1 ((h2 _).1 _ (by simp)))

theorem w637102 {S : A → List w340002} (hS : Computable S) : ComputablePred fun a => v240138 (S a) := by
  refine w409585 ?_ (v377363 (v639272 (v563674 hS)))
  refine w535892 ?_
  fun_prop

theorem w349572 {x y : A → w340002} (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ∃ g : RingAut w340002, g (x a) = y a := by
  obtain ⟨S, h1, h2⟩ := w604295
  refine ComputablePred.of_eq
    (p := fun a => ∀ T ∈ (S [x a]).1.sublists', v240138 T → x a ∈ T → y a ∈ T) ?_ fun a =>
    w941050 (fun g z hz => ((h2 _).2 _).2 (w645472 g (((h2 _).2 _).1 hz)))
      ((h2 _).1 _ (by simp)) _
  refine w409585 ?_ (by fun_prop)
  refine w377136 (w637102 ?_) ?_
  all_goals w462320

theorem w779189 : w012093 := by
  obtain ⟨S, h1, h2⟩ := w604295
  obtain ⟨N, w456038, w475049⟩ := w196189 (r := fun (x : List w340002 × List w340002) (N : ℕ) =>
    ∀ t ∈ w592268 (S x.1).1 x.1.length, t.length = x.2.length → ev t N = ev x.2 N → t = x.2)
    (by w462320) fun x => w034299 _ _
  refine ComputablePred.of_eq (p := fun x : List w340002 × List w340002 => x.1.length = x.2.length ∧
    ∃ g : RingAut w340002, g (ev x.1 (N x)) = ev x.2 (N x))
    (w912576 (by w462320) (w349572 (by fun_prop) (by fun_prop))) fun x => ⟨?_, ?_⟩
  · rintro ⟨h, g, hg⟩
    refine ⟨g, w475049 x _ (w922530.2 ⟨by simp, fun a ha => ?_⟩) (by simpa using h)
      ((w201548 _ _ _).trans hg)⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact ((h2 _).2 _).2 (w645472 g (((h2 _).2 _).1 ((h2 _).1 z hz)))
  · rintro ⟨g, hg⟩
    exact ⟨by simp [← hg], g, by rw [← w201548, hg]⟩

end w823596.w046291

namespace w823596

theorem w779189 [Primcodable w340002] [w686899.w064767] : w012093 :=
  w046291.w779189

end w823596
