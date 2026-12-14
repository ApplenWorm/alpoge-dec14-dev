module

public import P.M74226

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace w357961.w080701.Top
variable {p : ℕ} [Fact p.Prime]

abbrev w467740 (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (v954643 p)
abbrev v532100 (d : v954643 p) : w467740 p := span (ZMod p) {d}
abbrev v724479 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : w467740 p := Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : w467740 p := v724479 p (Finset.range n)

theorem w857471 {s : Finset ℕ} {v : v954643 p} : v ∈ v724479 p s ↔ ∀ i ∉ s, v i = 0 := by
  simp [Finsupp.mem_supported']
theorem w799990 {n : ℕ} {v : v954643 p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [w857471]
theorem w431021 (i : ℕ) (v : v954643 p) : w864331 p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (v724479 p s) := by
  rw [v724479, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem w871330 : v724479 p ∅ = ⊥ := by simp [v724479]
theorem w586309 (i : ℕ) (s : Finset ℕ) : v724479 p (insert i s) = v532100 (e p i) ⊔ v724479 p s := by
  rw [v724479, v724479, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Finset.coe_insert,
    Set.image_insert_eq, span_insert]
  rfl
theorem w272597 {i : ℕ} {s : Finset ℕ} : e p i ∈ v724479 p s ↔ i ∈ s := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => w857471.2 fun j hj => ?_⟩
  · simpa [e] using w857471.1 h i hi
  · exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hj).symm
theorem w748433 (s : Finset ℕ) (i : ℕ) : v724479 p s ⊓ LinearMap.ker (w864331 p i) = v724479 p (s.erase i) := by
  ext v
  simp only [mem_inf, w857471, LinearMap.mem_ker, w431021, Finset.mem_erase]
  grind

theorem w330260 (v : v954643 p) : ∀ᶠ n in atTop, v ∈ A p n := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine w799990.2 fun i hi => by_contra fun h => ?_
  exact (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)).not_gt (hn.trans_le hi)
theorem w780546 (B : w467740 p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  filter_upwards [(eventually_all_finset s).2 fun v _ => w330260 v] with n hn using span_le.2 hn

theorem w452498 {B : w467740 p} [FiniteDimensional (ZMod p) B] {d : v954643 p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(v532100 d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have sum := finrank_sup_add_finrank_inf_eq (v532100 d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot,
    finrank_span_singleton fun h : d = 0 => hd (h ▸ B.zero_mem)] at sum
  exact_mod_cast sum.trans (add_comm _ _)
theorem w337716 {B : w467740 p} {d : v954643 p} {φ : w042895 p} (hd : d ∈ B) (h : φ d ≠ 0) :
    v532100 d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v w573381 => ?_
  refine mem_sup.2 ⟨(φ v / φ d) • d, smul_mem _ _ (mem_span_singleton_self d), v - (φ v / φ d) • d,
    ⟨sub_mem w573381 (smul_mem _ _ hd), ?_⟩, add_sub_cancel _ _⟩
  simp [h]
theorem w908452 {B : w467740 p} [FiniteDimensional (ZMod p) B] {d : v954643 p} {φ : w042895 p} (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  rw [← w452498 (d := d) fun h' => h (mem_inf.1 h').2, w337716 hd h]
theorem w921504 {C : w467740 p} {u v : v954643 p} (hu : u ∉ C) (w573381 : v ∉ v532100 u ⊔ C) : u ∉ v532100 v ⊔ C := by
  intro h
  obtain ⟨_, hw, c, hc, e⟩ := mem_sup.1 h
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  obtain rfl | hr := eq_or_ne r 0
  · exact hu (by simpa [← e] using hc)
  · refine w573381 (((v532100 u ⊔ C).smul_mem_iff hr).1 ?_)
    rw [eq_sub_of_add_eq e]
    exact sub_mem (mem_sup_left (mem_span_singleton_self u)) (mem_sup_right hc)
theorem w123433 {P : w467740 p → Prop} {C B : w467740 p} [FiniteDimensional (ZMod p) B] (le : C ≤ B) (base : P C)
    (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (v532100 d ⊔ D)) : P B := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  have all : ∀ t : Finset (v954643 p), (t : Set (v954643 p)) ⊆ B → P (span (ZMod p) t ⊔ C) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using base
    | insert d t _ ih =>
      intro sub
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.coe_insert, span_insert, sup_assoc]
      by_cases hd : d ∈ span (ZMod p) (t : Set (v954643 p)) ⊔ C
      · rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hd)]
        exact ih sub.2
      · exact step _ d (sup_le (span_le.2 sub.2) le) sub.1 hd (ih sub.2)
  simpa only [hs, sup_eq_left.2 le] using all s (hs ▸ subset_span)

theorem w261796 {B : w467740 p} [FiniteDimensional (ZMod p) B] {d : v954643 p} (hd : d ∉ B) :
    ∃ φ : w042895 p, w736061 p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem hd inferInstance
  obtain ⟨n, hB, hn⟩ := ((w780546 B).and (w330260 d)).exists
  let φ : w042895 p := (ψ d)⁻¹ • ψ ∘ₗ (A p n).subtype ∘ₗ Finsupp.restrictDom _ _ (Finset.range n : Set ℕ)
  have on : ∀ v ∈ A p n, φ v = (ψ d)⁻¹ * ψ v := fun v w573381 => by
    have : Finsupp.restrictDom (ZMod p) (ZMod p) (Finset.range n : Set ℕ) v = ⟨v, w573381⟩ :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := ZMod p) (Finset.range n : Set ℕ)) ⟨v, w573381⟩
    simp [φ, this]
  have one : φ d = 1 := by rw [on d hn, inv_mul_cancel₀ h₁]
  refine ⟨φ, ⟨fun h => by simp [h] at one, ?_⟩, one, fun v w573381 => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    simp [φ, e, Finsupp.restrictDom_apply, Finsupp.filter_single_of_neg, hm]
  · rw [on v (hB w573381), show ψ v = 0 from (mem_bot _).1 (h₂ ▸ mem_map_of_mem w573381), mul_zero]
theorem w084357 {B : w467740 p} [FiniteDimensional (ZMod p) B] {d : v954643 p} (hd : d ∉ B) : ∃ g : w921064 p,
    g.1 (e p 0) = d ∧ ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (w825630 p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := w261796 hd
  obtain ⟨g, hg⟩ := w921064.w911203 ![d] ![φ] (by simpa using hφ) (by simpa using h₁)
  refine ⟨g, (hg 0).1, ?_⟩
  filter_upwards [w780546 (B.map (g⁻¹).1.toLinearMap)] with n hn v w573381
  have w278090 : v n = 0 := w799990.1 (hn w573381) n le_rfl
  have w305471 : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := w573381
    exact (LinearMap.congr_fun (hg 0).2 w).trans (h₂ w hw)
  ext i
  change v ((Equiv.swap 0 n).symm i) = v i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all
theorem w149267 {u v : v954643 p} (w573381 : v ≠ 0) (hu : u ∉ v532100 v) :
    ∃ g : w921064 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  have ind : LinearIndependent (ZMod p) ![u, v] :=
    LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' w573381).2 fun r h => hu (mem_span_singleton.2 ⟨r, h⟩))
  obtain ⟨φ, hφ, h⟩ := w871280 _ ind
  obtain ⟨g, hg⟩ := w921064.w911203 _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩

def w006465 (B : w467740 p) : Subgroup (w921064 p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem w653857 (g : w921064 p) : ∀ᶠ n in atTop, g ∈ w006465 (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (w921064.w343512 g)
  filter_upwards [eventually_ge_atTop N] with n hn v
  refine w799990.trans (.trans (forall₂_congr fun i hi => ?_) w799990.symm)
  have := LinearMap.congr_fun (hN i (hn.trans hi)) (g.1 v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, w431021] at this
  rw [this]
theorem w009663 {B : w467740 p} {g : w921064 p} (hg : g ∈ w006465 B) (φ : w042895 p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (w246182 g φ) := by
  ext v
  obtain ⟨v, rfl⟩ := g.1.surjective v
  simp [hg v]
theorem w613062 {B : w467740 p} {g : w921064 p} (hg : g ∈ w006465 B) : B.map g.1.toLinearMap = B := by
  simpa using w009663 hg 0

end w357961.w080701.Top
