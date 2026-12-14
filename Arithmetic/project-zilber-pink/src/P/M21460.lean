module

public import P.M74226

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace w357961.w080701.Top
variable {p : ℕ} [Fact p.Prime]

abbrev w467740 (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (v954643 p)
abbrev v532100 (d : v954643 p) : w467740 p := span (ZMod p) {d}
abbrev v724479 (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : w467740 p :=
  Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : w467740 p := v724479 p (Finset.range n)

theorem w857471 {s : Finset ℕ} {v : v954643 p} : v ∈ v724479 p s ↔ ∀ i ∉ s, v i = 0 :=
  Finsupp.mem_supported' _ _
theorem w799990 {n : ℕ} {v : v954643 p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [w857471]
theorem w431021 (i : ℕ) (v : v954643 p) : w864331 p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (v724479 p s) := by
  rw [v724479, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem w871330 : v724479 p ∅ = ⊥ := by rw [v724479, Finset.coe_empty, Finsupp.supported_empty]
theorem w586309 (i : ℕ) (s : Finset ℕ) :
    v724479 p (insert i s) = v532100 (e p i) ⊔ v724479 p s := by
  rw [v724479, v724479, Finset.coe_insert, Set.insert_eq, Finsupp.supported_union]
  congr 1
  rw [Finsupp.supported_eq_span_single, Set.image_singleton]
  rfl
theorem w272597 {i : ℕ} {s : Finset ℕ} : e p i ∈ v724479 p s ↔ i ∈ s := by
  simp [w857471, e, Finsupp.single_apply]; grind
theorem w748433 (s : Finset ℕ) (i : ℕ) :
    v724479 p s ⊓ LinearMap.ker (w864331 p i) = v724479 p (s.erase i) := by
  ext v; simp [w857471, w431021]; grind
theorem w330260 (v : v954643 p) : ∀ᶠ n in atTop, v ∈ A p n :=
  ((eventually_all_finset v.support).2 fun i _ => eventually_gt_atTop i).mono fun _ hn =>
    w799990.2 fun i hi => by_contra fun h => (hn i (Finsupp.mem_support_iff.2 h)).not_ge hi
theorem w780546 (B : w467740 p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional (ZMod p) B›
  filter_upwards [(eventually_all_finset S).2 fun v _ => w330260 v] with n hn
  exact hS ▸ span_le.2 fun v w573381 => hn v w573381

theorem w452498 {B : w467740 p} [FiniteDimensional (ZMod p) B] {d : v954643 p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(v532100 d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have h0 : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
  have := Submodule.finrank_sup_add_finrank_inf_eq (v532100 d) B
  rw [disjoint_iff.1 ((disjoint_span_singleton' h0).2 hd).symm, finrank_bot,
    finrank_span_singleton h0] at this
  norm_cast; omega
theorem w337716 {B : w467740 p} {d : v954643 p} {φ : w042895 p} (hd : d ∈ B) (h : φ d ≠ 0) :
    v532100 d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v w573381 => ?_
  have hw : v - (φ v / φ d) • d ∈ B ⊓ LinearMap.ker φ :=
    mem_inf.2 ⟨B.sub_mem w573381 (B.smul_mem _ hd), by simp [div_mul_cancel₀ _ h]⟩
  simpa using add_mem (mem_sup_left (smul_mem _ (φ v / φ d) (mem_span_singleton_self d)))
    (mem_sup_right hw)
theorem w908452 {B : w467740 p} [FiniteDimensional (ZMod p) B] {d : v954643 p} {φ : w042895 p}
    (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  have := w452498 (B := B ⊓ LinearMap.ker φ) (d := d) fun h' => h (mem_inf.1 h').2
  rwa [w337716 hd h] at this
theorem w921504 {C : w467740 p} {u v : v954643 p} (hu : u ∉ C) (w573381 : v ∉ v532100 u ⊔ C) :
    u ∉ v532100 v ⊔ C := fun h => w573381 <| by
  have key (w : v954643 p) : v532100 w ⊔ C = span (ZMod p) (insert w (C : Set (v954643 p))) := by
    rw [span_insert, span_eq]
  rw [key] at h ⊢
  exact mem_span_insert_exchange h (by rwa [span_eq])
theorem w123433 {P : w467740 p → Prop} {C B : w467740 p} [FiniteDimensional (ZMod p) B] (le : C ≤ B)
    (base : P C) (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (v532100 d ⊔ D)) : P B := by
  suffices H : ∀ n D, D ≤ B → P D → finrank (ZMod p) B - finrank (ZMod p) D = n → P B from
    H _ C le base rfl
  intro n
  induction n with
  | zero => exact fun D hD hP hn => eq_of_le_of_finrank_le hD (by omega) ▸ hP
  | succ n ih =>
    intro D hD hP hn
    have := finiteDimensional_of_le hD
    obtain ⟨d, w600512, w811978⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hD fun h => by subst h; omega)
    have hle := sup_le ((span_singleton_le_iff_mem _ _).2 w600512) hD
    have h2 := w452498 w811978
    norm_cast at h2
    have h3 : finrank (ZMod p) ↥(v532100 d ⊔ D) ≤ finrank (ZMod p) B := finrank_mono hle
    exact ih _ hle (step D d hD w600512 w811978 hP) (by rw [h2] at h3 ⊢; omega)

theorem w261796 {B : w467740 p} [FiniteDimensional (ZMod p) B] {d : v954643 p} (hd : d ∉ B) :
    ∃ φ : w042895 p, w736061 p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  let b := Module.finBasis (ZMod p) B
  have w477261 : span (ZMod p) (Set.range fun i => (b i : v954643 p)) = B := by
    have := congrArg (Submodule.map B.subtype) b.span_eq
    rwa [map_span, ← Set.range_comp, Submodule.map_top, range_subtype] at this
  have hw : LinearIndependent (ZMod p) (Fin.cons d fun i => (b i : v954643 p) :
      Fin (finrank (ZMod p) B + 1) → v954643 p) :=
    linearIndependent_finCons.2 ⟨b.linearIndependent.map' B.subtype B.ker_subtype, by rwa [w477261]⟩
  obtain ⟨φ, hφ, h⟩ := w871280 _ hw
  have hB : span (ZMod p) (Set.range fun i => (b i : v954643 p)) ≤ LinearMap.ker (φ 0) :=
    span_le.2 <| by rintro _ ⟨i, rfl⟩; simpa [(Fin.succ_ne_zero i).symm] using h 0 i.succ
  exact ⟨φ 0, hφ 0, by simpa using h 0 0, fun v w573381 => hB (by rwa [w477261])⟩
theorem w084357 {B : w467740 p} [FiniteDimensional (ZMod p) B] {d : v954643 p} (hd : d ∉ B) :
    ∃ g : w921064 p, g.1 (e p 0) = d ∧
      ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (w825630 p 0 n).1 v = v := by
  obtain ⟨φ, hφ, w366310, w540535⟩ := w261796 hd
  obtain ⟨g, hg⟩ := w921064.w911203 ![d] ![φ] (by simpa using hφ) (by simpa using w366310)
  simp at hg
  refine ⟨g, hg.1, ?_⟩
  filter_upwards [w780546 (B.map (g⁻¹).1.toLinearMap)] with n hn v w573381
  have w961853 : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 w573381
    exact (hg.2 ▸ w540535 w hw : w246182 g (w864331 p 0) w = 0)
  have w865778 : v n = 0 := w799990.1 (hn w573381) n le_rfl
  ext j; simp [w825630, w348493, Equiv.swap_apply_def]; grind
theorem w149267 {u v : v954643 p} (w573381 : v ≠ 0) (hu : u ∉ v532100 v) :
    ∃ g : w921064 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  obtain ⟨φ, hφ, w637352⟩ := w871280 ![u, v] <| linearIndependent_fin2.2 ⟨by simpa using w573381,
    fun a h => hu (by simp at h; exact h ▸ smul_mem _ a (mem_span_singleton_self v))⟩
  obtain ⟨g, hg⟩ := w921064.w911203 _ φ hφ w637352
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1⟩

def w006465 (B : w467740 p) : Subgroup (w921064 p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
private theorem w423160 (g : w921064 p) :
    ∀ᶠ n in atTop, A p n ≤ (A p n).comap g.1.toLinearMap := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, g.1 (e p n) = e p n from g.2)
  filter_upwards [w780546 ((A p N).map g.1.toLinearMap)] with n hn
  conv_lhs => rw [A, v724479, Finsupp.supported_eq_span_single]
  refine span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  show g.1 (e p i) ∈ A p n
  rcases lt_or_ge i N with w999028 | w999028
  · exact hn (mem_map_of_mem (w272597.2 (Finset.mem_range.2 w999028)))
  · rw [hN i w999028]; exact w272597.2 hi
theorem w653857 (g : w921064 p) : ∀ᶠ n in atTop, g ∈ w006465 (A p n) := by
  filter_upwards [w423160 g, w423160 g⁻¹] with n h₁ h₂
  exact fun v => ⟨fun w573381 => g.1.symm_apply_apply v ▸ h₂ w573381, fun w573381 => h₁ w573381⟩
theorem w613062 {B : w467740 p} {g : w921064 p} (hg : g ∈ w006465 B) : B.map g.1.toLinearMap = B :=
  le_antisymm (map_le_iff_le_comap.2 fun v => (hg v).2) fun v w573381 =>
    mem_map.2 ⟨g.1.symm v, (hg _).1 (by simpa using w573381), by simp⟩
theorem w009663 {B : w467740 p} {g : w921064 p} (hg : g ∈ w006465 B) (φ : w042895 p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (w246182 g φ) := by
  rw [map_inf _ g.1.injective, w613062 hg, map_equiv_eq_comap_symm, w246182, LinearMap.ker_comp]

end w357961.w080701.Top
