import P.M76444

noncomputable section

namespace w439130.w893729.v425721

open Filter

namespace w339022

variable {K : Type} [Field K] {A : Subfield K}

theorem w175640 {f g : v359570 K → ℝ} (hf : w540363 A f) (hfg : ∀ᶠ τ in gen K, f τ = g τ) : w540363 A g := by
  obtain ⟨S, T, hSA, w146135, hS, hT, hf⟩ := hf
  refine ⟨S, T, hSA, w146135, hS, hT, ?_⟩
  filter_upwards [hf, hfg] with τ h1 h2
  rw [← h2, h1]

theorem w506879 : w540363 A fun _ => 0 :=
  ⟨{1}, {1}, by simp, by simp, ⟨1, by simp, one_ne_zero⟩,
    ⟨1, by simp, one_ne_zero⟩, Eventually.of_forall fun τ => by simp⟩

theorem w164860 (hS : w628161) {f : v359570 K → ℝ} (hf : v174850 A f) : w540363 A fun τ => Real.log (f τ) := by
  obtain ⟨S, T, hSA, w146135, ⟨t, ht, w846707⟩, hf⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · refine ⟨S, T, hSA, w146135, hs, ⟨t, ht, w846707⟩, ?_⟩
    filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
    rw [h3, Real.log_div (h1.2.mpr hs).ne' (h2.2.mpr ⟨t, ht, w846707⟩).ne']
  · refine w175640 w506879 ?_
    filter_upwards [(hS K S T).2, hf] with τ h1 h2
    have h0 : τ.v479243 S = 0 := le_antisymm (not_lt.mp fun h => hs (h1.2.mp h)) ((hS K S T).1 τ).1
    rw [h2, h0, zero_div, Real.log_zero]

theorem w946759 (hS : w628161) {f : v359570 K → ℝ} (hf : w540363 A f) :
    ∃ g, v174850 A g ∧ ∀ᶠ τ in gen K, 0 < g τ ∧ f τ = Real.log (g τ) := by
  obtain ⟨S, T, hSA, w146135, ⟨s, hs, hs0⟩, ⟨t, ht, w846707⟩, hf⟩ := hf
  refine ⟨fun τ => τ.v479243 S / τ.v479243 T, ⟨S, T, hSA, w146135, ⟨t, ht, w846707⟩, Eventually.of_forall fun _ => rfl⟩, ?_⟩
  filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
  have p1 : 0 < τ.v479243 S := h1.2.mpr ⟨s, hs, hs0⟩
  have p2 : 0 < τ.v479243 T := h2.2.mpr ⟨t, ht, w846707⟩
  exact ⟨div_pos p1 p2, by rw [h3, Real.log_div p1.ne' p2.ne']⟩

theorem w797403 (hS : w628161) {f g : v359570 K → ℝ} (hg : v174850 A g)
    (h : ∀ᶠ τ in gen K, f τ = Real.log (g τ)) : w540363 A f :=
  w175640 (w164860 hS hg) (h.mono fun _ h => h.symm)

theorem w184246 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem w112627 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem w266733 {ι : Type} [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (⨅ i, x i) = ⨅ i, Real.log (x i) := by
  cases isEmpty_or_nonempty ι
  · simp
  · obtain ⟨i, hi⟩ := Finite.exists_min x
    have e1 : ⨅ j, x j = x i := le_antisymm (ciInf_le (Set.finite_range x).bddBelow i) (le_ciInf hi)
    have e2 : ⨅ j, Real.log (x j) = Real.log (x i) :=
      le_antisymm (ciInf_le (Set.finite_range _).bddBelow i)
        (le_ciInf fun j => Real.log_le_log (hx i) (hi j))
    rw [e1, e2]

theorem w511707 (hS : w628161) (hM : w264690 A) {f : v359570 K → ℝ} (hf : w540363 A f) (n : ℕ) :
    w540363 A fun τ => (n : ℝ) * f τ := by
  obtain ⟨g, hg, hgf⟩ := w946759 hS hf
  refine w797403 hS (hM.pow g n hg) ?_
  filter_upwards [hgf] with τ h
  rw [h.2, Real.log_pow]

end w339022

open w339022 in
theorem w804528 : w495903 := by
  intro hS hM K _ A
  have hM := hM K A
  have neg : ∀ f, w540363 A f → w540363 A fun τ => -f τ := fun f hf => by
    obtain ⟨g, hg, hgf⟩ := w946759 hS hf
    refine w797403 hS (hM.inv g hg) ?_
    filter_upwards [hgf] with τ h
    rw [h.2, Real.log_inv]
  refine ⟨fun f g hf hfg => w175640 hf hfg, fun f hf => w164860 hS hf, w506879, ?_, neg, ?_, ?_, ?_, ?_⟩
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := w946759 hS hf
    obtain ⟨g', hg', w871071⟩ := w946759 hS hf'
    refine w797403 hS (hM.mul g g' hg hg') ?_
    filter_upwards [hgf, w871071] with τ h h'
    rw [h.2, h'.2, Real.log_mul h.1.ne' h'.1.ne']
  · intro f n hf
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact w175640 (w511707 hS hM hf m) (Eventually.of_forall fun τ => by push_cast; rfl)
    · exact w175640 (neg _ (w511707 hS hM hf m)) (Eventually.of_forall fun τ => by push_cast; ring)
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := w946759 hS hf
    obtain ⟨g', hg', w871071⟩ := w946759 hS hf'
    refine w797403 hS (hM.max g g' hg hg') ?_
    filter_upwards [hgf, w871071] with τ h h'
    rw [h.2, h'.2, w184246 h.1 h'.1]
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := w946759 hS hf
    obtain ⟨g', hg', w871071⟩ := w946759 hS hf'
    refine w797403 hS (hM.min g g' hg hg') ?_
    filter_upwards [hgf, w871071] with τ h h'
    rw [h.2, h'.2, w112627 h.1 h'.1]
  · intro ι _ f hf
    choose g hg hgf using fun i => w946759 hS (hf i)
    refine w797403 hS (hM.inf ι g hg) ?_
    filter_upwards [eventually_all.mpr hgf] with τ h
    rw [w266733 fun i => (h i).1]
    exact iInf_congr fun i => (h i).2

end w439130.w893729.v425721
