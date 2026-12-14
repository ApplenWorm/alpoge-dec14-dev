import P.M96740

noncomputable section

open Set Filter Topology Polynomial Equiv

namespace w439130.w705092.w823593
open _root_.w439130.w705092.Order

variable {d : ℕ}

private def w773577 (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

private theorem w199366 : Function.Injective w773577 := by
  intro z w h
  simp only [w773577, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private def w890659 (b : Fin d → ℂ) (i : Fin d) : ℂ := (v730958 b).roots.toList.getD i 0

private theorem w200262 (hR : w335791) (b : Fin d → ℂ) : (v730958 b).roots.toList.length = d := by
  obtain ⟨-, w795580, -⟩ := hR d b
  rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, w795580]

private theorem w729681 (hR : w335791) (b : Fin d → ℂ) :
    v730958 b = ∏ i, (X - C (w890659 b i)) := by
  obtain ⟨w295639, w795580, -⟩ := hR d b
  have hl := w200262 hR b
  have hcard : (v730958 b).roots.card = (v730958 b).natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
  calc v730958 b = ((v730958 b).roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq w295639 hcard).symm
    _ = (((v730958 b).roots.toList.map fun a => X - C a)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = ∏ i, (X - C (w890659 b i)) := by
        rw [← Fin.prod_univ_getElem]
        refine Fintype.prod_equiv (finCongr (by simp [hl])) _ _ fun i => ?_
        have hi : (i : ℕ) < (v730958 b).roots.toList.length := by simpa using i.2
        simp [w890659, List.getElem?_eq_getElem hi]

private theorem w535698 (hR : w335791) (b : v114827 d) : Function.Injective (w890659 b.1) := by
  intro i j h
  have hl := w200262 hR b.1
  have hn : ((v730958 b.1).roots.toList).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact nodup_roots b.2
  have hi : (i : ℕ) < (v730958 b.1).roots.toList.length := by rw [hl]; exact i.2
  have hj : (j : ℕ) < (v730958 b.1).roots.toList.length := by rw [hl]; exact j.2
  simp only [w890659, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at h
  exact Fin.ext (hn.getElem_inj_iff.mp h)

private def w117536 (b : v114827 d) (i : Fin d) : ℂ :=
  w890659 b.1 (Tuple.sort (fun j => w773577 (w890659 b.1 j)) i)

private theorem w877626 (hR : w335791) (b : v114827 d) : v730958 b.1 = ∏ i, (X - C (w117536 b i)) := by
  rw [w729681 hR b.1]
  exact (Equiv.prod_comp _ fun i => X - C (w890659 b.1 i)).symm

private theorem w761734 (hR : w335791) (b : v114827 d) :
    StrictMono fun i => toLex ((w117536 b i).re, (w117536 b i).im) := by
  have hm := Tuple.monotone_sort fun j => w773577 (w890659 b.1 j)
  exact hm.strictMono_of_injective
    (w199366.comp ((w535698 hR b).comp (Tuple.sort _).injective))

private theorem w638982 (hR : w335791) (b : v114827 d) : Function.Injective (w117536 b) :=
  (w535698 hR b).comp (Tuple.sort _).injective

private theorem w003499 (hR : w335791) (b : v114827 d) (a : Fin d → ℂ)
    (h : v730958 b.1 = ∏ i, (X - C (a i))) : ∃ σ : Perm (Fin d), ∀ i, w117536 b (σ i) = a i := by
  have key : ∀ c : Fin d → ℂ, (∏ i, (X - C (c i))).roots = Finset.univ.val.map c := by
    intro c
    rw [Finset.prod_eq_multiset_prod, show (fun i => X - C (c i)) = (fun a => X - C a) ∘ c from rfl,
      ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hroots : Finset.univ.val.map a = Finset.univ.val.map (w117536 b) := by
    rw [← key, ← key, ← h, ← w877626 hR b]
  have hmem : ∀ i, ∃ j, w117536 b j = a i := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    rw [hroots, Multiset.mem_map] at this
    obtain ⟨j, -, hj⟩ := this
    exact ⟨j, hj⟩
  choose τ hτ using hmem
  have hsurj : Function.Surjective τ := fun j => by
    have : w117536 b j ∈ Finset.univ.val.map a := by
      rw [hroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    exact ⟨i, w638982 hR b (by rw [hτ, hi])⟩
  exact ⟨Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, hτ⟩

open Classical in
private def w607769 (z : Fin d → ℂ) : ℝ :=
  if h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ then h.choose else 1

private theorem w399555 {z : Fin d → ℂ} (hz : Function.Injective z) :
    0 < w607769 z ∧ ∀ p r, p ≠ r → w607769 z ≤ ‖z p - z r‖ := by
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
    have w000881 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
      have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
      refine hδ.and ?_
      simp only [eventually_all]
      intro p r hpr
      have hpos : 0 < ‖z p - z r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hpr))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with δ hδ using hδ.le
    exact w000881.exists
  simp only [w607769, h, ↓reduceDIte]
  exact h.choose_spec

private def w658221 (z z' : Fin d → ℂ) (ε : ℝ) (σ : Perm (Fin d)) : Prop := ∀ p, ‖z' (σ p) - z p‖ < ε

private theorem w805697 {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ τ : Perm (Fin d)}
    (hσ : w658221 z z' (w607769 z / 3) σ) (hτ : w658221 z z' (w607769 z / 3) τ) : σ = τ := by
  ext p
  by_contra w713276
  set r := σ.symm (τ p)
  have hr : σ r = τ p := σ.apply_symm_apply _
  have hrp : p ≠ r := fun h => w713276 (by rw [← hr, ← h])
  obtain ⟨hpos, hle⟩ := w399555 hz
  have h₁ := hσ r
  have h₂ := hτ p
  rw [hr] at h₁
  have := hle p r hrp
  have h₃ : ‖z p - z r‖ ≤ ‖z' (τ p) - z r‖ + ‖z' (τ p) - z p‖ := by
    calc ‖z p - z r‖ = ‖(z' (τ p) - z r) - (z' (τ p) - z p)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

open Classical in
private def w145847 (z z' : Fin d → ℂ) : Perm (Fin d) :=
  if h : ∃ σ, w658221 z z' (w607769 z / 3) σ then h.choose else 1

private theorem w671190 {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ : Perm (Fin d)}
    (hσ : w658221 z z' (w607769 z / 3) σ) : w145847 z z' = σ := by
  have h : ∃ σ, w658221 z z' (w607769 z / 3) σ := ⟨σ, hσ⟩
  simp only [w145847, h, ↓reduceDIte]
  exact w805697 hz h.choose_spec hσ

private theorem w205327 (hR : w335791) (b : v114827 d) (p : Fin d) :
    Tendsto (fun b' => w117536 b' (w145847 (w117536 b) (w117536 b') p)) (𝓝 b) (𝓝 (w117536 b p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hpos, -⟩ := w399555 (w638982 hR b)
  have hδ : 0 < min ε (w607769 (w117536 b) / 3) := lt_min hε (by linarith)
  have w000881 := ((hR d b.1).2.2.2.2 (w117536 b) (w877626 hR b) _ hδ)
  filter_upwards [(continuous_subtype_val.tendsto b).eventually w000881] with b' ⟨a, ha, hna⟩
  obtain ⟨σ, hσ⟩ := w003499 hR b' a ha
  have w337904 : ∀ q, ‖w117536 b' (σ q) - w117536 b q‖ < min ε (w607769 (w117536 b) / 3) := fun q => by
    rw [hσ]
    exact lt_of_le_of_lt (norm_le_pi_norm (a - w117536 b) q) hna
  have hm : w145847 (w117536 b) (w117536 b') = σ :=
    w671190 (w638982 hR b) fun q => (w337904 q).trans_le (min_le_right _ _)
  rw [hm, dist_eq_norm]
  exact (w337904 p).trans_le (min_le_left _ _)

private def w746031 (z w : Fin d → ℂ) : Prop :=
  ∀ p q, ((z p).re < (z q).re → (w p).re < (w q).re) ∧ ((z p).im < (z q).im → (w p).im < (w q).im)

private theorem w129312 (hR : w335791) (b : v114827 d) :
    ∀ᶠ b' in 𝓝 b, w746031 (w117536 b) fun p => w117536 b' (w145847 (w117536 b) (w117536 b') p) := by
  have ht := w205327 hR b
  have w795422 : ∀ p, Tendsto (fun b' => (w117536 b' (w145847 (w117536 b) (w117536 b') p)).re) (𝓝 b)
      (𝓝 (w117536 b p).re) := fun p => (Complex.continuous_re.tendsto _).comp (ht p)
  have w588651 : ∀ p, Tendsto (fun b' => (w117536 b' (w145847 (w117536 b) (w117536 b') p)).im) (𝓝 b)
      (𝓝 (w117536 b p).im) := fun p => (Complex.continuous_im.tendsto _).comp (ht p)
  unfold w746031
  simp only [eventually_all]
  intro p q
  refine Eventually.and ?_ ?_
  · by_cases h : (w117536 b p).re < (w117536 b q).re
    · filter_upwards [(w795422 p).eventually_lt (w795422 q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (w117536 b p).im < (w117536 b q).im
    · filter_upwards [(w588651 p).eventually_lt (w588651 q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem w876721 (hR : w335791) (b : v114827 d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b' in 𝓝 b, w658221 (w117536 b) (w117536 b') ε (w145847 (w117536 b) (w117536 b')) := by
  unfold w658221
  simp only [eventually_all]
  intro p
  have := (Metric.tendsto_nhds.mp (w205327 hR b p)) ε hε
  simpa only [dist_eq_norm] using this

private theorem w090249 (hR : w335791) {b b' b'' : v114827 d}
    (h₁ : w746031 (w117536 b) fun p => w117536 b' (w145847 (w117536 b) (w117536 b') p))
    (h₂ : w746031 (w117536 b') fun p => w117536 b'' (w145847 (w117536 b') (w117536 b'') p)) :
    w557707 (w145847 (w117536 b) (w117536 b')) (w145847 (w117536 b') (w117536 b'')) := by
  intro p q hpq hqp
  have key : ∀ (c : v114827 d) (i j : Fin d), i < j ↔
      (w117536 c i).re < (w117536 c j).re ∨ (w117536 c i).re = (w117536 c j).re ∧ (w117536 c i).im < (w117536 c j).im :=
    fun c i j => ((w761734 hR c).lt_iff_lt).symm.trans Prod.Lex.toLex_lt_toLex
  rw [key b] at hpq
  rw [key b'] at hqp
  rw [key b'']
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ p q).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have := (h₁ p q).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ _ _).1 h')
    · linarith

private theorem w987832 {lift : Perm (Fin d) → MulAut (Order.v895175 d)}
    (hmul : ∀ π π', w557707 π π' → lift (π' * π) = lift π' * lift π) : lift 1 = 1 := by
  have h := hmul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

theorem w354965 : w114426 := by
  intro hL hR d
  obtain ⟨lift, hlift, hmul, w005232⟩ := hL d
  refine ⟨⟨w117536, fun b b' => w145847 (w117536 b) (w117536 b'),
    fun b b' => lift (w145847 (w117536 b) (w117536 b')), w877626 hR, w761734 hR,
    w205327 hR, ⟨fun b => ?_, fun b => ?_⟩, fun b b' => hlift _, fun b b' P hP => w005232 _ P hP⟩⟩
  · have h1 : w145847 (w117536 b) (w117536 b) = 1 :=
      w671190 (w638982 hR b) fun p => by simpa using (w399555 (w638982 hR b)).1
    simp only [h1, w987832 hmul]
  · have hε : 0 < w607769 (w117536 b) / 6 := by linarith [(w399555 (w638982 hR b)).1]
    filter_upwards [w876721 hR b hε, w129312     hR b] with b' m₁ k₁
    filter_upwards [w876721 hR b' hε,            w129312 hR b'] with b'' m₂ k₂
    have hm : w145847 (w117536 b) (w117536 b'')  =
        w145847 (w117536 b') (w117536 b'') * w145847 (w117536 b) (w117536 b') := by
      refine w671190 (w638982 hR b)              fun p => ?_
      have e₁ := m₁ p
      have e₂ := m₂ (w145847 (w117536 b) (w117536 b') p)
      have := norm_sub_le_of_le e₂.le e₁.le
      simp only [Perm.mul_apply]
      calc _ = ‖(w117536 b'' (w145847 (w117536   b') (w117536 b'') (w145847 (w117536 b) (w117536 b') p)) -
              w117536 b' (w145847 (w117536 b)    (w117536 b') p)) +
            (w117536 b' (w145847 (w117536 b) (w117536 b') p) - w117536 b p)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < w607769 (w117536 b) / 6 + w607769 (w117536 b) / 6 := add_lt_add e₂ e₁
        _ = _ := by ring
    simp only [hm, hmul _ _ (w090249 hR k₁       k₂)]

end w439130.w705092.w823593
