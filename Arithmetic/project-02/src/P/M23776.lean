import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w823593.w303579
open _root_.w439130.w705092.Order _root_.w439130.w705092.v256363 Complex

variable {k d : ℕ}

private theorem w559691 {a : ℕ → ℝ} (ha : StrictMono a) {m n : ℕ} {x : ℝ}
    (hm : x ∈ Ioo (a m) (a (m + 1))) (hn : x ∈ Ioo (a n) (a (n + 1))) : m = n := by
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with h | h
  · have : a (m + 1) ≤ a n := ha.monotone (by omega)
    linarith [hm.2, hn.1]
  · have : a (n + 1) ≤ a m := ha.monotone (by omega)
    linarith [hm.1, hn.2]

private theorem w904982 {n : ℕ} {p : ℂ[X]} (w295639 : p.Monic) (w795580 : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  have hcard : p.roots.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, w795580]
  refine ⟨fun i => p.roots.toList[(i : ℕ)]'(by rw [hcard]; exact i.2), ?_⟩
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq w295639
    IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_getElem]
  rw [← Fin.prod_congr' _ (by simp [hcard] : n = _)]
  simp [List.getElem_map]

private theorem w911775 {n : ℕ} {y : Fin n → ℂ} {z : ℂ}
    (hz : (∏ i, (X - C (y i))).IsRoot z) : ∃ j, z = y j := by
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  exact ⟨j, by simpa [sub_eq_zero] using hj⟩

theorem w812823 (w130481 : w335791) (Q : w032377 k (d + 2)) (u : ℂ → w209440 k (d + 2)) (L : ℕ)
    (a : ℕ → ℝ) (β : ℕ → ℂ) (t : ℕ) (hu : ContinuousAt u 0) (w469651 : v916798 (u 0) L a β) (h' : ℝ)
    (hh' : (β t).im < h') :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : w767388 k (d + 2)) col, w.1 = u s → w291932 Q.R w L a col →
      Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t} := by
  have ha := w469651.1
  obtain ⟨w295639, w795580, -, -, w752278⟩ := w130481 (d + 2) (u 0).2
  obtain ⟨y, hy⟩ := w904982 w295639 w795580
  have w432456 : ∀ j, (v730958 (u 0).2).IsRoot (y j) := by
    intro j
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  choose T w762939 hyT using fun j => w469651.2.2 (y j) (Or.inr (w432456 j))
  set U : Fin (d + 2) → Set ℂ := fun j =>
    {z | z.re ∈ Ioo (a (T j)) (a (T j + 1)) ∧ z.im < (y j).im + (h' - (β t).im)} with hU
  have hUo : ∀ j, IsOpen (U j) := fun j =>
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im continuous_const)
  have hyU : ∀ j, y j ∈ U j := by
    intro j
    refine ⟨?_, by linarith⟩
    rw [hyT j]
    exact w469651.2.1 (T j) (w762939 j)
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ball (y j) δ ⊆ U j := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨w879163, w037255, hsub⟩ := Metric.isOpen_iff.mp (hUo j) (y j) (hyU j)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds w037255)] with δ hδ
    exact (ball_subset_ball (le_of_lt hδ)).trans hsub
  obtain ⟨δ, w919999, w082940⟩ := (hδ.and self_mem_nhdsWithin).exists
  have hsnd : Tendsto (fun s => (u s).2) (𝓝 0) (𝓝 (u 0).2) := (continuous_snd.tendsto _).comp hu
  filter_upwards [hsnd.eventually (w752278 y hy δ w082940)] with s hs
  obtain ⟨y', hy', hyy'⟩ := hs
  intro w col hw hcol
  ext i
  simp only [v352400.at, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
  have w186429 := (hcol.2 i).2
  constructor
  · rintro ⟨w795422, -⟩
    exact w559691 ha w186429 w795422
  · intro hci
    rw [hci] at w186429
    refine ⟨w186429, ?_⟩
    have hz : (∏ j, (X - C (y' j))).IsRoot (Q.R.y w.v717013 i) := by
      rw [← hy']
      have hp := Q.R.prod w.v717013
      have h1 : (w.v717013).1 = (u s).2 := by simp [w767388.v717013, hw]
      rw [h1] at hp
      rw [hp, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨j, hj⟩ := w911775 hz
    have w328980 : Q.R.y w.v717013 i ∈ U j := by
      refine w919999 j ?_
      rw [hj, mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_pi_norm (y' - y) j) hyy'
    have w022437 : T j = t := w559691 ha w328980.1 w186429
    have w931535 : y j = β t := by rw [hyT j, w022437]
    have := w328980.2
    rw [w931535] at this
    linarith

end w439130.w705092.w823593.w303579
