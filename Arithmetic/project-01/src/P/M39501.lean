import P.M21129
set_option autoImplicit false

namespace w675311.w776185
open Filter Topology Metric Set

theorem w396191 : w869441 := by
  intro X B _ _ M R s hc hu h
  choose! A hA hA' using fun x hx => (h x hx).1
  obtain ⟨t, w684822, w511153⟩ := hc.elim_nhds_subcover (fun x => interior (A x)) fun x hx => interior_mem_nhds.2 (hA x hx)
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric hc (c := fun i : t => interior (A i)) (fun _ => isOpen_interior)
    fun x a => (mem_iUnion₂.1 (w511153 a)).elim fun i q => mem_iUnion.2 ⟨⟨i, q.1⟩, q.2⟩
  have w485701 : 0 < δ / 4 := by positivity
  choose! A' hB hB' using fun x hx => (h x hx).2 (ball x (δ / 4)) (ball_mem_nhds x w485701)
  obtain ⟨t', ts', cov'⟩ := hc.elim_nhds_subcover (fun x => interior (A' x) ∩ ball x (δ / 4)) fun x hx =>
    inter_mem (interior_mem_nhds.2 (hB x hx)) (ball_mem_nhds x w485701)
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [(eventually_all_finset t).2 fun x hx => hA' x (w684822 x hx),
    (eventually_all_finset t').2 fun x hx => hB' x (ts' x hx),
    hu _ (isOpen_biUnion fun _ _ => isOpen_interior.inter isOpen_ball) cov'] with τ h1 h2 h3
  have key : ∀ x ∈ M s, ∀ x' ∈ M s, ∀ z ∈ M τ, ∀ z' ∈ M τ, dist x' x < δ → dist z x < δ → dist z' x < δ → R x z → R x' z' →
      (x = x' ↔ z = z') := fun x a x' a' z b z' b' d1 d2 d3 r r' => by
    obtain ⟨i, hi⟩ := hδ x a
    exact h1 i i.2 x ⟨a, interior_subset (hi (mem_ball_self δ0))⟩ x' ⟨a', interior_subset (hi d1)⟩ z ⟨b, interior_subset (hi d2)⟩
      z' ⟨b', interior_subset (hi d3)⟩ r r'
  have w881442 : ∀ x z i : X, x ∈ ball i (δ / 4) → z ∈ ball i (δ / 4) → dist x z < δ / 2 := fun x z i a b => by
    linarith [dist_triangle_right x z i, mem_ball.1 a, mem_ball.1 b]
  refine ⟨fun x a => ?_, fun z b => ?_⟩
  · obtain ⟨i, hi, m, m'⟩ := mem_iUnion₂.1 (cov' a)
    obtain ⟨z, ⟨b, b'⟩, r⟩ := (h2 i hi).1 x ⟨a, interior_subset m⟩
    have d := w881442 x z i m' b'
    exact ⟨z, ⟨b, d, r⟩, fun z' q => (key x a x a z' q.1 z b (by simpa using δ0) (by linarith [dist_comm x z', q.2.1])
      (by linarith [dist_comm x z]) q.2.2 r).1 rfl⟩
  · obtain ⟨i, hi, m, m'⟩ := mem_iUnion₂.1 (h3 b)
    obtain ⟨x, ⟨a, a'⟩, r⟩ := (h2 i hi).2 z ⟨b, interior_subset m⟩
    have d := w881442 x z i a' m'
    exact ⟨x, ⟨a, d, r⟩, fun x' q => ((key x a x' q.1 z b z b (by linarith [dist_triangle_right x' x z, q.2.1])
      (by linarith [dist_comm x z]) (by linarith [dist_comm x z]) r q.2.2).2 rfl).symm⟩

end w675311.w776185
