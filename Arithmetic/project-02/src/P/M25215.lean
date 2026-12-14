import P.M42318

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w823547

theorem w052900 (n : ℕ) (O : Set (v506607 (n + 1))) (hO : IsOpen O) (w713276 : O.Nonempty) :
    ∃ᶠ L in v094498 n, ∃ s : ℂ, L.1 + s • L.2 ∈ O := by
  induction n with
  | zero =>
    obtain ⟨ξ, hξ⟩ := w713276
    refine frequently_pure.2 ⟨ξ 0, ?_⟩
    convert hξ using 1
    funext j
    simp [Fin.fin_one_eq_zero j]
  | succ n ih =>
    obtain ⟨ξ, hξ⟩ := w713276
    have hA : IsOpen {a : v506607 (n + 2) | v076777 a (Fin.tail ξ) ∈ O} :=
      hO.preimage (w327566 _).continuous
    have hpos : volume {a : v506607 (n + 2) | v076777 a (Fin.tail ξ) ∈ O} ≠ 0 :=
      (hA.measure_pos _ ⟨Pi.single 0 (ξ 0), by rwa [mem_ofPred_eq, w612031]⟩).ne'
    intro h
    simp only [v094498, eventually_bind, eventually_map] at h
    obtain ⟨a, ha, h⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually h).exists
    refine ih (v076777 a ⁻¹' O) (hO.preimage (w052072 a).continuous) ⟨_, ha⟩ (h.mono ?_)
    rintro L hL ⟨s, hs⟩
    rw [mem_preimage, w450704] at hs
    exact hL ⟨s, hs⟩

theorem w612587 (n : ℕ) : (v094498 n).NeBot :=
  frequently_true_iff_neBot _ |>.1 ((w052900 n univ isOpen_univ univ_nonempty).mono fun _ _ => trivial)

theorem w382697 (n : ℕ) : ∀ᶠ L in v094498 n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1 := by
  induction n with
  | zero => exact eventually_pure.2 ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [v094498, eventually_bind, eventually_map]
    refine Eventually.of_forall fun a => ih.mono fun L hL => ?_
    simpa only [← Fin.succ_last, Fin.cons_succ] using hL

end w823547

end w439130.w705092.v776857
