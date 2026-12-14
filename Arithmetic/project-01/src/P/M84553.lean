module
public import P.M46924
public import P.M65291
public import P.M61718

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.w611278 Fintype
open scoped Nat TensorProduct

theorem w430125 : w184368 := by
  intro G G' w633919 hT w977455 g M s T w926297 hs
  obtain ⟨N, F, hN₀, w679712, w373821, hrank, w365541, hcard, w721131, ⟨hF⟩⟩ := w977455 g M s T w926297 hs
  obtain ⟨hg2, -⟩ := w926297
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos w679712 (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := w250293 w633919 hgs w679712 w373821 hrank w365541 hN₀
  refine ⟨_, hb.1, ?_⟩
  have hA := w676005 w633919.1 hT T hs hg hN hN₀ w679712 hF w721131 hcard
  have hη : card T.cone.η ≤ s := by
    obtain ⟨_, _, _, _, w887369⟩ := hs.sized
    have := w887369.2.1
    simp only [Fintype.card_sum] at this
    omega
  have hc : T.cone.w880395 (s * s) := by
    obtain ⟨f, hf, -, hq, -⟩ := hs.w961102
    refine w451509.w237330 hη fun y => ?_
    obtain ⟨q, hqm, hqb, w403134⟩ := hq y
    refine ⟨q, hqm, hqb.1, ?_⟩
    exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1) w403134
  exact w451509.w935150 (fun _ => hb.2) (w451509.w955922 hg hA hc le_rfl)

end w439130.w611278.w808686
