import P.M50856

open MeasureTheory Set Filter Topology

namespace w439130.w705092.v746865

private theorem w698742 {Y : Type} [TopologicalSpace Y] {N : ℕ} (D : Fin N → Set Y)
    (hopen : ∀ γ, IsOpen (D γ)) (w692779 : ∀ γ, Dense (D γ)) : Dense (⋂ γ, D γ) := by
  have key : ∀ s : Finset (Fin N), IsOpen (⋂ γ ∈ s, D γ) ∧ Dense (⋂ γ ∈ s, D γ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hopen a).inter ih.1, (w692779 a).inter_of_isOpen_left ih.2 (hopen a)⟩
  simpa using (key Finset.univ).2

theorem w358235 : w956842 := by
  intro w727006 n N X _ U V J hU hV
  obtain ⟨w660042, hconn⟩ := hU
  obtain ⟨-, -, -, -, -, hcont, hident, -⟩ := w727006.w793227 n X U w660042
  choose h w245098 w976298 _ using fun γ => (hV γ).2.2.1
  have w713276 : ∀ γ, ∃ x ∈ U.Ω, h γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hV γ).2.1
    rw [w976298 γ] at hx
    exact ⟨x, hx⟩
  have w579418 : ∀ γ, U.Ω ⊆ closure {x ∈ U.Ω | h γ x ≠ 0} ∧ volume (U.p '' {x ∈ U.Ω | h γ x = 0}) = 0 :=
    fun γ => hident hconn.isPreconnected (h γ) (w245098 γ).1 (w713276 γ)
  have hc : ∀ γ, ContinuousOn (h γ) U.Ω := fun γ => hcont _ (w245098 γ).1
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null ?_ (measure_iUnion_null fun γ => (w579418 γ).2)
    rintro _ ⟨x, ⟨hx, γ, w320829⟩, rfl⟩
    refine mem_iUnion.2 ⟨γ, x, ⟨hx, ?_⟩, rfl⟩
    by_contra h0
    exact w320829 (by rw [w976298 γ]; exact ⟨hx, h0⟩)
  · intro γ x hx
    rw [w976298 γ] at hx ⊢
    filter_upwards [self_mem_nhdsWithin, (hc γ x hx.1).eventually_ne hx.2] with y hy hy' using ⟨hy, hy'⟩
  · intro X' _ π e hπ z hz
    let D : Fin N → Set U.Ω := fun γ => {y | h γ y ≠ 0}
    have hopen : ∀ γ, IsOpen (D γ) := fun γ => isOpen_ne_fun (hc γ).domRestrict continuous_const
    have w692779 : ∀ γ, Dense (D γ) := fun γ =>
      Subtype.dense_iff.2 ((w579418 γ).1.trans (closure_mono fun x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩))
    have w032733 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω} := by
      refine (Subtype.dense_iff.1 (w698742 D hopen w692779)).trans (closure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, fun γ => by rw [w976298 γ]; exact ⟨y.2, mem_iInter.1 hy γ⟩⟩
    have w428092 := hπ.1.isLocalHomeomorphOn.map_nhds_eq hz
    have w450980 := mem_closure_iff_frequently.1 (w032733 hz)
    rw [← w428092] at w450980
    exact mem_closure_iff_frequently.2 (frequently_map.1 w450980)

end w439130.w705092.v746865
