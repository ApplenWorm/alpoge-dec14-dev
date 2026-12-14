import P.M37063

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : w063846} {y b : w295602 D.n ℝ} {w : w295602 D.n ℂ}

theorem w172982 : N.w722121 := fun D => ⟨fun y h => by
  have p := w915505 h
  have k : ∀ x ∈ D.X, ∃ b ∈ w283160 D.L y, w353116 D.L y b = x := fun x m => (w062206 p).1.le ((w770728 h).ge m)
  have c : Continuous D.pm := by
    have : Continuous D.w046811 := w370994.comp (w228811 _).continuous_of_finiteDimensional
    unfold w063846.pm
    fun_prop
  refine ⟨fun x m => ?_, fun x m => ?_⟩ <;> obtain ⟨b, q, rfl⟩ := k x m
  · have a := ContinuousAt.comp (f := fun x => D.pm x * D.pm y + (1 - D.pm x) * (1 - D.pm y))
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (w541253 p q).isUnit.unit)) (by fun_prop)
    exact (((Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp
      (a.prodMk (c.matrix_mulVec continuous_const).continuousAt)).const_smul I).continuousWithinAt
  rw [w258724 p q]
  refine ⟨w347431 (w916007 q.1), w648849 h q, w541253 p q, fun O o => ?_⟩
  obtain ⟨O', o', s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 o
  have r : Filter.Tendsto (fun (ξ : w295602 D.n ℂ) i => (ξ i).re) (𝓝 (Lie.w596062 D.L y b)) (𝓝 b) :=
    Continuous.tendsto' (by fun_prop) _ _ (w497102 y b)
  filter_upwards [nhdsWithin_le_nhds (r ((w762531 q).preimage_mem_nhds o')), nhdsWithin_le_nhds (r (w799412 p q)),
    self_mem_nhdsWithin] with ξ a1 a2 a3
  obtain ⟨u, v⟩ := w162302 (w504742 p a3)
  exact ⟨_, s ⟨a1, (w648849 h (a2 u)).1⟩, (w258724 p (a2 u)).trans v⟩, w445618 D⟩


end w581521.L
