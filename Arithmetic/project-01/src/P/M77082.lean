import P.M42699

open Filter Topology Metric
open scoped InnerProductSpace

namespace w341306.w776185

theorem w381991 : w064238 → w048899 → v619242 := by
  intro sl w877789 n d r c θ m Φ η t₀ t R w309973 w590779 ht w573381
  obtain ⟨V, hV⟩ : ∃ V : ℂ → w704041 n, ∀ s ξ, w398064 Φ ξ s → V s = ξ := ⟨fun s => Classical.epsilon (w398064 Φ · s), fun s ξ h =>
    MvPolynomial.ext _ _ fun α => (Classical.epsilon_spec (p := (w398064 Φ · s)) ⟨ξ, h⟩ α).unique (h α)⟩
  have g : ∀ s ∈ ball t₀ R, w214054 d Φ s := fun s u => ⟨fun α => (w309973 α).analyticAt (isOpen_ball.mem_nhds u),
    mem_of_superset (isOpen_ball.mem_nhds u) fun x v => (w590779 x v).1⟩
  have k : ∀ s ∈ ball t₀ R, w214054 d V s ∧ w398064 Φ (V s) s := fun s u => by
    obtain ⟨ξ, a, b⟩ := ((sl n d).2.2.2 Φ s (g s u)).2.1
    have e : ∀ᶠ x in 𝓝 s, ξ x = V x := b.mono fun x h => (hV x _ h).symm
    refine ⟨⟨fun α => (a.1 α).congr (e.mono fun x h => congrArg (fun F : w704041 n => F.coeff α) h), (a.2.and e).mono fun x h => ?_⟩, ?_⟩
    · rw [← h.2]
      exact h.1
    · rw [← e.self_of_nhds]
      exact b.self_of_nhds
  have q : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have q' : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), w923969 (fun _ : Fin 1 => v) = ‖v‖ ^ 2 := fun v => by
    rw [w923969, Matrix.det_unique]
    exact q v
  rw [← hV t η w573381]
  refine w877789 (fun s => ‖θ (Φ s) (V s)‖ ^ 2) t₀ R c m.pos (fun s u => ContinuousAt.continuousWithinAt ?_) (fun s u p => ?_) t ht
  · have a := ((sl n d).2.2.2 V s (k s u).1).1
    have := (Complex.continuous_re.tendsto _).comp (m.cont ℂ (𝓝 s) Φ V V _ _ _ (w590779 s u).2 ((sl n d).2.2.2 Φ s (g s u)).1 a a)
    simp only [Function.comp_def, q] at this
    exact this
  · have := (m.support 1 Φ (fun _ => V) (V s) s (g s u) (w590779 s u).2 (fun _ => (k s u).1) (k s u).2 (p.trans_eq (q' _).symm)).2
      (Submodule.subset_span ⟨0, rfl⟩)
    simp only [q'] at this
    exact this

end w341306.w776185
