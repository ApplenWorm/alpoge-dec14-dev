import P.M20449
import P.M24707

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185
open w887316

theorem w930337 : w192960 → w983992 → w922499 := by
  intro w tg n N d a J _ θ ha hθ
  have of := w.w130405
  have hg := w.C1
  have w592866 := w.w534748
  have w161593 := w.w864864
  have tg := fun k => tg n N d a J θ ha hθ k
  obtain ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, h⟩ := hθ
  have h := fun {k : ℕ} {U : Set (E k)} {G} (F : w675311.w505523 n d a 0 U G) t (ht : t ∈ U) => h (G t) (by
    obtain ⟨Z', ε', p⟩ := w.w803503 n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := w.w590009 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, w675311.w505523 n d a 0 U G → ∀ t ∈ U, v547096 d (G t) (Z (G t)) (ε (G t)) :=
    fun F t ht => (h F t ht).1
  have up := fun {k : ℕ} {U : Set (E k)} {G} (F : w675311.w505523 n d a 0 U G) t (ht : t ∈ U) =>
    (w.w926680 n a _ _ _ _ _ (h F t ht).2.1).2.2.2.2.1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, w675311.w505523 n d a 0 U G → ∀ t ∈ U, ∀ v, ∃ μ, w473805 d (G t) (w219778 d G t v) (ε (G t)) μ ∧
      w645109 (μ ∘ π (G t)) ∧ ∃ β : Fin (K (G t)).v857391 → Completion (K (G t)).S, (K (G t)).P.w012146 β ∧
        ‖w456816 d θ G t v‖ = (√((K (G t)).v857391 : ℝ))⁻¹ * ‖v821038 (w718061 β ((K (G t)).w076561 (μ ∘ π (G t))))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (w161593.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h F t ht).2.2 _ rfl
    refine ⟨μ, hμ, (up F t ht μ).1 ((w161593.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [w456816, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_,
    fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F s hs
    exact ((continuousAt_const.mul (((hg _ n r O θ' 𝓗 H).2 s o).1 v w)).congr
      (eventually_of_mem (H.isOpen.mem_nhds o) fun t ht => (e t ht v w).symm)).continuousWithinAt
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F y hy
    have e1 : ∀ t ∈ O, w907786 d θ G t = (r : ℝ)⁻¹ ^ k * w923969 fun i => v821038 (θ' t (Pi.single i 1)) := fun t ht => w113447 fun i j => e t ht _ _
    have w464246 : AnalyticAt ℂ (fun s : ℂ => y + s • v) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have e2 : deriv (fun s : ℂ => y + s • v) 0 = v := (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y).deriv.trans (one_smul _ _)
    have w694113 : y + (0 : ℂ) • v = y := by rw [zero_smul, add_zero]
    rw [e1 y o] at p
    have p1 := (mul_pos_iff.1 p).resolve_right fun u => u.1.not_ge (by positivity)
    have := w592866 _ n r O θ' 𝓗 H k (fun s : ℂ => y + s • v) (fun i _ => Pi.single i 1) 0 w464246
    simp only [e2, w694113] at this
    rw [w142498 (e y o v v)]
    refine v479243 ((this o (fun _ => analyticAt_const) p1.2).2 ?_) p1.1
      ((w464246.continuousAt.eventually (H.isOpen.mem_nhds (show y + (0 : ℂ) • v ∈ O by rwa [w694113]))).mono fun t ht => e1 _ ht)
    rw [pi_eq_sum_univ' v, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨μ, v1, -, β, f, e⟩ := key F y hy v
    obtain ⟨μ', v1', k', β', f', e'⟩ := key F' y hy v
    obtain ⟨Φ, μ₀, w747348, w583709, w462446, w810668⟩ := w.w502780 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ'
      F' g1 g2 hy (pj F' y hy) v1 v1'
    have w321856 := (h F y hy).2.1
    have w605449 := (h F' y hy).2.1
    obtain ⟨Ψ, hΨ⟩ := w.w569026 n a _ _ _ _ _ w321856 _ _ _ _ _ Φ w605449 ((w.w882381 n a _ _ _ _ Φ w605449.w258717 w321856.w258717).1 w747348)
    obtain ⟨l1, w079641, w166225⟩ := w.w632733 n a _ _ _ _ _ w321856 _ _ _ _ _ Φ Ψ w605449 hΨ
    have w166225 := w166225 μ μ₀ w462446
    have w810668 : w148085 (μ₀ ∘ π (G' y) - μ' ∘ π (G' y)) := (up F' y hy (μ₀ - μ')).2.1 w810668
    obtain ⟨c1, c2⟩ := w.w306342 n _ 𝒢 _ (K (G y)) _ (K (G' y)) Ψ (l1 w747348) (w079641 w583709)
    rw [e, e', c2 _ _ β β' f f' _ _ w166225, (of n _ 𝒢 _ (K (G' y)) _ β' f' _ _
      (fun x => (w166225 x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 w810668]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, w858269, hB⟩ := w.w286417 n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ w588463 w873201 h1 h2 => ?_⟩
    have w669257 : 0 ≤ R := zero_le_one.trans w588463
    rcases w873201.eq_or_lt with rfl | w288486
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, w456038, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    refine w022064 (Nat.cast_nonneg _) (by positivity) ((of n _ 𝒢 _ (K (G y)) _ β f _ _ w456038 w456038).2.2 _ (by positivity) fun x u => ?_)
    rw [(h F y hy).2.1.g]
    exact hB J _ _ _ _ μ R ρ (pj F y hy) v1 w588463 w288486 h1 h2 _ u

end w675311.w776185
