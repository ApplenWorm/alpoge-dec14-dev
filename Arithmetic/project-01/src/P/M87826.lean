import P.M39739
import P.M86240
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
theorem w778720.w222759 {A : Type} [AddCommGroup A] [Module ℂ A] {k : ℕ} (θ : A →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] w807669) (x : Fin k → ℂ) (j : ℕ) : ∃ ϑ : MultilinearMap ℂ (fun _ : Fin j => A) w807669,
      ∀ ξ, ϑ ξ = ι (ev ((List.ofFn fun i => θ (ξ i)).prod *ᵥ x)) :=
  ⟨(ι.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm.toLinearMap ∘ₗ
    (Matrix.toLin' (R := ℂ)).toLinearMap.flip x).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ j _).compLinearMap fun _ => θ), fun _ => rfl⟩

theorem w778720.v500975 {n r j : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : w451715 n V} {Z : w990568 n} (K : v827334 G Z)
    (b : Fin r → Completion K.S) (μ : Fin j → Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ) {f : Fin j → Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ i, f i = w718061 b (K.w076561 (μ i))) : (List.ofFn f).prod *ᵥ co b (K.top Ω) = K.v500975 b (List.ofFn μ) Ω := by
  rw [v827334.v500975, List.map_ofFn, funext h]
  rfl

theorem w752099 : w042025 → w439796 → w132432 → w134279 := by
  intro o t1 w066881 σ J J'
  have om := o.w254642
  have w590779 := o.w130405
  have w161593 := o.w864864
  obtain ⟨m, ⟨Γ⟩⟩ := o.w979360 (σ.r * σ.n)
  have h1 : ∀ G : J' → w704041 σ.N', ∃ (Z : w990568 (σ.r * σ.n)) (ε : Z.M → w427199 σ.N'),
      (∃ (Z' : w990568 (σ.r * σ.n)) (ε' : Z'.M → w427199 σ.N'), v547096 σ.d' G Z' ε') → v547096 σ.d' G Z ε := fun G => by
    by_cases h : ∃ (Z' : w990568 (σ.r * σ.n)) (ε' : Z'.M → w427199 σ.N'), v547096 σ.d' G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@w990568.mk _ Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε w512847 using h1
  have K := fun G => (om _ _ Γ (Z G)).1.some
  choose b hb using fun G => ((om _ _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (w688618.v939934 (Fin r × Fin r)).some
  have ι' := fun r => (w688618.v939934 (Fin r)).some
  have h2 : ∀ G, ∃ θ : (J' → w704041 σ.N') →ₗ[ℂ] Matrix (Fin (K G).v857391) (Fin (K G).v857391) ℂ, v547096 σ.d' G (Z G) (ε G) →
      ∀ ξ μ, w473805 σ.d' G ξ (ε G) μ → θ ξ = w718061 (b G) ((K G).w076561 μ) := fun G => by
    by_cases h : v547096 σ.d' G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (w161593.1 _ _ _ J' G ξ _ _ h).2
    have f := fun ξ μ w005195 μ' p q => w590779 _ _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v w005195).2 μ' q).1
    refine (w688618.w974392 (fun ξ μ => w473805 σ.d' G ξ (ε G) μ) _ (v 0).1
      (fun a ξ μ w005195 μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a w005195 μ' q, ?_⟩) fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_smul]
    · exact (f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)
  choose θ hθ using h2
  have h3 : ∀ G' (P : w689945 σ ℂ), ∃ (Ω : (Z G').M → ℂ) (e : Fin σ.r → (Z G').M → w427199 σ.N)
      (γ : Fin σ.r → (Z G').M → w427199 (σ.r * σ.n)), v547096 σ.d' G' (Z G') (ε G') → ∀ G : J → w704041 σ.N, w039318 G G' P →
        w644578 G' P (ε G') Ω ∧ w224216 G' P (ε G') 1 e ∧ ∀ i, w365094 (e i) (γ i) := fun G' P => by
    by_cases h : v547096 σ.d' G' (Z G') (ε G') ∧ ∃ G : J → w704041 σ.N, w039318 G G' P
    · obtain ⟨pj, G, hP⟩ := h
      obtain ⟨Ω, w976298⟩ := (t1 σ J J' G G' P _ _ hP pj).1
      obtain ⟨⟨e, he⟩, hl⟩ := w066881 σ J J' G G' P _ _ hP pj 1 (by simp)
      choose γ hγ using fun i => o.w548382 _ _ _ (e i) ((hl e he).1 i)
      exact ⟨Ω, e, γ, fun _ _ _ => ⟨w976298, he, hγ⟩⟩
    · exact ⟨0, 0, 0, fun pj G hP => (h ⟨pj, G, hP⟩).elim⟩
  choose Ω e γ h3 using h3
  choose ϑ w370961 using fun G' => w778720.w222759 (θ G') (ι' _)
  refine ⟨⟨m, Γ, Z, ε, K, Ω, e, γ, fun G' => ((√((K G').v857391 : ℝ) : ℝ) : ℂ)⁻¹ • ((ι _).toLinearMap ∘ₗ v821038 ∘ₗ θ G'),
    fun G' P => ϑ G' (co (b G') ((K G').top (Ω G' P)))⟩, fun G' h => ⟨w512847 G' h, ?_, fun G P => h3 G' P (w512847 G' h) G⟩⟩
  rintro _ rfl
  refine ⟨b G', ι _, ι' _, hb G', fun ξ μ v => ?_, fun P j ξ μ v => (w370961 G' _ j ξ).trans ?_⟩
  · exact congrArg (fun M => ((√((K G').v857391 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (v821038 M)) (hθ G' (w512847 G' h) ξ μ v)
  · exact congrArg (fun u => ι' (K G').v857391 (ev u)) (w778720.v500975 (K G') (b G') μ (Ω G' P) fun i => hθ G' (w512847 G' h) _ _ (v i))

end w675311.w776185
