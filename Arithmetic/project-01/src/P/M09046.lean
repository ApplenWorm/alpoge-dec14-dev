import P.M21129
import P.M86240
set_option autoImplicit false
noncomputable section
open w341306 w341306.w776185 UniformSpace
namespace w675311.w776185

theorem w356424 : w613263 → w820133 → w012867 → w605949 → w831864 := by
  intro ge om w590779 w161593 n N d J
  obtain ⟨m, ⟨Γ⟩⟩ := ge n
  have h1 : ∀ G : J → w704041 N, ∃ (Z : w990568 n) (ε : Z.M → w427199 N), (∃ (Z' : w990568 n) (ε' : Z'.M → w427199 N), v547096 d G Z' ε') →
      v547096 d G Z ε := fun G => by
    by_cases h : ∃ (Z' : w990568 n) (ε' : Z'.M → w427199 N), v547096 d G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@w990568.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε w512847 using h1
  have K := fun G => (om n _ Γ (Z G)).1.some
  choose b hb using fun G => ((om n _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (w688618.v939934 (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → w704041 N) →ₗ[ℂ] w807669, v547096 d G (Z G) (ε G) → ∀ ξ μ, w473805 d G ξ (ε G) μ →
      θ ξ = ((√((K G).v857391 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (v821038 (w718061 (b G) ((K G).w076561 μ))) := fun G => by
    by_cases h : v547096 d G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (w161593.1 n N d J G ξ _ _ h).2
    have f := fun ξ μ w005195 μ' p q => w590779 n _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v w005195).2 μ' q).1
    refine (w688618.w974392 (fun ξ μ => w473805 d G ξ (ε G) μ) _ (v 0).1 (fun a ξ μ w005195 μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a w005195 μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_add, smul_comm]
    · rw [(f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)]
  choose θ hθ using h2
  refine ⟨θ, m, Γ, Z, ε, K, fun G h => ⟨w512847 G h, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (w512847 G h)⟩

end w675311.w776185
