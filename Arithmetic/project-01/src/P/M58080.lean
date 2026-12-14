import P.M20449
import P.M86240
set_option autoImplicit false
noncomputable section
open w341306 w341306.w776185 UniformSpace
namespace w675311.w776185
theorem w229403 : w192960 → w554343 := by
  intro o n N d a J
  have om := o.w254642
  have w590779 := o.w130405
  obtain ⟨m, ⟨𝒢⟩⟩ := o.w979360 n
  have h1 : ∀ G : J → w704041 N, ∃ (Z Y : w990568 n) (ε : Z.M → w427199 N) (Γ : Z.M → ℂ) (π : Y.M → Z.M) (Ω : Y.M → ℂ),
      (∃ (Z' : w990568 n) (ε' : Z'.M → w427199 N) (Γ' : Z'.M → ℂ), v547096 d G Z' ε' ∧ w145366 a Z' Γ') → v547096 d G Z ε ∧ v372544 a Z Γ Y π Ω := fun G => by
    by_cases h : ∃ (Z' : w990568 n) (ε' : Z'.M → w427199 N) (Γ' : Z'.M → ℂ), v547096 d G Z' ε' ∧ w145366 a Z' Γ'
    · obtain ⟨Z, ε, Γ, p, q⟩ := h
      obtain ⟨Y, π, Ω, r⟩ := o.w352017 n a Z Γ q
      exact ⟨Z, Y, ε, Γ, π, Ω, fun _ => ⟨p, r⟩⟩
    · have Z : w990568 n := @w990568.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim
      exact ⟨Z, Z, fun _ => 0, fun _ => 0, id, fun _ => 0, fun q => (h q).elim⟩
  choose Z Y ε Γ π Ω w512847 using h1
  have K := fun G => (om n _ 𝒢 (Y G)).1.some
  choose b hb using fun G => ((om n _ 𝒢 (Y G)).2 (K G)).2
  have ι := fun r => (w688618.v939934 (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → w704041 N) →ₗ[ℂ] w807669, v547096 d G (Z G) (ε G) ∧ v372544 a (Z G) (Γ G) (Y G) (π G) (Ω G) → ∀ ξ μ, w473805 d G ξ (ε G) μ →
      θ ξ = ((√((K G).v857391 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (v821038 (w718061 (b G) ((K G).w076561 (μ ∘ π G)))) := fun G => by
    by_cases h : v547096 d G (Z G) (ε G) ∧ v372544 a (Z G) (Γ G) (Y G) (π G) (Ω G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (o.w864864.1 n N d J G ξ _ _ h.1).2
    have c := (o.w926680 n a _ _ _ _ _ h.2).2.2.2.2.1
    have f := fun ξ μ w005195 μ' p q => w590779 n _ 𝒢 _ (K G) _ _ (hb G) (μ ∘ π G) (μ' ∘ π G) ((c _).1 ((v ξ).2 μ p).1) ((c _).1 ((v w005195).2 μ' q).1)
    refine (w688618.w974392 (fun ξ μ => w473805 d G ξ (ε G) μ) _ (v 0).1 (fun t ξ μ w005195 μ' p q => ⟨_, ((v ξ).2 μ p).2.2 t w005195 μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [show (t • μ + μ') ∘ π G = t • (μ ∘ π G) + μ' ∘ π G from rfl, ((f _ _ _ _ p q).1 t).2, map_add, map_add, map_add, map_smul, map_smul,
        map_smul, smul_add, smul_comm]
    · have e := (c (μ - μ')).2.1 (((v 0).2 μ p).2.1 μ' q)
      rw [show (μ - μ') ∘ π G = μ ∘ π G - μ' ∘ π G from rfl] at e
      rw [(f _ _ _ _ p q).2.1 e]
  choose θ hθ using h2
  refine ⟨θ, m, 𝒢, Z, Y, ε, Γ, π, Ω, K, fun G h => ⟨(w512847 G h).1, (w512847 G h).2, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (w512847 G h)⟩
end w675311.w776185
