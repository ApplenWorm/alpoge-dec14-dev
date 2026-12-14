module
public import P.M48503
public import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892.w192698
open MvPolynomial w439130.V.w618655

variable (S : w192698)

theorem w751681 {σ : Type} [Finite σ] {A : MvPolynomial σ ℤ} (hA : A ≠ 0) {N : ℕ}
    (hN : A.totalDegree ≤ N) : ∃ c : σ → ℕ, (∀ i, c i ≤ N) ∧ eval (fun i => (c i : ℤ)) A ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  refine hA (eq_zero_of_eval_zero_at_prod_finset A (fun _ => (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree A i).trans hN)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (c i : ℤ) := funext fun i => (hcx i).symm
    subst hx'
    exact h c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem w778601.w069926 {G : ℕ → ℕ} (hG : w767388 G) (w494155 : w493200 G) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.w778601 g θ P o ξ C) :
    ∃ (Q : S.G.v294081 C) (η : Fin (S.r + 1) → C), S.ω.w402805 o η ∧ Q.v753664 η ∧
      (∀ l, w854558 (G (G (2 * g))) Γ.u (η l)) ∧ w309589 C ξ η := by
  classical
  have hcard : Fintype.card (Fin Γ.a) + Fintype.card Γ.T + Fintype.card (Fin (S.r + 1)) ≤ 2 * g := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨A, w671926, w526915, hA⟩ := w494155 (2 * g) Ω C (Fin Γ.a) Γ.T (Fin (S.r + 1)) Γ.u (fun t : Γ.T => ξ t) ξ hcard
    Γ.basis.1 Γ.closure fun l => (Γ.size l).mono (by omega)
  obtain ⟨c, hc, w970366⟩ := w751681 w671926 w526915
  obtain ⟨η, w887682, w217862⟩ := hA _ c (hG.v269580 _).le hc w970366
  have hspec : w309589 C ξ η := fun q hq => by
    simpa [aeval_rename] using w217862 (rename Sum.inr q) (by simpa [aeval_rename] using hq)
  obtain ⟨hΛ, w938824, hρ⟩ := Γ.w821796
  have w089498 : η o = 1 := by
    have h := hspec (X o - 1) (by simp [w938824])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have w036693 : ∀ i, aeval η (S.ρ i) = 0 := fun i => by
    have := hspec (map (algebraMap S.k C) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact hρ i)
    rwa [aeval_map_algebraMap] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.v294081 C, Q.v753664 η :=
    w473788.v294081.w345183 (ω := S.ω) S.homogeneous w036693 ⟨o, hΛ, by rw [w089498]; exact one_ne_zero⟩
  exact ⟨Q, η, ⟨hΛ, w089498, w036693⟩, hQ, w887682, hspec⟩

end w387988.w430892.w192698
