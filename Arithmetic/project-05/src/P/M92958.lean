module
public import P.M20085

@[expose] public section

noncomputable section
namespace w387988.w430892.w064250
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

variable (S) in
def w911782 (ω : w473788 ρ) : w473788 (eqns (S := S) ρ) where
  M := ω.M + 1
  g := ω.g + Fintype.card (S × Fin 2)
  c := coeff ω
  Λ := w864640 ω.Λ
  homogeneous := w837131 ω
  unit := w301071 ω
  w049674 := w079203 ω
  glue := w021301 ω

theorem w465852 {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w993836 (hρ : v178736 ρ) : v178736 (eqns (S := S) ρ) := by
  rintro (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))⟩
  · obtain ⟨e, he⟩ := hρ i
    exact ⟨e, he.rename_isHomogeneous⟩
  · fin_cases t
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩
    · exact ⟨1, ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)⟩
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_X _ _).pow 2)⟩

@[simp] theorem w082112 {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (c : S → F)
    (p : Fin (r + 1) × w408743 S) : aeval (w335257 z c) (Y p : MvPolynomial _ k) = z p.1 * v821038 c p.2 := by
  simp [Y, w335257]

theorem w853876 {F : Type} [Field F] [Algebra k F] (hρ : v178736 ρ) {z : Fin (r + 1) → F}
    (hz : ∀ i, aeval z (ρ i) = 0) {c : S → F} (hc0 : ∀ s, c s ≠ 0) (hc1 : ∀ s, c s ≠ 1) (i : w647678 S r ι) :
    aeval (w335257 z c) (eqns ρ i) = 0 := by
  rcases i with (⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩)
  · simp only [eqns, map_sub, map_mul, w082112]
    ring
  · obtain ⟨e, he⟩ := hρ i
    simp only [eqns, aeval_rename]
    have hf : w335257 z c ∘ (fun m => v382616 S r (m, κ)) = v821038 c κ • z := by
      funext m
      simp [w335257, mul_comm]
    rw [hf, w465852 he, hz i, mul_zero]
  · have h1 : (1 : F) - c s ≠ 0 := sub_ne_zero.2 (hc1 s).symm
    have h0 := hc0 s
    fin_cases t
    · simp [eqns, v748800, v821038]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h0
    · simp [eqns, v748800, v821038]
      ring
    · simp [eqns, v748800, v821038]
      linear_combination (z l ^ 2) * mul_inv_cancel₀ h1

theorem w711848 {F : Type} [Field F] {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {z : Fin (r + 1) → F}
    (hz : w728480 Λ z) (c : S → F) : w728480 (w864640 Λ) (w335257 z c) := by
  obtain ⟨o, hΛ, ho⟩ := hz
  refine ⟨v382616 S r (o, none), ?_, by simpa [w335257, v821038] using ho⟩
  ext j
  simp [w864640, hΛ]

end w387988.w430892.w064250
