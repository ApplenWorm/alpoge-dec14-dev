import P.M09867
import P.M92043
import P.M86822
import P.M02552

namespace w595962.v240081.w895648

open w242173.K w123946 w807688

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {m g k : ℕ} {c : w874488 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))}

theorem w280693 (Z : w890608 c u k)
    (period : ∀ l, Z.cover l = 0 → ∀ a, w802733 Z (a + l) = ex (256 * sym a l) • w802733 Z a)
    (w499379 : ∀ i, w750543 Z.Ω 256 fun a => w802733 Z a i) (ne : ∀ a, (fun p => w802733 Z a (.inl p)) ≠ 0)
    {v : w439494 g m → ℂ} (w573381 : v ≠ 0)
    (h : ∀ P : MvPolynomial (w439494 g m) ℂ, (∀ a (c : ℂ), MvPolynomial.eval (c • w802733 Z a) P = 0) →
      MvPolynomial.eval v P = 0) :
    ∃ (a : V (Fin g)) (c : ℂ), v = c • w802733 Z a := by
  classical
  obtain ⟨R, hR⟩ := Z.w499241.w867373
  choose f hf e using w499379
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin g → ℂ) → w439494 g m → ℂ, ∀ z i, ψ z i = f i z := ⟨_, fun _ _ => rfl⟩
  have w655906 : Differentiable ℂ ψ := differentiable_pi.2 fun i => by
    simpa only [hψ] using hf i
  have value (a : V (Fin g)) :
      w802733 Z a = ex (((256 : ℝ) : ℂ) * (w040329 a.1 ⬝ᵥ w443008 Z.Ω a)) • ψ (R a) := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hψ, hR]
    exact e i a
  have theta (z : Fin g → ℂ) (b : w529675 (Fin g) 4) : ψ z (.inr b) = w619250 4 Z.Ω ((4 : ℂ) • z) b := by
    obtain ⟨a, rfl⟩ := R.surjective z
    have h2 : v821038 4 Z.Ω (4 • a) =
        ex (((256 : ℝ) : ℂ) * (w040329 a.1 ⬝ᵥ w443008 Z.Ω a)) • w619250 4 Z.Ω ((4 : ℂ) • w443008 Z.Ω a) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Z.w499241.w176660, Prod.smul_fst, w024670, w371225]
      congr 2
      · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        push_cast
        ring
    have h1 := congrFun (value a) (.inr b)
    rw [Pi.smul_apply, smul_eq_mul, w802733, Sum.elim_inr, h2, Pi.smul_apply, smul_eq_mul] at h1
    rw [← hR] at h1
    exact (mul_left_cancel₀ (w384488 _) h1).symm
  have ne' (z : Fin g → ℂ) : ψ z ≠ 0 := by
    obtain ⟨a, rfl⟩ := R.surjective z
    intro h0
    refine ne a (funext fun p => ?_)
    have h1 := congrFun (value a) (.inl p)
    rw [h0, smul_zero] at h1
    exact h1
  obtain ⟨B, hB, cover⟩ := w123946.w843989 (n := Fin g)
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, ψ z = c • ψ w := by
    refine ⟨(fun x => R ((k : ℝ) • x)) '' B, hB.image (R.continuous.comp (continuous_const_smul _)),
      Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨a, rfl⟩ := R.surjective z
    obtain ⟨x, hx, l, hl⟩ := cover ((k : ℝ)⁻¹ • a)
    have ha : (k : ℝ) • x + k • w502884 l = a := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← smul_add, ← hl, smul_inv_smul₀ k₀]
    have p := period (k • w502884 l) (Z.exponent l) ((k : ℝ) • x)
    rw [ha, value, value, smul_smul, ← eq_inv_smul_iff₀ (w384488 _), smul_smul] at p
    exact ⟨_, ⟨x, hx, rfl⟩, _, p⟩
  have E := w037338 Z.w499241 (by decide : Even 4) four_ne_zero
  let π : (w439494 g m → ℂ) →L[ℂ] (w529675 (Fin g) 4 → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : (fun z => π (ψ z)) = fun z => w619250 4 Z.Ω ((4 : ℂ) • z) :=
    funext fun z => funext fun b => theta z b
  have w729444 (z : Fin g → ℂ) (_ : z ∈ Set.univ) (t : Fin g → ℂ) (c : ℂ) (ht : fderiv ℂ ψ z t = c • ψ z) : t = 0 := by
    have d1 : HasFDerivAt (fun z => w619250 4 Z.Ω ((4 : ℂ) • z))
        ((fderiv ℂ (w619250 4 Z.Ω) ((4 : ℂ) • z)).comp ((4 : ℂ) • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
      (E.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (4 : ℂ))
    have d2 : HasFDerivAt (fun z => π (ψ z)) (π.comp (fderiv ℂ ψ z)) z :=
      π.hasFDerivAt.comp z (w655906 z).hasFDerivAt
    rw [comp] at d2
    have d3 := DFunLike.congr_fun (d1.unique d2) t
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ht, map_smul] at d3
    have h4 := E.w808836 ((4 : ℂ) • z) ((4 : ℂ) • t) c (by
      rw [map_smul, d3]
      exact congrArg (c • ·) (congrFun comp z))
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have cone : Cone Set.univ ψ := ⟨isOpen_univ, isPreconnected_univ,
    w605986 isOpen_univ w655906.differentiableOn, fun z _ => ne' z, compact, w729444⟩
  obtain ⟨z, -, c, hc⟩ := cone.w407061 w573381 fun P hP => h P fun a c => by
    rw [value, smul_smul]
    exact hP _ trivial _
  obtain ⟨a, rfl⟩ := R.surjective z
  refine ⟨a, c * (ex (((256 : ℝ) : ℂ) * (w040329 a.1 ⬝ᵥ w443008 Z.Ω a)))⁻¹, ?_⟩
  rw [hc, value, smul_smul, mul_assoc, inv_mul_cancel₀ (w384488 _), mul_one]

end w595962.v240081.w895648
