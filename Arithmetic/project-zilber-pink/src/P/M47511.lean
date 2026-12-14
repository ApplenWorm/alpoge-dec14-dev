import P.M73849

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w441269.S
open Matrix Complex w581521.L w581521.LT.M
open W (w039537 w093127 w137743 w997872)
open w926680 (w871141 w373212 w697109)
open LT.A (w509195 v921748)
open Top.U (w972854 w246276)
variable {D : w063846} {J : w295602 D.n ℝ} {E : w559729} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : w509195 → ι → ℤ}
  {𝔪 : Submodule ℂ (w892880 ι)} {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ}
  {z : w427199 m ℝ} {n : w509195 → ℤ} {K : w032377 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : w509195 → w892880 ι} {c : w427199 m ℂ}

theorem w049855 (M : w558391 J E h ν 𝔪 ρ β ϱ ψ a z n) {G G' : w892880 ι} (o : w022185 E h ν 𝔪 G G') (R : w254209 D J E h ν 𝔪 (w391106 ρ G G')) :
    w558391 J E h ν 𝔪 (w391106 ρ G G') (G' * β) ϱ ψ a z n := by
  obtain ⟨K, γ, α, δ, w747348, w583709, w462446, w810668, w623347, w355749, w331617⟩ := M.fr
  obtain ⟨i, w802905, w538570, w179563⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  refine ⟨⟨R, M.w744206.2⟩, ⟨K, γ * G, α, δ, w936330 w538570 w747348, w936330 w583709 w802905, fun t u => ?_, ?_, ?_, ?_, w331617⟩, fun j => ?_, fun σ =>
    ⟨(M.w847820 σ).1.imp fun c e => ?_, ?_⟩, M.w825663⟩
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), w462446]
    split_ifs with d
    · rw [d, one_mul, w123134, w123134, ← map_mul, i', map_one]
    · simp
  · rwa [Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · have : G'ᴴ * diagonal (δ • h) * G' = diagonal (δ • h) := by
      rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
      conv_lhs => rw [← w179563, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul, mul_assoc _ G, i, conjTranspose_one, one_mul, mul_one]
    rwa [conjTranspose_mul, Matrix.mul_assoc βᴴ, ← Matrix.mul_assoc _ G', Matrix.mul_assoc βᴴ, this]
  · rw [w987681, Matrix.mul_assoc, w355749]; simp
  · rw [w987681, Matrix.mul_assoc, M.w687699 j, show w391106 ρ G G' _ = G' * (ρ (Pi.single j 1) * G) from rfl, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · rw [Matrix.map_mul, Matrix.mul_assoc, e, Matrix.mul_smul]
  · have u : G' * v201174 (ν σ) = v201174 (ν σ) * G' := by
      linear_combination (norm := noncomm_ring) i' * v201174 (ν σ) * G' - G' * v201174 (ν σ) * i - G' * o.w067924 σ * G'
    rw [Matrix.map_mul, Matrix.mul_assoc, (M.w847820 σ).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext p q
    have := congrArg σ (congrFun₂ u p q)
    simp only [v201174, ← diagonal_smul, mul_diagonal, diagonal_mul, map_mul, map_intCast, map_apply, Pi.smul_apply,
      smul_eq_mul] at this ⊢
    push_cast
    linear_combination -2 * I * this
theorem w459234 (R : w254209 D J E h ν 𝔪 ρ) (K : w032377 E) {ω ω' : w427199 D.n ℚ} {f f' : ℂ} (b : ∀ x, ρ (w871141 ω *ᵥ x) = f • ρ x)
    (b' : ∀ x, ρ (w871141 ω' *ᵥ x) = f' • ρ x) (u : f ∈ E) (u' : f' ∈ E) (e : ∀ σ τ : w509195, σ f = τ f → σ f' = τ f') :
    ω' ∈ Algebra.adjoin ℚ {ω} := by
  obtain ⟨p, k⟩ := w597172 fun t u => e (K.s t) (K.s u)
  refine v467982 (p := p) (ext_iff_mulVec.2 fun x => w922845 R fun σ => show v132842 ρ σ (w871141 ω' *ᵥ x) = v132842 ρ σ (p.aeval (w871141 ω) *ᵥ x) from ?_)
  obtain ⟨t, d⟩ := K.w511153 σ
  rw [v132842, w374940, b', w685615, d _ u', ← k, ← d _ u, ← v132842]
  clear k
  induction p using Polynomial.induction_on generalizing x with
  | C w => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, v132842, v132842, w287225, map_smul, w685615,
      σ.apply_symm_apply, Polynomial.eval_C]
  | add p q v w => rw [Polynomial.eval_add, add_smul, v, w, map_add, add_mulVec]; simp only [w863037, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  | monomial j w v => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, ← v, v132842, v132842, w374940, b, w685615,
      smul_smul, Polynomial.eval_mul_X]
theorem w824893 (w481399 : w258227) (cut : w602770) : w316329 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M => by
  obtain ⟨K, γ, α, δ, k⟩ := v457408 M
  have R := M.w744206.1
  have s := R.mem.2.1.2.2
  have := R.mem.2.1.1
  have := w934953 R
  obtain ⟨w, w555943⟩ := k.w555943
  obtain ⟨-, c1, c2⟩ := w481399 D J E ι h ν 𝔪 ρ R
  obtain ⟨ω, w802905, w538570⟩ := c2 _ (mul_mem k.al.1 k.al.1) (by rw [star_mul', k.al.2, neg_mul_neg])
  have w537118 : ∀ σ, w199037 σ α = -σ α := fun σ => (s σ α k.al.1).2.symm.trans (by rw [k.al.2, map_neg])
  refine ⟨fun G G' o => w049855 M o ((cut D J E ι h ν 𝔪 ρ R).1 G G' o), fun _ => k.f.w200996, fun i j => ⟨w484738 ?_, w484738 ?_, w484738 ?_⟩,
    ⟨w484738 ?_, fun d => ?_, w484738 ?_, (k.f.w650654 k.al.1 k.pr k.w342685).1, w211988 ?_, ?_, ω, w802905, fun i => w484738 ?_, fun ω' o => ?_⟩,
    fun d => ?_, fun c u v => ?_, k.f.w967050 ((w779682 ψ).trans k.w603763) k.sd k.w868977 k.sg⟩
  · rw [w491202, w709852, w709852, w149111, ← w926657, ← w926657, ← k.v056009]
    exact congrArg _ (funext fun l => (w474876 i j l).trans (Rat.cast_intCast _).symm)
  · rw [w549315, w709852, w709852, w153475, w657394, ← w926657, k.w313531]
  · rw [w709852, w709852, ← w926657, k.v081207 k.w342685 (k.w343542 _)]
  · rw [show w871141 ψᵀ = (w871141 ψ)ᴴ from Matrix.ext fun _ _ => (star_ratCast _).symm, show w871141 (-ψ) = -w871141 ψ from
      Matrix.map_neg _ Rat.cast_neg _, k.w603763, w510280, ← add_eq_zero_iff_eq_neg, w134968]
    simp only [w599178, diagonal_conjTranspose, diagonal_add, Pi.star_apply, k.sd, neg_add_cancel, diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul, Finset.sum_const_zero]
  · have := congrArg det (k.f.w007445 (X := fun σ => diagonal fun p => (σ (δ * h p))⁻¹) (Y := fun σ => diagonal fun p => σ (δ * h p))
      fun σ => by simp only [diagonal_mul_diagonal, inv_mul_cancel₀ (k.v597811 σ _), diagonal_one])
    rw [← k.w603763, det_mul, show (w871141 ψ).det = _ from ((Rat.castHom ℂ).map_det ψ).symm, d] at this
    simp at this
  · rw [w549315, w709852, w709852, w153475, w657394, k.w603763]
    exact w646448 k.w342685 fun σ => by simp [w537118]
  · rw [map_add, map_mul, map_mul, w253933, w779682, map_zero, k.w603763]
    exact w646448 w555943 fun σ => by
      rw [k.f.v029958 w555943 σ, show (((I * w σ) • (1 : w892880 ι)).map star)ᵀ = _ from conjTranspose_smul (I * w σ) (1 : w892880 ι)]; simp
  · obtain ⟨p, e⟩ := k.f.v185148 k.pr k.w342685 w555943 fun t => ⟨_, rfl⟩
    exact v467982 (p := p) (e.trans (congrArg (p.aeval ·) (w779682 a).symm))
  · rw [w149111, w709852, w709852, ← w926657]
    refine k.f.ext (k.w343542 _) ((k.w342685.mul k.w342685).mul (k.w343542 _)) fun σ => ?_
    rw [show (w972854 ℂ fun l => ω l i) = w871141 ω *ᵥ Pi.single i 1 from (mulVec_single_one (w871141 ω) i).symm, v132842, v132842, w374940, w538570, w685615]
    simp [smul_smul]
  · obtain ⟨f, f1, f2, w207706⟩ := c1 ω' o
    refine w459234 R K w538570 w207706 (mul_mem k.al.1 k.al.1) f1 fun σ τ e => ?_
    rw [map_mul, map_mul, mul_self_eq_mul_self_iff, ← w537118] at e
    exact e.elim (k.pr _ _ · f f1) fun e => (k.pr _ _ e f f1).trans ((s τ f f1).2.symm.trans (congrArg τ f2))
  · obtain ⟨b, w747348, w583709⟩ := R.mem.2.1.2.1
    have : α = 0 := (smul_eq_zero.1 (k.f.inj k.w342685 .v665726 ((congrArg w871141 d).trans w657394) (.refl ℂ))).resolve_right one_ne_zero
    exact w583709 (conj_eq_iff_im.1 (k.pr starRingAut (.refl ℂ) (by simp [this]) b w747348))
  · obtain ⟨X, q⟩ := k.w729349 (c := w871141 c) (by rw [← w709852, u, w709852])
    obtain ⟨p, e⟩ := k.f.v185148 k.pr k.w342685 q fun t => k.w480093 q (fun x => by
      simp only [w373212, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← w709852, v]) _
    exact v467982 e
end w581521.w441269.S
