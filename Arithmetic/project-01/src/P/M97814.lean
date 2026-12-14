import P.M48317
import P.M99624
import P.M09937
import P.M68913
import P.M83603
set_option autoImplicit false

noncomputable section
namespace w249175.P
open w239205.T w242173.K w242173.K.w561525 w123946 w892023 Matrix

theorem w237541.w420966 {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype J] {Λ : AddSubgroup E} {X : E → I → ℂ}
    (t : w457959 (RingHom.id ℂ) Λ X) (L : (I → ℂ) ≃L[ℂ] J → ℂ) : w457959 (RingHom.id ℂ) Λ (L ∘ X) := by
  refine ⟨L.differentiable.comp t.diff, fun z q => t.ne z (L.injective (q.trans (map_zero L).symm)),
    fun z w => (exists_congr fun c => ?_).trans (t.inj z w), fun z v c q => ?_, t.w115587, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [Function.comp_apply, Function.comp_apply, ← map_smul, L.injective.eq_iff]
  · rw [L.comp_fderiv] at q
    exact t.w729444 z v c (L.injective (q.trans (map_smul L _ _).symm))

theorem w237541.v814383 {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : w421579 W) {r : (Fin h → ℂ) → ℂ} (r1 : Differentiable ℂ r) {R : V (Fin h) → ℂ}
    (hR : ∀ v, R v = ex ((4 : ℕ) ^ 2 * (w040329 v.1 ⬝ᵥ w443008 W v)) * r (w443008 W v))
    (w678882 : ∀ l v, R (v + w502884 l) = ex ((4 : ℕ) ^ 2 * sym v (w502884 l)) * R v) : ∃ γ : w529675 (Fin h) 4 → ℂ, ∀ v, R v = γ ⬝ᵥ v821038 4 W v := by
  obtain ⟨π, hπ⟩ := s.w867373
  have w862949 : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.v814383 (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : w443008 W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • w443008 W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : w040329 (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • w040329 a.1 := funext fun i => by simp [w040329]
      beta_reduce
      rw [hR, e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ w862949, w678882, ← mul_assoc, ← w958366, w370283, w370283, w129431 a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, w287139, one_mul]) _ _ ?_
      push_cast
      ring
  refine ⟨γ, fun v => ?_⟩
  have := congrFun hγ (((4 : ℕ) : ℝ) • v)
  rw [inv_smul_smul₀ w862949, Finset.sum_apply] at this
  exact this

theorem w083820 : w249175.w233236 := by
  intro h e W c₀ ε θ w457948 T _ x τ ρ w715738
  have s := w457948.sg
  obtain ⟨H, hH, k⟩ := w750512.w664767 s.1 s.2
  replace k (a b) : (v229546 H (w443008 W a) (w443008 W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, w160708⟩ := w987175.w499379 s hH k
  obtain ⟨Λ, hΛ, t⟩ := w532184 s
  obtain ⟨P, hP⟩ := s.w867373
  have w592866 : ∀ z, ∃ a, w443008 W a = z := fun z => hP ▸ P.surjective z
  have v (a) : Complex.exp (Real.pi / 2 * f (w443008 W a)) • w619250 4 W (w443008 W a) =
      Complex.exp (Real.pi / 2 * v229546 H (w443008 W a) (w443008 W a)) • v821038 4 W a := by
    rw [w160708, w750512.v357555, s.w176660, smul_smul, ex]
  obtain ⟨u, hu⟩ : ∃ u : AddSubgroup ((Fin h → ℂ) × T), ∀ a b, (w443008 W a, b) ∈ u ↔ ρ b = a :=
    ⟨(ρ.comp (AddMonoidHom.snd _ _)).eqLocus ((QuotientAddGroup.mk' (w433119 h)).comp
      (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _))), fun a b => by
        show ρ b = ((P.symm (w443008 W a) : V (Fin h)) : V (Fin h) ⧸ w433119 h) ↔ _
        rw [← hP, P.symm_apply_apply]⟩
  have p0 : w443008 W 0 = 0 := (congrFun hP 0).symm.trans (map_zero P)
  refine ⟨Λ, u, H, fun z => Complex.exp (Real.pi / 2 * f z) • w619250 4 W z, ⟨⟨w237541.v922057 P Λ fun a => ?_,
    ⟨Fintype.card (w529675 (Fin h) 4), Λ, _, le_rfl, w237541.w420966 t (ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))⟩, fun a => ?_,
    ⟨fun z => ?_, fun a m => ?_⟩, fun z n n0 m => ?_⟩, ⟨hH, (d.const_mul _).cexp.smul t.diff, fun l m => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z => smul_ne_zero (Complex.exp_ne_zero _) (t.ne z), fun z a m => ?_, fun z w c q => (t.inj z w).1 ?_, fun z c η q => ?_⟩,
    ⟨s, hΛ, hu, k⟩, fun F w506766 hF => ?_⟩
  · rw [hP]
    exact (hΛ a).trans w407663.w803498
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ρ a)
    exact ⟨_, (hu b a).2 hb.symm⟩
  · obtain ⟨a, rfl⟩ := w592866 z
    rw [hu, hΛ, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff]
  · rw [← p0, hu] at m
    exact w715738.inj (m.trans (map_zero ρ).symm)
  · obtain ⟨a, rfl⟩ := w592866 z
    rw [← hP, ← map_nsmul, hP, hΛ] at m
    obtain ⟨l, hl⟩ := w987175.w803498 m
    obtain ⟨q, rfl⟩ := w237541.v343061 n0 hl
    exact ⟨τ q, (hu _ _).2 (w715738.tor q)⟩
  · obtain ⟨b, rfl⟩ := w592866 l
    obtain ⟨l', rfl⟩ := w987175.w803498 ((hΛ b).1 m)
    obtain ⟨a, rfl⟩ := w592866 z
    beta_reduce
    rw [v a, ← w479325, v, s.w520184 (by decide), w479325, w987175.w534684, w987175.w814679 hH (w443008 W a) (w443008 W (w502884 l')),
      smul_smul, smul_smul, ex, w750512.e2 _ _ _ (k _ _)]
  · obtain ⟨b, rfl⟩ := w592866 z
    obtain ⟨c, hc⟩ := w715738.val a b ((hu b a).1 m)
    exact ⟨_, (v b).trans ((congrArg _ hc).trans (smul_smul _ _ _))⟩
  · exact ⟨_, ((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 (q.trans (smul_smul _ _ _))).trans (smul_smul _ _ _)⟩
  · obtain ⟨b, rfl⟩ := w592866 z
    exact (w715738.all b _ η (((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 ((v b).symm.trans q)).trans (smul_smul _ _ _))).imp
      fun a => (hu b a).2
  · obtain ⟨γ, hγ⟩ := w237541.v814383 s (r := fun z => (Complex.exp (Real.pi / 2 * f z))⁻¹ * F z)
      (((d.const_mul _).cexp.inv fun _ => Complex.exp_ne_zero _).mul w506766)
      (R := fun a => (Complex.exp (Real.pi / 2 * v229546 H (w443008 W a) (w443008 W a)))⁻¹ * F (w443008 W a))
      (fun a => by
        beta_reduce
        rw [w160708, w750512.v357555]
        exact (w237541.w677465 _ (Complex.exp_ne_zero _)).symm) fun l a => by
        beta_reduce
        rw [w479325, hF _ ((hΛ _).2 (w407663.w803498.2 ⟨l, rfl⟩)), w987175.w534684, w987175.w814679 hH (w443008 W a) (w443008 W (w502884 l))]
        exact w237541.v784864 _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (w750512.e2 _ _ _ (k _ _))
    refine ⟨γ, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := w592866 z
    beta_reduce
    rw [v a, dotProduct_smul, ← hγ, smul_eq_mul, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end w249175.P
