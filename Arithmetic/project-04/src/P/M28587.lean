module
public import P.M93703

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem v001901 (c : ℂ) (F : w034115 g) (x : w144373 g) : (c • F).1 x = c * F.1 x := rfl

private theorem w584053 (F : w594081 g → w034115 g) (x : w144373 g) :
    (w637918 F).1 x = ((2 * Real.pi * I) ^ Fintype.card (w574215 g))⁻¹ *
      (x.1 none ^ (2 * g + 3) * (w999892.v882934 F).1 x) := rfl

private theorem w398124.w397703 {M : ℕ} (Γ : w398124 g M) (F : w034115 g) (x : w144373 g) :
    (Γ.v576004 F).1 x = F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ := rfl

private theorem w297772 (x : w144373 g) (F : w034115 g) : w999892.v080867 x F = F.1 x := rfl

private theorem w331018 {σ : Type} (v : σ → w034115 g) (P : MvPolynomial σ ℚ) (x : w144373 g) :
    w999892.v080867 x (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => (v i).1 x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left (w999892.v080867 x).toRingHom (algebraMap ℚ (w034115 g)) v P
  rw [RingHom.ext_rat ((w999892.v080867 x).toRingHom.comp (algebraMap ℚ (w034115 g))) (algebraMap ℚ ℂ)] at h
  exact h

private theorem w306198 {σ A : Type} [CommRing A] [Algebra ℚ A]
    {P : MvPolynomial σ ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    MvPolynomial.aeval (fun i => a * v i) P = a ^ d * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hP.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

private theorem w440839 (M : ℕ) : ‖w794249 M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [w794249, h, norm_exp_ofReal_mul_I]

private theorem w132052 (c : w594081 g → ℂ) (F : w594081 g → w034115 g) :
    w637918 (fun s => c s • F s) = (∏ s, c s) • w637918 F := by
  have h : w999892.v882934 (fun s => c s • F s) =
      algebraMap ℂ (w034115 g) (∏ s, c s) * w999892.v882934 F := by
    unfold w999892.v882934
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold w637918
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem w398124.w531052 {M : ℕ} (Γ : w398124 g M) (F : w594081 g → w034115 g) :
    w637918 (fun s => Γ.v576004 (F s)) =
      w794249 M ^ Γ.w118836 • Γ.v576004 (w637918 F) := by
  apply Subtype.ext
  funext x
  have hj : (w999892.v882934 fun s => Γ.v576004 (F s)).1 x =
      (w999892.v882934 F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ *
        LinearMap.det (fderiv ℂ Γ.map x.1 : (w594081 g → ℂ) →ₗ[ℂ] w594081 g → ℂ) :=
    w999892.w352807 Γ.map Γ.contDiffOn Γ.mapsTo F x
  change (w637918 fun s => Γ.v576004 (F s)).1 x =
    w794249 M ^ Γ.w118836 * (w637918 F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [w584053, w584053, hj, Γ.w775861 x]
  change _ = _ * (_ * (Γ.map x.1 none ^ (2 * g + 3) * _))
  rw [Γ.map_none x]
  ring

theorem w398124.w327721 {M : ℕ} (Γ : w398124 g M) (a : w935068 g M) :
    w252331 M a = w794249 M ^ Γ.exponent a • Γ.v576004 (w252331 M (Γ.perm a)) := by
  apply Subtype.ext
  funext x
  have hx : w137641 (w144437 x.1) := x.2
  change (w252331 M a).1 x = w794249 M ^ Γ.exponent a * (w252331 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [w025360, w025360]
  change _ = _ * (Γ.map x.1 none * w667951 M (w144437 (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.w987717 x, Γ.w334906 _ hx a]
  ring

theorem w398124.w297639 {M : ℕ} (Γ : w398124 g M) (E : Fin g → w935068 g M) :
    w829896 M E =
      w794249 M ^ (Γ.w270132 + ∑ i, Γ.exponent (E i)) • Γ.v576004 (w829896 M (Γ.perm ∘ E)) := by
  apply Subtype.ext
  funext x
  have hx : w137641 (w144437 x.1) := x.2
  change (w829896 M E).1 x = w794249 M ^ (Γ.w270132 + ∑ i, Γ.exponent (E i)) *
    (w829896 M (Γ.perm ∘ E)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [w556697, w556697]
  change _ = _ * (Γ.map x.1 none ^ (g + 2) * w652013 M (w144437 (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.w987717 x, Γ.w944563 _ hx E]
  ring

theorem w398124.w282201 {M : ℕ} (Γ : w398124 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (f : Frame g M) :
    w593078 M τ f = w794249 M ^ (Γ.w118836 + ∑ s, Γ.exponent (f s)) *
      Γ.factor τ ^ w277345 g * w593078 M (Γ.act τ) (Γ.perm ∘ f) := by
  obtain ⟨x, w972444, hx1⟩ := w959643 hτ 1
  have key : w725268 M f = w794249 M ^ (Γ.w118836 + ∑ s, Γ.exponent (f s)) •
      Γ.v576004 (w725268 M (Γ.perm ∘ f)) := by
    have hθ : (fun s => w252331 M (f s)) =
        fun s => w794249 M ^ Γ.exponent (f s) • Γ.v576004 (w252331 M (Γ.perm (f s))) :=
      funext fun s => Γ.w327721 (f s)
    rw [w725268, hθ, w132052, Γ.w531052, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have h := congrArg (fun F : w034115 g => F.1 x) key
  change (w725268 M f).1 x = w794249 M ^ (Γ.w118836 + ∑ s, Γ.exponent (f s)) *
    (w725268 M (Γ.perm ∘ f)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
  rw [w629404, w629404] at h
  change _ = _ * (Γ.map x.1 none ^ w277345 g * w593078 M (w144437 (Γ.map x.1)) _) at h
  rw [Γ.map_none x, Γ.w987717 x, w972444, hx1, one_pow, one_mul, one_mul] at h
  rw [h]
  ring

theorem w243014 (h : w005582) : w346751 := by
  intro g
  obtain ⟨c, hc, w418967⟩ := h g
  refine ⟨c, hc, fun M hM h4 τ hτ => ?_⟩
  obtain ⟨Γ, hΓ⟩ := w418967 M hM h4 τ hτ
  refine ⟨Γ.act τ, ‖Γ.factor τ‖, Γ.perm, Γ.w132652, hΓ, norm_pos_iff.2 (Γ.w340695 τ hτ),
    Γ.w261735, fun a => ?_, fun f => ?_⟩
  · rw [Γ.w334906 τ hτ a, norm_mul, norm_mul, norm_pow, w440839, one_pow, one_mul]
  · rw [Γ.w282201 hτ f, norm_mul, norm_mul, norm_pow, norm_pow, w440839, one_pow, one_mul]

theorem w343485 (M : ℕ) (c : w935068 g M) : w252331 M c ∈ w666587 g M := by
  rw [w666587, Algebra.mem_sInf]
  exact fun S hS => hS.2.1 c

theorem w740119 (M : ℕ) (E : Fin g → w935068 g M) :
    w829896 M E ∈ w666587 g M := by
  rw [w666587, Algebra.mem_sInf]
  exact fun S hS => hS.2.2.1 E

theorem w536690 (M : ℕ) : algebraMap ℂ (w034115 g) (w794249 M) ∈ w666587 g M := by
  rw [w666587, Algebra.mem_sInf]
  exact fun S hS => hS.1

theorem w233715 {M : ℕ} {F : w034115 g} (hF : F ∈ w666587 g M) (f : Frame g M)
    (i : w594081 g) : w637918 (Function.update (fun s => w252331 M (f s)) i F) ∈ w666587 g M := by
  rw [w666587, Algebra.mem_sInf] at hF ⊢
  exact fun S hS => hS.2.2.2 F (hF S hS) f i

theorem w616626 (M : ℕ) (f : Frame g M) : w725268 M f ∈ w666587 g M := by
  have h := w233715 (w343485 M (f none)) f none
  rwa [Function.update_eq_self] at h

private theorem w679970 (M : ℕ) (P : MvPolynomial (w935068 g M) ℚ) :
    MvPolynomial.aeval (w252331 (g := g) M) P ∈ w666587 g M := by
  have h : MvPolynomial.aeval (w252331 (g := g) M) P ∈ Algebra.adjoin ℚ (Set.range (w252331 (g := g) M)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨c, rfl⟩
  exact w343485 M c

private theorem w141135 (M : ℕ) {P : MvPolynomial (w935068 g M) ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (x : w144373 g) :
    (MvPolynomial.aeval (w252331 M) P).1 x =
      x.1 none ^ d * MvPolynomial.aeval (w667951 M (w144437 x.1)) P := by
  rw [← w297772, w331018]
  simp only [w025360]
  exact w306198 hP (x.1 none) (w667951 M (w144437 x.1))

private theorem w199029 (M : ℕ) (x : w144373 g) :
    (fun f => (w725268 M f).1 x) = (x.1 none ^ w277345 g) • w593078 M (w144437 x.1) := by
  funext f
  rw [w629404, Pi.smul_apply, smul_eq_mul]

theorem w218913 (h : w577392) : w396600 := by
  intro g
  obtain ⟨M₀, w140021⟩ := h g
  refine ⟨M₀, fun M hM w071698 h4 => ?_⟩
  have hB := (w140021 M hM w071698 h4).2.2.2.1
  intro T P hP hbound
  obtain ⟨C, hC⟩ := hbound
  have hk : 0 < w277345 g := by
    unfold w277345
    positivity
  have w365541 : ∀ f : Frame g M,
      w725268 M f ∈ w666587 g M ∧ w912376 (w277345 g) (w725268 M f) :=
    fun f => ⟨w616626 M f, fun τ => w593078 M τ f, w629404 M f⟩
  have w863221 : w912376 (w277345 g * T) (MvPolynomial.aeval (w252331 M) P) :=
    ⟨fun τ => MvPolynomial.aeval (w667951 M τ) P, w141135 M hP⟩
  have w466114 : ∀ x : w144373 g, ‖(MvPolynomial.aeval (w252331 M) P).1 x‖ ≤
      C * ‖fun f => (w725268 M f).1 x‖ ^ T := by
    intro x
    have hx : w137641 (w144437 x.1) := x.2
    have h0 : 0 ≤ ‖x.1 none‖ ^ (w277345 g * T) := by positivity
    calc ‖(MvPolynomial.aeval (w252331 M) P).1 x‖
        = ‖x.1 none‖ ^ (w277345 g * T) * ‖MvPolynomial.aeval (w667951 M (w144437 x.1)) P‖ := by
          rw [w141135 M hP x, norm_mul, norm_pow]
      _ ≤ ‖x.1 none‖ ^ (w277345 g * T) * (C * ‖w593078 M (w144437 x.1)‖ ^ T) :=
          mul_le_mul_of_nonneg_left (hC _ hx) h0
      _ = C * ‖fun f => (w725268 M f).1 x‖ ^ T := by
          rw [w199029, norm_smul, norm_pow, mul_pow, ← pow_mul]
          ring
  obtain ⟨m, Q, hQ, heq⟩ := hB (Frame g M) (w277345 g) T (w725268 M) (MvPolynomial.aeval (w252331 M) P)
    w365541 hk (w679970 M P) w863221 ⟨C, w466114⟩
  refine ⟨m, Q, hQ, fun τ hτ => ?_⟩
  obtain ⟨x, w972444, hx1⟩ := w959643 hτ 1
  have hθ : ∀ c, (w252331 M c).1 x = w667951 M τ c := fun c => by
    rw [w025360, hx1, w972444, one_mul]
  have w513829 : ∀ f, (w725268 M f).1 x = w593078 M τ f := fun f => by
    rw [w629404, hx1, w972444, one_pow, one_mul]
  have h0 := congrArg (w999892.v080867 x) heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, w331018, hθ, w513829] at h0
  exact h0

end w439130.w611278
