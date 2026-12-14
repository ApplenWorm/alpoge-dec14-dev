import P.M12611
import P.M04895
import P.M58772

set_option autoImplicit false
noncomputable section
open w399838.F
namespace w581521.v286093.M
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)
open w581521.L
theorem w208409 (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (w497427 : w581521.F.w973823) (w599009 : w581521.F.w997614) (alg : w655437) : w460991 := by
  rintro D M κ _ θ 𝒯 m0 w894543 b
  have w080424 : ∀ U y, D.w668408 U y → v232593 D.L D.y₀ U = D.v460018 U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, w979849 D M S ↔ ∃ U y, D.w668408 U y ∧ S = w059429 (D.w499190 M) (D.v460018 U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← w080424 U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [w080424 U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (w924829 D ⊥ p (w536226 hp)).2.2.2.2.1
  have le : ∀ U, D.w668408 U p → D.v460018 (D.v804134 p) p ⊆ D.v460018 U p := fun U a v h => ⟨h.1, w627527 (V := D.v804134 p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.w668408 U y → p ∈ w059429 (D.w499190 M) (D.v460018 U y) → ∃ γ ∈ D.w499190 M, D.w668408 (U.map (w430843 γ).mulVecLin) p ∧
      v089970 γ '' D.v460018 U y = D.v460018 (U.map (w430843 γ).mulVecLin) p ∧ D.w457948 (U.map (w430843 γ).mulVecLin) p = D.w457948 U y := by
    rintro U y a ⟨γ, hγ, v, w573381, rfl⟩
    obtain ⟨o, e⟩ := (w497427 D U y (w115923 a)).1 v w573381
    obtain ⟨c, d, f⟩ := v159054 lv w599009 (((lv D M).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, w035153 (by simpa using add_mem w573381.2 a.2.2)⟩, by rw [← d, w898133 w573381.2], f.trans e⟩
  have w293545 := fun U y (a : D.w668408 U y) => (alg D M κ θ 𝒯 m0 w894543 b U y (w115923 a)).2
  have w470490 : p ∈ w862013 D M p := w828154 _ _ (w529582 hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, w470490⟩, fun S h => ?_⟩, w293545 _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, w573381, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c w573381)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (w963817 _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ w470490)
    exact ⟨_, c, f.trans ((w293545 U y a).symm.trans ((congrArg _ e.symm).trans (w293545 _ _ am))),
      w497516 (((lv D M).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (w059429 (D.w499190 M)) (((w497427 D _ p (w115923 am)).2.1 U (w115923 a) (le U a)).2 e.le)⟩
end w581521.v286093.M
namespace w581521.w747705.M
open Matrix Complex w581521.w063846 Metric Filter
open MvPolynomial (eval)
open w810138 (w890648 w536605 w478944)
variable {D : w063846} {M : ℕ} {κ : Type} {θ : w295602 D.n ℝ → κ → ℂ} {y : ℂ → w295602 D.n ℝ} [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (w295602 D.n ℝ)}
theorem w309973 (B : D.Base M θ 𝒯) (hy : D.w676963 y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.w499379 i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem v092244 (ch : N.w722121) (w109143 : N.w781405) (B : D.Base M θ 𝒯) (hy : D.w676963 y) : ∃ (c₀ : κ) (r : ℂ),
    (∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) 1 ∧ θ (y (r * t)) c₀ ≠ 0) ∧ D.w676963 fun t => y (r * t) := by
  have w277002 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (B.model.ne _ (hy.2.1 0 w277002))
  obtain ⟨r, w575353, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ ball (0 : ℂ) r, θ (y t) c₀ ≠ 0 := by
    have := w309973 B hy (.X c₀)
    simp only [MvPolynomial.eval_X] at this
    obtain ⟨ε, a, b⟩ := Metric.eventually_nhds_iff_ball.1
      ((this.differentiableAt (isOpen_ball.mem_nhds w277002)).continuousAt.eventually_ne c1)
    exact ⟨min ε 1, lt_min a one_pos, min_le_right _ _, fun t ht => b t (ball_subset_ball (min_le_left _ _) ht)⟩
  have im : (fun t : ℂ => r * t) '' ball 0 1 = ball 0 r := (smul_unitBall (ofReal_ne_zero.2 w575353.ne')).trans (by
    rw [norm_real, Real.norm_of_nonneg w575353.le])
  have m0 : ∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) r := fun t ht => im.le ⟨t, ht, rfl⟩
  have m1 := fun t ht => ball_subset_ball r1 (m0 t ht)
  have w597550 := w597550 ch w109143 hy w575353 r1
  rw [← im, Set.image_image] at w597550
  exact ⟨c₀, r, fun t ht => ⟨m1 t ht, r2 _ (m0 t ht)⟩, fun i => (hy.1 i).comp (differentiable_id.const_mul _).differentiableOn m1,
    fun t ht => hy.2.1 _ (m1 t ht), by_contra fun u =>
      w597550 ((Set.countable_singleton _).mono (Set.forall_mem_image.2 fun t ht => by_contra fun z => u ⟨t, ht, z⟩))⟩

theorem v954721 (w475049 : w810138.F.v952115) (B : D.Base M θ 𝒯) (hy : D.w676963 y) : ∃ W, w810138.F.w989219 D.X (w810138.F.w357546 θ) W ∧
    (∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) ∧ ∀ Z, w810138.F.v556251 D.X (w810138.F.w357546 θ) Z → (∀ t ∈ ball (0 : ℂ) 1, y t ∈ Z) → W ⊆ Z := by
  have d1 := w309973 B hy
  have w362432 : ∀ x ∈ y '' ball 0 1, x ∈ D.X := Set.forall_mem_image.2 hy.2.1
  have w352017 := (w475049 _ _ _ _ _ B.model).1 _ w362432 ⟨_, 0, mem_ball_self one_pos, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, Q, -, -, rfl⟩ e
    exact (((d1 P).analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero ((d1 Q).analyticOnNhd isOpen_ball)
      (fun t ht => e _ ⟨t, ht, rfl⟩) (convex_ball 0 1).isPreconnected).imp Set.forall_mem_image.2 Set.forall_mem_image.2)
  refine ⟨_, w352017, fun t a => ⟨hy.2.1 t a, fun f _ b => b _ ⟨t, a, rfl⟩⟩, ?_⟩
  rintro _ ⟨T, a, rfl⟩ b x c
  exact ⟨c.1, fun f e => c.2 f (a e) (Set.forall_mem_image.2 fun t ht => (b t ht).2 f e)⟩

theorem w167955 (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) (B : D.Base M θ 𝒯) (w352017 : w810138.F.w989219 D.X (w810138.F.w357546 θ) W)
    {c₀ : κ} (h : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W ∧ θ (y t) c₀ ≠ 0) :
    w890648 (w810138.F.dim D.X (w810138.F.w357546 θ) W) fun t => w810138.F.v343061 θ c₀ (y t) := fun j => by
  have h0 : ∃ τ ∈ W, θ τ c₀ ≠ 0 := ⟨_, h 0 (mem_ball_self one_pos)⟩
  have w293545 := (w595371 _ _ _ _ _ B.model).2 W c₀ w352017 h0
  have pr := (((w475049 _ _ _ _ _ B.model).2 c₀).1 W w352017 h0).1
  generalize w810138.F.dim D.X (w810138.F.w357546 θ) W = d at j w293545
  by_contra e
  have : d + 1 ≤ w810138.F.w348426 (w810138.F.w255389 θ c₀ W) := by
    refine ((w456038 _ _ pr).1 _).2 ⟨j, fun R a => by_contra fun b => e ⟨R, b, fun t ht => ?_⟩⟩
    have c := MvPolynomial.mem_vanishingIdeal_iff.1 a _ ⟨_, h t ht, rfl⟩
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] at c
    exact c
  omega

theorem v413339 (M0 : 0 < M) (w654583 : 3 ∣ M) (ch : N.w722121) (w109143 : N.w781405) (al : w655437) (w595371 : w810138.F.w738794) (n1 : w810138.F.w966260) (B : D.Base M θ 𝒯) (hy : D.w676963 y)
    (w352017 : w810138.F.w989219 D.X (w810138.F.w357546 θ) W) (w926680 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < w810138.F.dim D.X (w810138.F.w357546 θ) W := by
  have w277002 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 w277002
  obtain ⟨no, -⟩ := w595371 _ _ _ _ _ B.model
  have nb : D.w496948 ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [w058938 (w663332 e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D M κ θ 𝒯 M0 w654583 B ⊥ (y 0) nb
  have w802905 : ∀ x ∈ w059429 (D.w499190 M) (D.v460018 ⊥ (y 0)), ∃ γ ∈ D.w499190 M, x = v089970 γ (y 0) := by
    rintro x ⟨γ, a, z, b, c⟩
    exact ⟨γ, a, c.trans (congrArg (v089970 γ) (sub_eq_zero.1 (w058938 b.2)))⟩
  refine Nat.zero_lt_of_lt (((n1 _ _ _ no).2.2.2.2 _ o).2 W w352017
    ⟨fun x a => w418514 w352017.1 (w926680 0 w277002) (w877770 o.1 a) ((B.sep _ x0 _ (w877770 o.1 a)).2 (w802905 x a)),
      fun a => w597550 ch w109143 hy one_pos le_rfl ?_⟩)
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  refine (Set.countable_range fun γ : w427199 D.n ℤ => γ.map (Int.cast : ℤ → ℝ) *ᵥ y 0).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨γ, -, c⟩ := w802905 _ (a (w926680 t ht))
  exact ⟨γ.1, c.symm⟩

theorem w185535 (w924829 : w581521.F.w311857) (w811016 : w581521.F.w753698) (ch : N.w722121) (w109143 : N.w781405) (al : w655437) (as : w468798) (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115)
    (w595371 : w810138.F.w738794) (n1 : w810138.F.w966260) (t0 : w460991) (t1 : w581521.F.v999912) : w222011 := by
  rintro D M κ _ θ 𝒯 M0 w654583 B V U N v y w hV hy hw rk w579066 w573381 hU hm h
  replace t0 := t0 D M κ θ 𝒯 M0 w654583 B
  obtain ⟨c₀, y', w', e0, a1, c1, hw, rk, w579066, h⟩ : ∃ (c₀ : κ) (y' : ℂ → w295602 D.n ℝ) (w' : ℂ → w427199 D.n ℂ), y 0 = y' 0 ∧
      D.w676963 y' ∧ (∀ t ∈ ball (0 : ℂ) 1, θ (y' t) c₀ ≠ 0) ∧ w810138.w750543 (w536605 w') ∧ w890648 1 (w536605 w') ∧
      w' 0 = v.map (Int.cast : ℤ → ℂ) ∧ ∀ t ∈ ball (0 : ℂ) 1, y' t ∈ V ∧ D.w746031 (w' t) (y' t) := by
    obtain ⟨c₀, r, m, a1⟩ := v092244 ch w109143 B hy
    refine ⟨c₀, fun t => y (r * t), fun t => w (r * t), congrArg y (mul_zero r).symm, a1, fun t ht => (m t ht).2, fun i =>
      (hw i).comp (differentiable_id.const_mul r).differentiableOn fun t ht => (m t ht).1, fun j => ?_,
      (congrArg w (mul_zero r)).trans w579066, fun t ht => h _ (m t ht).1⟩
    exact (rk j).imp fun P a => ⟨a.1, fun t ht => a.2 _ (m t ht).1⟩
  rw [e0] at hU hm ⊢
  clear e0 hy
  obtain ⟨U', u1, w780697, w991243⟩ := as D M κ θ 𝒯 M0 w654583 B _ c₀ a1 c1
  have w080042 := t1 D U U' N v y' w' a1 hw rk w579066 w573381 hU u1 fun t ht => ⟨w780697 t ht, (h t ht).2⟩
  obtain ⟨W, w352017, w926680, w569026⟩ := v954721 w475049 B a1
  have w773159 := w991243 _ _ w080042 (w167955 w456038 w475049 w595371 B w352017 fun t ht => ⟨w926680 t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (w811016 D U' _).2 u1
  rw [w703522 w924829 hU hm] at s2
  obtain ⟨w624511, w886459⟩ := al D M κ θ 𝒯 M0 w654583 B _ _ (w405687 s1)
  obtain ⟨no, -⟩ := w595371 _ _ _ _ _ B.model
  refine ⟨W, w352017, w926680 0 (mem_ball_self one_pos), w569026 V hV fun t ht => (h t ht).1, v413339 M0 w654583 ch w109143 al w595371 n1 B a1 w352017 w926680,
    fun x hx => ?_⟩
  have w392929 := w569026 _ w624511.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(w780697 t ht).1, w627527 le_sup_left (w780697 t ht).2⟩, (v834731 _).symm⟩) hx
  have w705478 := (t0.2 x (w877770 w352017.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, w392929⟩
  have w231367 := (n1 _ _ _ no).2.2.2.1 _ _ w705478
  have w372568 := (t0.2 _ hU.1).2.1
  rw [w886459] at w231367
  rw [w372568]
  omega

end w581521.w747705.M
theorem w399838.F.v062926 {σ : ℂ ≃+* ℂ} {ζ x : ℂ} (h : σ ζ = ζ) (m : x ∈ IntermediateField.adjoin ℚ {ζ}) : σ x = x :=
  (IntermediateField.adjoin_le_iff (T := (RingHom.eqLocusField σ.toRingHom (.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
    (Set.singleton_subset_iff.2 h) m
namespace w581521.w234091.w566471
open Matrix Module w581521.L w581521.w063846
open w810138 (w478944)
theorem w225555 (w109143 : w810138.F.w410957) (w303567 : w810138.F.w513889) (lv : w581521.F.w249175) (w811016 : w581521.F.w753698) (w599009 : w581521.F.w997614) (w059456 : w581521.F.w406020) (fd : w581521.F.w298796)
    (t0 : w460991) (ho : v568754.w444342) (re : w958894) (al : w655437) (w391106 : w573373) : w007567 := by
  intro S D M M0 w654583 ζ hz
  replace w391106 := w391106 S D
  generalize S.C D = C at w391106 hz ⊢
  obtain ⟨B, hζ⟩ := C.base M M0 w654583
  replace t0 := t0 D M _ _ _ M0 w654583 B
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have w531197 : ∀ U y, w059429 (D.w499190 M) (D.v460018 U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact v286093.w688049 (((lv D M).1 γ).1 a).1 b.1
  have w670872 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ p ∈ D.X, ∃ p', w810138.F.v089376 D.X (C.θ M) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex M σ M0 w654583 h).1 p hp
      exact ⟨p', (C.ex M σ M0 w654583 h).2 p p' u m c, (w391106 σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, w889875⟩, Set.Subset.antisymm
    (fun x h => v286093.w828154 _ _ ⟨h, w889875⟩) (w531197 _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (w670872 σ (v062926 h hz) p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D M _ _ _ M0 w654583 B U y (w115923 a)).1, (w303567 _ _ D.X (C.θ M)).2 w810138.F.w340002 _ {x ∈ D.v460018 U y | D.w296332 x}
      (fun x h => v286093.w828154 _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => w119897 ((w109143 _ w657967).2.1 _
        (((w059456 D).1.image fun z => C.θ M z j / C.θ M z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := w670872 σ (s _ (w556295.2 hζ)) x h.1.1
      exact ⟨x', ((w059456 D).2.1 x' c.2.1).2 (e.trans (((w059456 D).2.1 x h.1.1).1 h.2)),
        (w772619 c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.v460018 U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.w499379 i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.v460018 U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => v286093.w898133 h.2 ▸ (w059456 D).2.2 U x (((w811016 D U y).1 a).1 x h)
      intro p hp
      have hX := w531197 U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (w747705.w418514 (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D M M0
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => w059429 (D.w499190 M) (D.v460018 U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D M).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := v286093.v159054 lv w599009 u (w115923 a)
    refine ⟨_, Set.mem_biUnion hP ⟨v286093.w497516 u d, _, r, n⟩, ?_⟩
    rw [v286093.w898133 (x := v089970 γ y) (y := 0) (by rw [sub_zero]; exact v286093.w035153 a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (v286093.w963817 _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← v286093.w963817, inv_mul_cancel_right]⟩
end w581521.w234091.w566471
