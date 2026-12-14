import P.M21919

set_option autoImplicit false
noncomputable section
namespace w581521.w747705
open Matrix Complex w581521.w063846 Metric Filter
open MvPolynomial (eval)
open w810138 (w890648 w536605 w478944)

variable {D : w063846} {κ : Type} {θ : w295602 D.n ℝ → κ → ℂ} {y : ℂ → w295602 D.n ℝ}

theorem w597550 (ch : N.w722121) (w109143 : N.w781405) (h : D.w676963 y) {r : ℝ} (w575353 : 0 < r) (r1 : r ≤ 1) : ¬ (y '' ball 0 r).Countable := by
  intro c
  obtain ⟨h1, h2, t, ht, h3⟩ := h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.co D.y₀ (y t) = D.co D.y₀ (y 0) := funext fun i =>
    ((h1 i).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) (mem_of_superset (ball_mem_nhds 0 w575353) fun s hs =>
        (c.image fun x => D.co D.y₀ x i).isTotallyDisconnected _ (Set.image_image _ _ _).ge
          ((convex_ball 0 r).isPreconnected.image _ ((h1 i).continuousOn.mono (ball_subset_ball r1))) ⟨s, hs, rfl⟩
            ⟨0, mem_ball_self w575353, rfl⟩) ht
  obtain ⟨-, a, b⟩ := w667821 ch w109143 x0 (h2 0 (mem_ball_self one_pos))
  exact h3 ((((w109143 D).2.2 _ x0).2.2.2 _ _ a b).1 _ (e ▸ (w667821 ch w109143 x0 (h2 t ht)).2.2))

theorem w418514 {V : Set (w295602 D.n ℝ)} (h : w810138.F.v556251 D.X (w810138.F.w357546 θ) V) {p q : w295602 D.n ℝ} (hp : p ∈ V) (hq : q ∈ D.X)
    (e : w478944 (θ p) (θ q)) : q ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := e
  refine ⟨hq, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := t hf
  have : eval (s • θ p) P = s ^ k * eval (θ p) P := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  exact (congrArg (eval · P) e).trans (this.trans (mul_eq_zero_of_right _ (hp.2 _ hf)))

theorem w203803 {a b : κ → ℂ} (h : w478944 a b) : w478944 b a :=
  h.elim fun s u => ⟨s⁻¹, inv_ne_zero u.1, by rw [u.2, inv_smul_smul₀ u.1]⟩
theorem v834731 {n : ℕ} (x : w295602 n ℝ) : v089970 1 x = x := by simp [v089970]
theorem w877770 {V : Set (w295602 D.n ℝ)} (h : w810138.F.v556251 D.X (w810138.F.w357546 θ) V) : V ⊆ D.X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ u => u.1

section
variable [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (w295602 D.n ℝ)}

theorem w309973 (B : D.Base 3 θ 𝒯) (hy : D.w676963 y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.w499379 i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem v092244 (ch : N.w722121) (w109143 : N.w781405) (B : D.Base 3 θ 𝒯) (hy : D.w676963 y) : ∃ (c₀ : κ) (r : ℂ),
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

theorem v954721 (w475049 : w810138.F.v952115) (B : D.Base 3 θ 𝒯) (hy : D.w676963 y) : ∃ W, w810138.F.w989219 D.X (w810138.F.w357546 θ) W ∧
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

theorem w167955 (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) (B : D.Base 3 θ 𝒯) (w352017 : w810138.F.w989219 D.X (w810138.F.w357546 θ) W)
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

theorem w058938 {n : ℕ} {x : w295602 n ℝ} (a : x ∈ w398963 (⊥ : w508236 n)) : x = 0 :=
  (Submodule.span_le (p := ⊥)).2 (Set.forall_mem_image.2 (by
    rintro _ rfl; exact funext fun _ => Rat.cast_zero)) a

theorem v413339 (ch : N.w722121) (w109143 : N.w781405) (al : w655437) (w595371 : w810138.F.w738794) (n1 : w810138.F.w966260) (B : D.Base 3 θ 𝒯) (hy : D.w676963 y)
    (w352017 : w810138.F.w989219 D.X (w810138.F.w357546 θ) W) (w926680 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < w810138.F.dim D.X (w810138.F.w357546 θ) W := by
  have w277002 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 w277002
  obtain ⟨no, -⟩ := w595371 _ _ _ _ _ B.model
  have nb : D.w496948 ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [w058938 (w663332 e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D 3 κ θ 𝒯 three_pos dvd_rfl B ⊥ (y 0) nb
  have w802905 : ∀ x ∈ w059429 (D.w499190 3) (D.v460018 ⊥ (y 0)), ∃ γ ∈ D.w499190 3, x = v089970 γ (y 0) := by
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
end

theorem w703522 (w924829 : F.w311857) {U : w508236 D.n} {x : w295602 D.n ℝ} (hU : D.w668408 U x) (hm : D.w457948 U x = D.sd x) :
    D.slice (D.v804134 x) x = D.slice U x := by
  have a := w924829 D _ _ (w405687 hU)
  have b := (w924829 D _ _ (w405687 a.2.2.2.2.1)).2.2.2.2.2.2.1
  have c : D.v804134 x ≤ U := sInf_le (s := {U | D.Sub U ∧ x ∈ w398963 U}) hU.2
  have d : D.slice (D.v804134 x) x ≤ D.slice U x := inf_le_inf_right _ (Submodule.span_mono (Set.image_mono c))
  exact Submodule.eq_of_le_of_finrank_eq d (b.trans (hm.symm.trans a.2.2.2.2.2.2.1.symm))

theorem v405800 (w924829 : F.w311857) (w811016 : F.w753698) (ch : N.w722121) (w109143 : N.w781405) (al : w655437) (as : w468798) (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115)
    (w595371 : w810138.F.w738794) (n1 : w810138.F.w966260) (t0 : F.w321718) (t1 : F.v999912) : F.w074002 := by
  rintro D _ κ _ θ 𝒯 M0 w654583 B rfl V U N v y w hV hy hw rk w579066 w573381 hU hm h
  replace t0 := t0 D 3 κ θ 𝒯 M0 w654583 B rfl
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
  obtain ⟨U', u1, w780697, w991243⟩ := as D 3 κ θ 𝒯 M0 w654583 B _ c₀ a1 c1
  have w080042 := t1 D U U' N v y' w' a1 hw rk w579066 w573381 hU u1 fun t ht => ⟨w780697 t ht, (h t ht).2⟩
  obtain ⟨W, w352017, w926680, w569026⟩ := v954721 w475049 B a1
  have w773159 := w991243 _ _ w080042 (w167955 w456038 w475049 w595371 B w352017 fun t ht => ⟨w926680 t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (w811016 D U' _).2 u1
  rw [w703522 w924829 hU hm] at s2
  obtain ⟨w624511, w886459⟩ := al D 3 κ θ 𝒯 M0 w654583 B _ _ (w405687 s1)
  obtain ⟨no, -⟩ := w595371 _ _ _ _ _ B.model
  refine ⟨W, w352017, w926680 0 (mem_ball_self one_pos), w569026 V hV fun t ht => (h t ht).1, v413339 ch w109143 al w595371 n1 B a1 w352017 w926680,
    fun x hx => ?_⟩
  have w392929 := w569026 _ w624511.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(w780697 t ht).1, w627527 le_sup_left (w780697 t ht).2⟩, (v834731 _).symm⟩) hx
  have w705478 := (t0.2 x (w877770 w352017.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, w392929⟩
  have w231367 := (n1 _ _ _ no).2.2.2.1 _ _ w705478
  have w372568 := (t0.2 _ hU.1).2.1
  rw [w886459] at w231367
  rw [w372568]
  omega

theorem w343162 (w924829 : F.w311857) (w497427 : F.w973823) (w811016 : F.w753698) (al : w655437) (re : w883958) (w233073 : w149537) (w222901 : w112019) (co : w859593)
    (t0 : F.w321718) (t2 : F.w074002) : w943397 := by
  intro D κ _ θ 𝒯 B V hV ε e0
  classical
  replace t0 := t0 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, w478944 (θ p) (θ q) → D.w245002 q ⊆ D.w245002 p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, w418514 (d ▸ (al D 3 κ θ 𝒯 three_pos dvd_rfl B U x (w405687 c)).1.1) w b e⟩
  obtain ⟨c, PP, c0, re⟩ := re D
  choose 𝒞 s1 s2 using fun P => w233073 D P c c0
  choose L w222901 using fun P => w222901 D P c c0
  choose C co using fun a => co D 3 κ θ 𝒯 three_pos dvd_rfl B a V (ε / 2) hV (half_pos e0)
  obtain ⟨K, K1, K2⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ P ∈ PP, L P ≤ K := (PP.finite_toSet.image L).bddAbove.elim fun K h =>
    ⟨max 1 K, le_max_left _ _, fun P u => le_max_of_le_right (h ⟨P, u, rfl⟩)⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset D.w498032, ∀ P ∈ PP, ∀ a ∈ 𝒞 P, a ∈ A := ⟨PP.biUnion fun P => (s1 P).toFinset,
    fun P u a w => Finset.mem_biUnion.2 ⟨P, u, (s1 P).mem_toFinset.2 w⟩⟩
  refine ⟨(∑ a ∈ A, C a) * K ^ (ε / 2), fun r T S T1 hS hp hc => ?_⟩
  have w074002 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  choose! q w087246 w105579 w358612 using fun p (u : p ∈ S) => show ∃ q, w478944 (θ p) (θ q) ∧ D.w245002 q = D.w245002 p ∧
      ∃ P ∈ PP, D.v035323 P c q by
    have a := w877770 hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (w203803 f)), P, d, e⟩
  choose! v w573381 using fun x (u : x ∈ S.image q) => show ∃ v : w427199 D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ a ∈ A, x ∈ a.set) ∧
      (∀ i j, |(v i j : ℝ)| ≤ K * T ^ 2) ∧ ∃ U N, D.w668408 U x ∧ D.w457948 U x = D.sd x ∧ D.v547096 U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, w560602⟩ := hS p u
    obtain ⟨P, w747348, w583709⟩ := w358612 p u
    rw [← w105579 p u] at a2 w560602
    obtain ⟨U, c1, c2, w915672⟩ := ((t0.2 _ w583709.1).2.2 N).1 w560602
    obtain ⟨v, d1, d2⟩ := w222901 P U _ N w583709 (w405687 c1) w915672
    exact ⟨v, ⟨w418514 hV a1 w583709.1 (w087246 p u), (t0.2 _ w583709.1).2.1.symm.trans a2, (s2 P _ w583709).imp fun a w =>
      ⟨hA P w747348 a w.1, w.2⟩⟩, fun i j => (d1 i j).trans (by have := K2 P w747348; gcongr), U, N, c1, c2, w915672.1, d2⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt (s := A) (f := fun a => C a * (K * T ^ 2) ^ (ε / 2))
    (g := fun a => (((S.image q).filter (· ∈ a.set)).card : ℝ)) (by
      rw [← Finset.sum_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← mul_assoc, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      refine hc.trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := w087246 p u
        obtain ⟨s', a', b'⟩ := w203803 (w087246 p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((w573381 x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', w838305, y, w, w223984, y2, rfl, w501625, w822701, w372155⟩ := co a _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, w560602⟩ := w573381 x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((w924829 D U x (w405687 a3)).2.2.2.2.2.2.2.2 N _ w560602 x a3.1).2 (w405687 a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, w560602, w531508⟩ := w573381 x' (Finset.mem_filter.1 w838305).1
  have w277002 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have w747348 := w784722 w924829 w497427 a3 (((w924829 D U _ (w405687 a3)).2.2.2.2.2.2.2.2 N _ w531508 _ (w223984.2.1 0 w277002)).1 (w501625 ▸ (w372155 0 w277002).2))
  obtain ⟨W, w630743, w367541, w030712⟩ := t2 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl V U N _ y w hV w223984 y2 w822701 w501625 w531508 (((w811016 D U _).1 a3).1 _ w747348)
    (((w497427 D U _ (w405687 a3)).1 _ w747348).2.trans (w560602.trans (a1.2.1.trans (w573381 _ x1).1.2.1.symm))) w372155
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at w367541 w030712
  exact ⟨p, u, W, w630743, w418514 w630743.1 w367541 (w877770 hV (hS p u).1) (w203803 (w087246 p u)), w105579 p u ▸ w030712⟩

end w581521.w747705
