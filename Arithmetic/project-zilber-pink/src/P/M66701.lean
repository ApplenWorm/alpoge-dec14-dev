import P.M19869

set_option autoImplicit false
noncomputable section
namespace w175273.w129794
open Matrix Complex w581521 Filter Topology w892357 w175273.L
open w810138 (w300491 w478944 w040329)
open w810138.w468798 (sym w074208 w574846 w809892 w016746 v017302 w927159)
open w228282 (co v708981 v918804 w340883 w476996 w833695 w982834)
open w228282.w468798 (w370598 w719675 w209270)
variable {g r M : ℕ} {B : w892357 g} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {W : Set (B.P r)} {G : v783488.w207321} {Φ : v783488.w541248 G → B.P r}

theorem w428981 (a : w481439) {A : Set ℂ} {T : ℂ → w300491 (g + r)} (m : ∀ u ∈ v017302, T u ∈ w982834 g r) (h : w829812 (ex A) T)
    (j : w829812 (ex A) fun u => v708981 (w040329 (v918804 (T u)))) : w829812 (ex A) fun u => w228282.w779923 (T u) := by
  have mu : ∀ {a b c : Type} [Fintype b] (P : Matrix a b ℝ) (Q : Matrix b c ℝ), v708981 (P * Q) = v708981 P * v708981 Q :=
    fun _ _ => Matrix.map_mul (f := ofRealHom)
  have w592866 : ∀ {a b : Type} (P Q : Matrix a b ℝ), v708981 (P - Q) = v708981 P - v708981 Q := fun _ _ => Matrix.ext fun _ _ => ofReal_sub _ _
  have z : w829812 (ex A) fun u => w476996 (T u) := .v152324 fun i j => h.w536605 _ _
  have z' : ∀ f : ℂ → ℝ, (∀ t, |f t| ≤ ‖t‖) → w829812 (ex A) fun u => v708981 (fromRows ((w476996 (T u)).map f) (0 : Matrix (Fin g) _ ℝ)) := fun f b =>
    .v152324 (Sum.rec (fun i j => w222813 (z.w536605 i j) fun u _ _ => (norm_real _).trans_le (b _)) fun i j => (ex A).zero_mem)
  have v : w829812 (ex A) fun u => v708981 (w340883 (T u)) := ((z' re abs_re_le_norm).v121055 (j.mul (z' im abs_im_le_norm))).w336717 fun u _ => by
    rw [← mu, ← w592866, w040329, fromBlocks_mul_fromRows]
    congr 1
    ext (i | i) k <;> simp [w340883, Matrix.mul_assoc]
  have v2 : w829812 (ex A) fun u => v708981 (w340883 (T u)).toRows₂ := .v152324 fun i j => v.w536605 (Sum.inr i) j
  have s : w829812 (ex A) fun u => w833695 (T u) := (w829812.v152324 fun i j => h.w536605 _ _).add (((v2.v159054.mul z).add (z.v159054.mul v2)).smul _)
  have w : w829812 (ex A) fun u => v708981 (w040329 (v918804 (T u)) * w340883 (T u)) := (j.mul v).w336717 fun u _ => mu _ _
  have b : w829812 (ex A) fun u => v708981 (w228282.w601501 (w340883 (T u)) (w040329 (v918804 (T u)) * w340883 (T u))) :=
    (((w.v159054.mul (.const (v708981 (J (Fin g) ℝ)))).mul v).v121055 ((v.v159054.mul (.const (v708981 (J (Fin g) ℝ)))).mul w)).w336717 fun u _ => by
      rw [w228282.w601501, w592866, mu _ (w340883 _), mu _ (J _ _), mu _ (_ * _), mu _ (J _ _)]; rfl
  have p := (v.smul I).v121055 w
  refine w829812.w336717 (.v152324 fun i k => ?_) fun u h => (a.l.w751528 g r _ (m u h)).2.2.1
  obtain ⟨i, rfl⟩ := (w228282.w694113 g r).surjective i
  obtain ⟨k, rfl⟩ := (w228282.w694113 g r).surjective k
  simp only [w228282.v602622, w228282.w683382, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  have c := (ex A).algebraMap_mem
  rcases i with i | i | i <;> rcases k with k | k | k
  exacts [j.w536605 i k, c _, p.w536605 i k, neg_mem ((p.v159054.mul (.const _)).w536605 i k), c _, ((s.smul _).v121055 (b.smul _)).w536605 i k, c _, c _, c _]

variable (θ Φ) in
structure Loc (c₀ : w228282.w247873 g r M × κ) (𝒰 : Finset (w228282.w247873 g r M × κ)) (U : v783488.w369767 G (Option (w228282.w247873 g r M × κ))) : Prop where
  top : U.Γ = ⊤
  om : U.Ω = G.X ∩ Φ ⁻¹' w370598 (B.X r) (w228768 (co M) θ) 𝒰
  x : U.x = fun v => w719675 (w228768 (co M) θ) c₀ 𝒰 (Φ v)
  w464246 : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v
  w131620 : U.Ω.Nonempty → ∃ P, v783488.w067645 U P
  conn : IsPreconnected U.Ω
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → Φ v' ∈ w059429 M {Φ v}
  w892324 : ∀ β, v783488.w840301 U β → (w829812 (ex v512875) fun u => (w228282.w779923 (Φ (β u)).1, v337716 (Φ (β u)).2)) ∧
    (∀ i j, (fun u => (Real.exp |(w833695 (Φ (β u)).1 i j).im| : ℂ)) ∈ ex v512875) ∧
    (fun u => (co M (Φ (β u)).1 c₀.1)⁻¹) ∈ ex v512875 ∧ (fun u => (θ (Φ (β u)).2 c₀.2)⁻¹) ∈ ex v512875
theorem w369028 {𝒯 w942810} (y : w037870) (w841755 : w228282.w521616 g r M 𝒯) (b : B.D.Base M θ w942810) {z z' : B.P r} (m : z ∈ B.X r) (h : z' ∈ w059429 M {z}) :
    w478944 (w228768 (co M) θ z) (w228768 (co M) θ z') ∧ w478944 (w228768 (co M) θ z') (w228768 (co M) θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  obtain ⟨s, s0, e⟩ := ((w841755.mem γ).1 u).2 _ m.1
  obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ ((((y.lv _ M).1 δ).1 v).1.2.le ⟨_, m.2, rfl⟩)).2 ⟨δ, v, rfl⟩
  refine ⟨⟨s * t, mul_ne_zero s0 t0, funext fun i => ?_⟩, s⁻¹ * t⁻¹, by simp [s0, t0], funext fun i => ?_⟩ <;>
    simp only [w228768, e, e', Pi.smul_apply, smul_eq_mul] <;> field_simp
theorem w405995 (a : w481439) (y : w037870) (w965372 : w048350) (M0 : 0 < M) {c w085098 w111452 𝒯} (w113447 : w228282.w767388 g M c w085098) (b : B.D.Base M θ w111452)
    (w097175 : w810138.F.v827334 (B.X r) (w228768 (co M) θ) 𝒯) {p} (w043532 : p ∈ B.X r) : ∃ c₀ 𝒰, c₀ ∈ 𝒰 ∧ p ∈ w370598 (B.X r) (w228768 (co M) θ) 𝒰 ∧
      ∀ W G Φ π, w141995 M W G Φ π → w810138.F.w989219 (B.X r) (w810138.F.w357546 (w228768 (co M) θ)) (w059429 M W) → ∃ U, Loc θ Φ c₀ 𝒰 U := by
  classical
  have w841755 := a.b.w860498 g r M c w085098 w113447
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (w097175.ne p w043532)
  obtain ⟨w044363, u₁⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ co M p.1 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  obtain ⟨w029693, w188269⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ θ p.2 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  have u : ∀ k, k ∈ w044363 ×ˢ w029693 ↔ w228768 (co M) θ p k ≠ 0 := fun k => by rw [Finset.mem_product, u₁, w188269, w228768, mul_ne_zero_iff]
  have c0 := (u c₀).2 n₀
  obtain ⟨c1, c2⟩ := Finset.mem_product.1 c0
  refine ⟨c₀, _, c0, ⟨w043532, Finset.prod_ne_zero_iff.2 fun k => (u k).1⟩, fun W G Φ π h w743629 => ?_⟩
  have X : ∀ v ∈ G.X, Φ v ∈ B.X r := fun v m => h.im.2 (h.im.1.le ⟨v, m, rfl⟩)
  have om : ∀ z, z ∈ w370598 (B.X r) (w228768 (co M) θ) (w044363 ×ˢ w029693) ↔ z.1 ∈ w370598 (w982834 g r) (co M) w044363 ∧ z.2 ∈ w370598 B.D.X θ w029693 := fun z => by
    simp only [w370598, Set.mem_ofPred, Finset.prod_ne_zero_iff, Finset.mem_product, w228768, mul_ne_zero_iff]
    exact ⟨fun m => ⟨⟨m.1.1, fun k i => (m.2 (k, c₀.2) ⟨i, c2⟩).1⟩, m.1.2, fun k i => (m.2 (c₀.1, k) ⟨c1, i⟩).2⟩,
      fun m => ⟨⟨m.1.1, m.2.1⟩, fun k i => ⟨m.1.2 _ i.1, m.2.2 _ i.2⟩⟩⟩
  have w641148 : w228282.w468798.w524132 w085098 w044363 := ⟨(w841755.off _ w043532.1).1.imp fun T i => ⟨i.1, fun k j => (u₁ _).2 (Finset.prod_ne_zero_iff.1 i.2 k j)⟩,
    fun o => ((w841755.off _ w043532.1).2 o).imp fun k => (u₁ _).2⟩
  obtain ⟨U₁, i₁, mu, -⟩ := (w965372.w204465 g r M c w085098 w113447).2 _ w641148 _ c1
  obtain ⟨C, hC⟩ := y.w589918 B.D
  obtain ⟨a', ρ, w418446, w193074, w583643, h₁, h₂⟩ := hC M
  obtain ⟨T, t1, t2⟩ := b.model.w344779 _ w043532.2
  obtain ⟨U₂, -, w630743, w367541, -⟩ := y.ub B.D C M a' ρ w418446 w193074 h₁ h₂ w583643 κ θ w111452 M0 b T t1 w029693
    (fun k j => (w188269 _).2 (Finset.prod_ne_zero_iff.1 t2 k j)) _ c2
  obtain ⟨Q₁, q₁⟩ := w583750 (.sectL _ c₀.2) (𝒰 := w044363 ×ˢ w029693) (𝒰' := w044363) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c2])
  obtain ⟨Q₂, q₂⟩ := w583750 (.sectR c₀.1 _) (𝒰 := w044363 ×ˢ w029693) (𝒰' := w029693) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c1])
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) C
  have e1 := fun v m => w809892 (X v m).1.1
  have e2 := fun v m => C.bij.2 _ (X v m).2
  have a1 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => w074208 (Φ v).1) v ∧ AnalyticAt ℂ (fun v => C.cd (Φ v).2) v := fun v m =>
    ⟨((L₁.analyticAt _).comp (h.w464246 v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).1),
      ((L₂.analyticAt _).comp (h.w464246 v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).2.1)⟩
  have w464246 : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v := fun v m => by
    obtain ⟨-, -, 𝓗, H, -, -, H', -⟩ := a.w382937 g r
    obtain ⟨w448061, -, -, -, H''⟩ := y.mod B.D C
    exact ⟨fun k => ((((H _).1 (H' M k)).1 _ ((e1 v m).symm.subst (motive := (· ∈ w982834 g r)) (X v m).1)).comp
      (f := fun v => w074208 (Φ v).1) (a1 v m).1).congr ((G.op.eventually_mem m).mono fun v m => congrArg (co M · k) (e1 v m)), fun i =>
      (((H'' _).1 (b.w499379 i).1 _ (e2 v m).1).comp (f := fun v => C.cd (Φ v).2) (a1 v m).2).congr
        ((G.op.eventually_mem m).mono fun v m => congrArg (θ · i) (e2 v m).2.1)⟩
  have a2 : ∀ k, ∀ v ∈ G.X, AnalyticAt ℂ (fun v => w228768 (co M) θ (Φ v) k) v := fun k v m => ((w464246 v m).1 k.1).mul ((w464246 v m).2 k.2)
  have a3 : AnalyticOnNhd ℂ (fun v => ∏ k ∈ w044363 ×ˢ w029693, w228768 (co M) θ (Φ v) k) G.X := fun v m =>
    Finset.analyticAt_fun_prod _ fun k _ => a2 k v m
  generalize w044363 ×ˢ w029693 = 𝒰 at *
  set Ω := G.X ∩ Φ ⁻¹' w370598 (B.X r) (w228768 (co M) θ) 𝒰
  have o : IsOpen Ω := isOpen_iff_mem_nhds.2 fun v m => ((G.op.eventually_mem m.1).and
    ((a3 v m.1).continuousAt.eventually_ne m.2.2)).mono fun v m => ⟨m.1, X v m.1, m.2⟩
  have n := fun v (m : v ∈ Ω) => Finset.prod_ne_zero_iff.1 m.2.2 _ c0
  have w560602 : AnalyticOnNhd ℂ (fun v => w719675 (w228768 (co M) θ) c₀ 𝒰 (Φ v)) Ω := fun v m => analyticAt_pi_iff.2 (Option.rec
    (((a2 _ v m.1).pow _).div (a3 v m.1) m.2.2) fun k => (a2 k v m.1).div (a2 _ v m.1) (n v m))
  have f1 : ∀ v ∈ Ω, w074208 (Φ v).1 ∈ U₁.Ω ∧ U₁.x (w074208 (Φ v).1) = fun o => MvPolynomial.eval (w719675 (w228768 (co M) θ) c₀ 𝒰 (Φ v)) (Q₁ o) :=
    fun v m => by
      simp only [i₁.2.1, i₁.2.2, Set.mem_preimage, e1 v m.1]
      exact ⟨((om _).1 m.2).1, q₁ _ _ _ _ _ _ _ (θ (Φ v).2 c₀.2) c1 (fun _ => rfl) m.2.2⟩
  have f2 : ∀ v ∈ Ω, C.cd (Φ v).2 ∈ U₂.Ω ∧ U₂.x (C.cd (Φ v).2) = fun o => MvPolynomial.eval (w719675 (w228768 (co M) θ) c₀ 𝒰 (Φ v)) (Q₂ o) :=
    fun v m => by
      simp only [w630743, w367541, Set.mem_inter_iff, Set.mem_preimage, (e2 v m.1).2.1]
      exact ⟨⟨(e2 v m.1).1, ((om _).1 m.2).2⟩, q₂ _ _ _ _ _ _ _ _ c2 (fun k => mul_comm (co M (Φ v).1 c₀.1) (θ (Φ v).2 k)) m.2.2⟩
  have pa := fun z m z' i => w209270 c₀ 𝒰 (w369028 y w841755 b (z := z) (z' := z') m i).1
  refine ⟨⟨⊤, Ω, _, o, fun _ _ _ m => m.1, fun γ _ v m => ?g1, w560602, fun v m => ?g2, fun K k => ?w731638⟩,
    rfl, rfl, rfl, w464246, fun ne => ?w969539, ?w120277, fun v m v' m' e => ?w393090, fun β xl => ?w002667⟩
  case g1 =>
    have i := (((v783488.w345179 G v).2 γ m.1).2.2.2 1).1
    have j := ((h.w370625 _).1 ⟨γ, rfl⟩).1
    have := pa _ m.2.1 _ ⟨_, j.1, _, j.2, _, rfl, (h.w464246 v m.1).2.2 γ⟩
    exact ⟨⟨i, X _ i, this.1 m.2.2⟩, this.2⟩
  case g2 =>
    have d := fun k => (analyticAt_pi_iff.1 (w560602 v m) k).differentiableAt
    obtain ⟨f, hf⟩ := w228282.w468798.w872726 (fun k => (fderiv ℂ (fun v => w719675 (w228768 (co M) θ) c₀ 𝒰 (Φ v) k) v).toLinearMap)
      fun z e => (h.w464246 v m.1).2.1 (by
        replace e : fderiv ℂ (fun v => w719675 (w228768 (co M) θ) c₀ 𝒰 (Φ v)) v z = 0 := by rw [fderiv_pi d]; exact funext e
        rw [((R.hasFDerivAt.comp v ((a1 v m.1).1.differentiableAt.hasFDerivAt.prodMk (a1 v m.1).2.differentiableAt.hasFDerivAt)
          ).congr_of_eventuallyEq ((G.op.eventually_mem m.1).mono fun v m => (s _ (X v m)).2.2.symm)).fderiv, map_zero]
        exact (congrArg R (Prod.ext (w833574 (w560602 v m) (a1 v m.1).1 (U₁.w464246 _ (f1 v m).1) ((o.eventually_mem m).mono fun v m => (f1 v m).2)
          (U₁.w729444 _ (f1 v m).1) e) (w833574 (w560602 v m) (a1 v m.1).2 (U₂.w464246 _ (f2 v m).1) ((o.eventually_mem m).mono fun v m => (f2 v m).2)
            (U₂.w729444 _ (f2 v m).1) e))).trans R.map_zero)
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => d (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z e => hf z (congrFun e)
  case w731638 =>
    obtain ⟨K₁, w456038, w475049, w303567⟩ := U₁.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₁ o)))
    obtain ⟨K₂, l1, w079641, w166225⟩ := U₂.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₂ o)))
    have i : (sym '' K₁) ×ˢ (C.pt '' K₂) ⊆ w370598 (B.X r) (w228768 (co M) θ) 𝒰 := fun z ⟨⟨_, i, e⟩, _, j, e'⟩ =>
      (om z).2 ⟨e ▸ i₁.2.1.le (w456038 i), e' ▸ (w630743.le (l1 j)).2⟩
    obtain ⟨K', m1, w066881, w894543⟩ := h.w749805 _ (fun z m => (i m).1) ((w475049.image w574846.continuous_of_finiteDimensional).prod
      (w079641.image_of_continuousOn (C.w464246.1.continuousOn.mono fun v m => (w630743.le (l1 m)).1)))
    refine ⟨K', fun v m => ?_, w066881, fun v m e => ?_⟩
    · obtain ⟨m, γ, u, δ, w, z, j, e⟩ := m1 m
      exact ⟨m, X v m, (pa z (i j).1 _ ⟨γ, u, δ, w, z, rfl, e⟩).1 (i j).2⟩
    · obtain ⟨γ, u, j⟩ := w303567 _ (f1 v m).1 ⟨_, e, (f1 v m).2.symm⟩
      obtain ⟨δ, -, j'⟩ := w166225 _ (f2 v m).1 ⟨_, e, (f2 v m).2.symm⟩
      refine (w894543 v m.1 γ (i₁.1.le u) δ.1 δ.2 ⟨⟨_, j, ?_⟩, _, j', ?_⟩).imp fun _ i => ⟨trivial, i⟩
      · exact ((w965372.w367541 _ _).2 γ (U₁.w795163 γ u _ (f1 v m).1)).2.1.trans (congrArg _ (e1 v m.1))
      · exact ((congrArg _ (v783488.w300216 δ (e2 v m.1).1)).trans (w583643.v749107 δ (e2 v m.1).1)).trans (congrArg _ (e2 v m.1).2.1)
  case w969539 =>
    obtain ⟨v₀, m₀⟩ := ne
    obtain ⟨T, t1, t2⟩ := w097175.w344779 p w043532
    obtain ⟨P, p1, p2, w042049⟩ := (w228282.w468798.w946970 _ _ (B.X r) (w228768 (co M) θ) 𝒰 c₀ c0).2 (fun x e => w097175.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 e _ c0⟩) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun k i =>
        Finset.prod_ne_zero_iff.1 e _ ((u k).2 (Finset.prod_ne_zero_iff.1 t2 k i))⟩) _ w743629
      ⟨_, w884074 (h.im.1.le ⟨v₀, m₀.1, rfl⟩), m₀.2⟩
    refine ⟨P, p1, Set.ext fun x => ⟨fun i => ?_, fun ⟨v, m, e⟩ => e ▸ (w042049 _ m.2).2 (w884074 (h.im.1.le ⟨v, m.1, rfl⟩))⟩⟩
    obtain ⟨z, m, rfl⟩ := p2 i
    obtain ⟨γ, u, δ, w, z', j, e⟩ := (w042049 z m).1 i
    obtain ⟨v, j', rfl⟩ := h.im.1.ge j
    have := w209270 c₀ 𝒰 (w369028 y w841755 b (X v j') ⟨γ, u, δ, w, _, rfl, e⟩).2
    exact ⟨v, ⟨j', X v j', this.1 m.2⟩, this.2⟩
  case w120277 =>
    convert w228282.w468798.P.w666817 _ _ _ G.op h.w026007 a3 using 1
    exact Set.ext fun v => and_congr_right fun m => and_iff_right (X v m)
  case w393090 =>
    have i := fun k => (div_eq_div_iff (n v m) (n v' m')).1 (congrFun e (some k))
    obtain ⟨n1, w570428⟩ := mul_ne_zero_iff.1 (n v m)
    obtain ⟨w074350, w809400⟩ := mul_ne_zero_iff.1 (n v' m')
    obtain ⟨γ, u, e⟩ := w841755.sep _ m.2.1.1 _ m'.2.1.1 ⟨_, div_ne_zero w074350 n1, funext fun k => by
      have := i (k, c₀.2); simp only [w228768, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    obtain ⟨δ, w, e'⟩ := (b.sep _ m.2.1.2 _ m'.2.1.2).1 ⟨_, div_ne_zero w809400 w570428, funext fun k => by
      have := i (c₀.1, k); simp only [w228768, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    exact ⟨γ, u, δ, w, _, rfl, Prod.ext e e'⟩
  case w002667 =>
    obtain ⟨w747348, w583709, t, w462446⟩ := xl
    have d1 : AnalyticOnNhd ℂ (fun u => w074208 (Φ (β u)).1) v017302 := fun u m => (a1 _ (w583709 m).1).1.comp (w747348 u m)
    obtain ⟨t', -, w810668⟩ := w137573.2 fun o => w071318 (w137573.1 (w659246 (A := v017302) fun u m _ =>
      ((norm_real _).trans (norm_norm _)).trans_le (w462446 u m))) (Q₁ o)
    have xl : w228282.w468798.w840301 U₁ fun u => w074208 (Φ (β u)).1 := ⟨d1, fun u m => (f1 _ (w583709 m)).1, t', fun u m =>
      (f1 _ (w583709 m)).2 ▸ ((norm_real _).trans (norm_norm _)).symm.trans_le (w810668 u m m)⟩
    obtain ⟨t1, -, s1⟩ := w965372.w892324 g r _ U₁ mu _ xl
    obtain ⟨𝓜, -, s2, w624511, -⟩ := w965372.w605206 g r M c w085098 w113447 _ w641148 _ c1 U₁ i₁ mu
    have w694113 := fun u (m : u ∈ v017302) => w809892 (A := v918804 (Φ (β u)).1) (w583709 m).2.1.1.2.1
    obtain ⟨t2, w886459⟩ := w965372.w537604 g (fun u => w074208 (v918804 (Φ (β u)).1)) (fun u m => analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1
      ((h.w464246 _ (w583709 m).1).1.comp (w747348 u m)) (Sum.inl (_, _))) fun u m => (w694113 u m).symm.subst (motive := (· ∈ w810138.w499241 g)) (w583709 m).2.1.1.2
    obtain ⟨w823203, k, w407511⟩ := y.w480093 B.D (fun u => (Φ (β u)).2) (fun u m => (w583709 m).2.1.2) fun u m => analyticAt_pi_iff.2 fun i =>
      analyticAt_pi_iff.1 ((h.w464246 _ (w583709 m).1).1.comp (w747348 u m)) (Sum.inr i)
    have w488808 : ∀ (t : ℝ) (k : ℕ), (fun u => ((t * w927159 u ^ k : ℝ) : ℂ)) ∈ ex v512875 := fun t k => by
      simp only [ofReal_mul, ofReal_pow]; exact (ex v512875).smul_mem (pow_mem w320178 k) (t : ℂ)
    obtain ⟨-, w748634, k', w215507⟩ := b.w499379 c₀.2
    refine ⟨(((w428981 a (fun u m => (w583709 m).2.1.1) (((w829812.v361912 fun p => .v376620 (w886627.2 ⟨t1, fun u i j => (s1 u i j).2.1 p⟩)).v957874 w574846).w336717
      fun u m => (e1 _ (w583709 m).1).symm) (.v152324 fun i j => w359866 (w488808 t2 1) fun u _ m => (norm_real _).trans_le ?_)).v957874 (.inl ℂ _ _)).add
        ((w829812.v361912 fun i => .v376620 (w359866 (w488808 w823203 k) fun u _ m => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (w407511 u m)))).v957874
          (.inr ℂ _ _))).w336717 fun u _ => Prod.ext (add_zero _).symm (zero_add _).symm, fun i j => w659246 (C := t1) fun u m m' => ?_,
      w222813 (w886627.2 ((w624511 _ (s2 _ c1)).1 _ xl)) fun u _ m => by simp only [e1 _ (w583709 m).1, le_refl], w239663 w965372.w303567 (C := |w748634| * (1 + |w823203|) ^ k') (c := k * k')
        (fun u m => (((w464246 _ (w583709 m).1).2 _).comp (w747348 u m)).differentiableAt.differentiableWithinAt)
        (fun u m => right_ne_zero_of_mul (n _ (w583709 m))) fun u m => (w215507 _ (w583709 m).2.1.2).trans ?_⟩
    · rw [pow_one, ← w694113 u m]; exact (w886459 u m).2 i j
    · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← e1 _ (w583709 m').1]; exact (s1 u m.1 m.2).2.2 i j
    · have i : 1 ≤ w927159 u ^ k := one_le_pow₀ (by
        rw [w927159, le_div_iff₀ m, Complex.sq_norm, normSq_apply]; simp; nlinarith [mul_self_nonneg u.re, show 0 < u.im from m])
      rw [pow_mul, mul_assoc, ← mul_pow, add_mul, one_mul]
      exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (add_le_add i ((w407511 u m).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans i)))) _) (by positivity) (abs_nonneg _)
end w175273.w129794
