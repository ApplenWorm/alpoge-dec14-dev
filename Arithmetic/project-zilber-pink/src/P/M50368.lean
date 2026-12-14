import P.M45324

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset Complex Filter Topology w581521.L
open w240050 (w151962)
open w933418 (v083616 v088177)
open w397618 (w340002 w534253 w057085)
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {n N : ℕ} {c : v405338 μ n} {T : w534253} {o : w057085 T D} {m : T.w558391} {ψ : T.F →+* μ.M} {x : T.X}

theorem w781586 (o : w057085 T D) (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem w747505 (a : v204123 m n) (h : T.ev x a.u ≠ 0) : a.w231743 x :=
  let ⟨_, _, _, e, _⟩ := a.hu.2
  left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [e, map_mul, map_mul] at h))
theorem w310433 (a : v204123 m n) : a.u ∈ T.v062926 m.Γ := by
  obtain ⟨k, -, u, e, s⟩ := a.hu.2
  have z := fun i => Algebra.subset_adjoin (R := w340002) (Set.mem_range_self (f := m.z) i)
  have l := s.trans ((Subring.closure_le (t := (Algebra.adjoin w340002 (Set.range m.z)).toSubring)).2 (by
    rintro _ (⟨q, -, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ q, z i]))
  exact (m.full _).2 (e ▸ mul_mem (mul_mem (mul_mem (z _) (l (.inr rfl))) (prod_mem fun i _ => pow_mem (z i) _)) (l (.inl rfl)))
theorem w390841 (w265582 : w758121 μ o m ψ) {a : v204123 m n} {ε} (h : a.w588642 x ε) (f : a.A) : w820043 μ (o.pr x) (ψ f) (ε f) :=
  (w265582.val _ _ _).1 (v584202 (h.2 f))
theorem w615513 (K : w151962 D) (o : w057085 T D) {j : ℕ} {u : T.R} (h : T.v593690 j u) : ContinuousOn (fun y => T.ev (o.sec y) u) D.X := by
  obtain ⟨A, a, f⟩ := T.w955998 u
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact w964983.P.w054161 K.tow122178 ((o.w357546 M j _ p).2 ⟨1, fun _ => 1, fun _ => u, fun _ => ⟨h, fun g γ r e => f g (q g γ r e)⟩,
    fun y _ => by simp⟩).1.1
theorem w870217 (K : w151962 D) {w : ℂ → w295602 D.n ℝ} (h : D.w676963 w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (fun z => K.cd (w z)) z ∧ ∀ᶠ z' in 𝓝 z, w z' = K.pt (K.cd (w z')) :=
  have o := Metric.isOpen_ball.eventually_mem hz
  ⟨(K.A.mulVecLin.toContinuousLinearMap.differentiableAt.comp z (differentiableAt_pi.2 fun i => (h.1 i).differentiableAt o)
    ).congr_of_eventuallyEq (o.mono fun z p => ((congrArg (K.A *ᵥ ·) (K.bij.2 _ (h.2.1 z p)).2.2.symm).trans (by
      simp only [mulVec_mulVec, K.w085426.1, one_mulVec])).symm), o.mono fun z p => (K.bij.2 _ (h.2.1 z p)).2.1.symm⟩
theorem w969316 {w : ℂ → w295602 D.n ℝ} (h : D.w676963 w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (r : c.w799124 (w z)) {a : μ.M}
    (p : a ∈ μ.O (w z)) : HasDerivAt (fun z => μ.val (w z) a)
      (∑ j, deriv (fun z => μ.val (w z) (c.t j)) z * μ.val (w z) (c.δ j a)) z := by
  obtain ⟨d, e⟩ := w870217 K h hz
  have k : ∀ a ∈ μ.O (w z), HasDerivAt (fun z => μ.val (w z) a) (μ.val (w z) (μ.ξ (K.B *ᵥ deriv (fun z => K.cd (w z)) z) a)) z :=
    fun a p => by
      obtain ⟨-, -, -, q, -, f⟩ := (μ.hom _ r.1).2.2.2 a p
      have := ((w240050.Ab.w821142 K.tow122178 r.1).1 q).differentiableAt.hasFDerivAt.comp_hasDerivAt z d.hasDerivAt
      exact (this.congr_of_eventuallyEq (e.mono fun z q => congrArg (μ.val · a) q)).congr_deriv (f _)
  simp only [fun j => (k _ (r.2 j).1).deriv]
  exact (k a p).congr_deriv ((congrArg _ (c.ch _ a)).trans
    (w820043.v078602 r.1 (fun j => w820043.mul r.1 ⟨w320728 r.1 (r.2 j).1 _, rfl⟩ ⟨(r.2 j).2 a p, rfl⟩) univ).2)

variable (o ψ) in
structure w704127 (a : v204123 m n) (P : w544874 a.A N n) (c : v405338 μ n) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  ok : P.v364617
  w994966 : a.v753664 P
  co : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)
  w510753 : ∀ x, a.w231743 x → c.w799124 (o.pr x)
  re : Real c P (ψ.comp a.A.subtype) 𝓔

theorem w532320 (w408590 : w299484) (va : w026662) (pt : w188430) (hk : w804156) (w265582 : w758121 μ o m ψ) {a a' : v204123 m n} {P P' c' 𝓔 w680863} (h : w704127 (N := N) o ψ a P c 𝓔)
    (h' : w704127 (N := N) o ψ a' P' c' w680863) (g : T.G) (π) (p : w497977 g π) : ∃ e, P.v838904 a.A.subtype P' (π.comp a'.A.subtype) a.d e ∧
      ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) a'.u ≠ 0 → ∃ e₀ : w427199 N ℂ, (∀ i j, Val ⊥ x (e i j) (e₀ i j)) ∧
        w680863.map (μ.val (o.pr (g • x))) * v083616 (o.mat g) = e₀ * 𝓔.map (μ.val (o.pr x)) := by
  obtain ⟨π', p1, p2⟩ := w265582.pull g π p
  obtain ⟨e, e1, e2⟩ := hk T D o m K μ ψ N n a.tow688233 a'.tow688233 c c' _ _ P P' 𝓔 w680863 g π π' w265582 h.ok h'.ok h.w994966 h'.w994966
    (fun b f => ⟨(h.co b).2 f, (h'.co b).2 f⟩) h.re h'.re p p1 p2
  refine ⟨e, e1, fun x u u' => ?_⟩
  have r := h.w510753 x (w747505 a u)
  have r' := h'.w510753 _ (w747505 a' u')
  obtain ⟨ε, t⟩ := (((pt T m n).1 a).2.1 x u).imp fun _ => w390841 w265582
  obtain ⟨ε', t'⟩ := (((pt T m n).1 a').2.1 _ u').imp fun _ => w390841 w265582
  rw [o.eqv] at r' t' ⊢
  have w517237 := fun y {B : Subring T.F} {P : w544874 B N n} {c : v405338 μ n} {𝓔} {ε : B →+* ℂ} ok re (r : c.w799124 y)
    (v : ∀ f : B, w820043 μ y (ψ f) (ε f)) =>
    w956104 (φ := ψ.comp B.subtype) (𝓔 := 𝓔) (P := P) ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩,
      fun _ => zero_mem _⟩ (fun a _ b k => mul_mem (v a).1 (b k)) (w616247 r)
  have pl := fun a => (p1 a).2 _ r.1
  choose f hf using fun i => w212521 va p (a.t i)
  have j : ∀ i j, ψ (π (a'.d j (f i))) = (pull c' (w653165 g) p1).δ j (c.t i) := fun i j => by
    rw [p2, (h'.co j).2, ← (h.co i).1, ← hf, p2]; exact (w774783 _ _).symm
  have s := (w408590 N n _ _ _ P P' _ _ _ e (of fun i j => π (a'.d j (f i))) h.ok h'.ok e1 (map_injective ψ.injective (by
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), ← w450195 c (pull c' (w653165 g) p1)]
    exact congrArg₂ _ (Matrix.ext fun b i => ((h.co i).2 _).trans (congrArg _ ((p2 _).trans (congrArg π' (h'.re.co b).1))))
      (Matrix.ext j)))).2 ((μ.O (o.pr x)).toSubring.comap ψ) (by rintro _ ⟨f, rfl⟩; exact (t f).1)
    (by rintro _ ⟨f, rfl⟩; exact (congrArg (· ∈ μ.O _) (p2 f)).mpr ((pl _).1.2 (t' f).1))
    (fun i f q => (congrArg (· ∈ μ.O _) ((h.co i).2 f)).mpr ((r.2 i).2 _ q))
    fun i k => (congrArg (· ∈ μ.O _) (j i k)).mpr (((w936666 c' _ p1 r.1 r').2 k).2 _ (r.2 i).1)
  exact ⟨(e.map ψ).map (μ.val (o.pr x)), fun i j => (w265582.val _ _ _).2 ⟨(s i j).1, rfl⟩, Matrix.ext fun i k =>
    (w445168.mul r.1 (S := w680863.map π') (fun i k => have q := (pl _).1.2 (w517237 _ h'.ok h'.re r' t' i k); ⟨q, (pl _).2 q⟩)
      (.const r.1 _) i k).2.symm.trans ((congrArg (fun M => μ.val _ (M i k)) e2).trans (w445168.mul r.1 (S := e.map ψ)
        (fun i j => ⟨(s i j).1, rfl⟩) (fun i k => ⟨w517237 _ h.ok h.re r t i k, rfl⟩) i k).2)⟩

theorem w431114 {s : v088177} (w451517 : (w825663 s.L ℚ).det ≠ 0) {A : Type} [CommRing A] {P : w544874 A s.N n} {ε : A →+* ℂ} {g : w427199 s.N ℂ}
    (gi : w452882 P ε g) (al : ∀ a, IsAlgebraic ℚ (ε a)) {z : w295602 s.N ℂ} {e : w427199 s.N ℂ} (ae : ∀ i j, IsAlgebraic ℚ (e i j))
    (Q : Polynomial ℚ) (h : P.ad ε z = Polynomial.aeval e Q) (i : Fin s.N) : IsAlgebraic ℚ (z i) := by
  obtain ⟨l, w702372, l1⟩ := w872357
  let e₁ : w427199 s.N w340002 := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (ae i j)⟩
  have q : Polynomial.aeval e Q = w340002.val.mapMatrix (Polynomial.aeval e₁ Q) := Polynomial.aeval_algHom_apply w340002.val.mapMatrix e₁ Q
  have z0 : P.ad ε (l ∘ z) = 0 := Matrix.ext fun p r => Eq.trans (by
    simp only [w544874.ad, v654344, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, mul_comm (z _), l1 _ _ (al _),
      Function.comp_apply, mul_comm (l _)]) ((congrArg (fun M => l (M p r)) (h.trans q)).trans
        ((w702372 _).2 (mem_algebraicClosure_iff.1 (Subtype.property _))))
  have := gi.2.1 (l ∘ z)
  rw [z0, mul_zero, eq_comm, gi.1.mul_left_eq_zero, ← w611040 (L := s.L)] at this
  have k : ∀ (S : Type) [CommRing S], (w825663 s.L S).det = ((w825663 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (w825663 s.L ℤ)).symm
  exact (w702372 _).1 (congrFun (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 gi.1).ne_zero
    (w046210 (Ne.isUnit (k ℂ ▸ Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (k ℚ ▸ w451517)))) this)) i)

theorem w136491 : w803361 := fun c2 el w408590 w398810 fs va w057762 pt w470490 ln w902116 sp fr ta hk T D o C m is => by
  classical
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := w470490 D K
  obtain ⟨ψ, w265582⟩ := ln T D o C m is K μ
  obtain ⟨s, l, H, ν, 𝒬, E₀, sh, w296653⟩ := sp D
  suffices ∀ x, ∃ a : v930451 o m H 𝒬 E₀, T.ev x a.u ≠ 0 ∧ ∃ c 𝓔, w704127 o ψ a.tov204123 a.P c 𝓔 ∧ a.E = fun y => 𝓔.map (μ.val y) by
    choose a a1 c 𝓔 a2 a3 using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨w310433 _, a1 x⟩
    exact ⟨s, l, H, ν, 𝒬, E₀, r, fun i => a (x i), sh, w265582.cm, fun i j g π p => by
      simpa only [a3] using w532320 w408590 va pt hk w265582 (a2 (x i)) (a2 (x j)) g π p, h⟩
  intro x
  obtain ⟨a₀, w273546⟩ := ((va T).2.2 m s.m).1 (w296653.1.trans o.can.2.symm) x
  obtain ⟨c, hc, w510753⟩ := w265582.co _ a₀
  obtain ⟨L, w060990, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, 𝓔, w556616, hs, w733923⟩ := w902116 T D o m K μ ψ _ a₀ c x L w265582 hc w510753 w273546 hL s E₀ w296653
  obtain ⟨τ, w523274⟩ := ta D s l H ν 𝒬 E₀ sh w296653 T o m K μ ψ a₀ c x L P₀ 𝓔 w265582 w510753 w273546 hL w556616 w733923
  obtain ⟨S, hS⟩ := w398810 _ _ L { P₀ with τ := τ } 𝒬 ⟨w556616.1, w556616.2, w556616.3, w556616.4, w556616.5, w556616.6, w556616.7⟩
  obtain ⟨a, rfl, w766109, w536034⟩ := w057762 T m _ a₀ x (S.image Subtype.val) w273546 fun f p => by
    obtain ⟨f, -, rfl⟩ := mem_image.1 p; exact (hL _).1 f.2
  obtain ⟨w785716, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x w766109).choose_spec.2 ⟨f, p⟩⟩
  obtain ⟨P, ok, up⟩ := hS a.A (Subring.inclusion le) (Subring.inclusion_injective le)
    (fun f p => ⟨⟨f, w536034 _ (mem_image_of_mem _ p)⟩, rfl⟩) fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩
  have dt : w704127 o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, w510753,
    (w638031 (φ := ψ.comp L.subtype) up ⟨w733923.1, w733923.2⟩ :)⟩
  have w801325 : w257410 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← w523274 Q q, show τ Q = _ from up.2.2.2.1 Q q, ← w092143 (ψ.comp L.subtype), MvPolynomial.map_map, w092143]; rfl
  have f := fun x ε (h : a.w588642 x ε) => fr D s l H ν 𝒬 E₀ sh w296653 K μ c a.A P _ 𝓔 _ ε ok dt.re (w510753 x (w747505 a h.1)) (w390841 w265582 h)
  have iso : ∀ x ε, a.w588642 x ε → ∃ g, v463352 P 𝒬 ε g := fun x ε h =>
    let ⟨_, ⟨g, k, p, gi, e⟩, q⟩ := f x ε h; ⟨g, ((q g gi).2 w801325).2 ⟨k, p, e⟩⟩
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  have : CharZero a.A := (ψ.comp a.A.subtype).charZero
  refine ⟨⟨a, P, ⟨ok, dt.w994966, fs s l H ν 𝒬 a.A P sh ok fun ε => ?_⟩, fun y => 𝓔.map (μ.val y), fun x ε h => ⟨iso x ε h,
    fun g gi => ((f x ε h).2.2 g gi).imp_right fun q => (q w801325).1, fun γ p => ?_, fun w412269 z hd => ?_⟩, fun x w u w661122 w579066 => ?_⟩,
    w766109, c, 𝓔, dt, rfl⟩
  · obtain ⟨σ, x, h⟩ := al (fun z => w766109 (by rw [z, map_zero])) ε
    obtain ⟨g, g1, g2⟩ := iso x _ h
    have e : σ.symm.toRingHom.comp (σ.toRingHom.comp ε) = ε := RingHom.ext fun _ => σ.symm_apply_apply _
    exact ⟨_, e ▸ w884072 g1 σ.symm.toRingHom, fun Q q => by
      rw [RingHom.ext_int (Int.castRingHom ℂ) (σ.symm.toRingHom.comp (Int.castRingHom ℂ)), ← w388901, g2 Q q,
        MvPolynomial.map_map, e]⟩
  · obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨e, e1, e2⟩ := w532320 w408590 va pt hk w265582 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (w310433 a γ p ▸ (T.w231077 γ a.u x).trans_ne h.1)
    rw [show π.comp a.A.subtype = a.A.subtype from RingHom.ext fun f => w995280 q p (h.2 f)] at e1
    have j : ∀ i b, a.d i (a.A.subtype (P.t b)) = if i = b then 1 else 0 := fun i b =>
      (congrArg _ (dt.w994966 b).1).trans ((a.ht b).2 i)
    have j' : (of fun b i => a.d i (a.A.subtype (P.t b))) = 1 := Matrix.ext fun b i =>
      (j i b).trans (by rw [one_apply]; exact if_congr eq_comm rfl rfl)
    obtain rfl := (w408590 _ _ _ _ _ P P _ _ _ e 1 ok ok e1 (by rw [j', mul_one])).1 1 ⟨e1.ext, ⟨isUnit_one, fun x => by simp⟩, by simp,
      fun i => by
        rw [show (1 : w427199 s.N T.F).map (a.d i) = 0 from Matrix.ext fun p q => by simp [one_apply, apply_ite (a.d i)], zero_add,
          one_mul, mul_one, w544874.v748064]
        simp only [j, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true],
      by rw [j', Matrix.mul_one, Matrix.one_mul]⟩
    rw [t, show e₀ = 1 from Matrix.ext fun i j => ((w265582.val _ _ _).1 (v i j)).2.symm.trans ((congrArg (fun M => μ.val _ (M i j))
      (Matrix.map_one ψ (map_zero _) (map_one _))).trans (w445168.v122109 (w781586 o x) i j).2), Matrix.one_mul]
  · obtain ⟨α, Q, a1, a2, -, a3⟩ := el D _ (w781586 o x) z hd
    obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (w356084 a1)
    have e := (o.eqv γ x).trans a2
    obtain ⟨π, q, -⟩ := (va T).2.1 γ
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 e.symm
    obtain ⟨_, -, e2⟩ := w532320 w408590 va pt hk w265582 dt dt γ π q
    obtain ⟨e₀, v, t⟩ := e2 x h.1 (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) h.1))
    obtain ⟨g, gi, -⟩ := iso x ε h
    obtain ⟨rk, lm, -⟩ := ((f x ε h).2.2 g gi).1
    obtain ⟨Y, hY⟩ := v453422 rk
    rw [e] at t
    beta_reduce
    generalize 𝓔.map (μ.val (o.pr x)) = V at t lm hY
    have w857491 : ∀ Q : Polynomial ℚ, V * v083616 (Polynomial.aeval (o.mat γ) Q) = Polynomial.aeval e₀ Q * V := fun Q => by
      rw [show v083616 _ = _ from (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix (o.mat γ) Q).symm]
      induction Q using Polynomial.induction_on with
      | C r => simp [Algebra.algebraMap_eq_smul_one]
      | add p q a b => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, b]
      | monomial k r a =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mul_assoc, a,
          Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg _ t
    refine w431114 (sh.w739279.1 ▸ sh.w739279.2.1.w825663) gi (fun f => w412269 _ _ (v584202 (h.2 f))) (fun i j => w412269 _ _ (v i j)) Q
      (gi.1.mul_left_cancel (v745273 (E := V) (X := Y * g) (gi.1.mul_left_cancel (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY, one_mul, mul_one])) ?_))
    rw [gi.2.1, mulVec_mulVec, Matrix.mul_assoc, ← lm, Matrix.mul_assoc, Matrix.mul_assoc, ← w857491, ← a3]
    exact congrArg (fun M : w427199 D.n ℂ => g * (V * M)) (w600122 (Rat.castHom ℂ) z).symm
  · have w731930 : Tendsto w (𝓝 0) (𝓝[D.X] o.pr x) := let ⟨d, e⟩ := w870217 K w661122 (Metric.mem_ball_self one_pos)
      w579066 ▸ ((w240050.Ab.w538269 K.tow122178 (w661122.2.1 0 (Metric.mem_ball_self one_pos))).comp d.continuousAt).congr' (e.mono fun _ => Eq.symm)
    obtain ⟨r, hr⟩ := (o.im.2 _ _).1 (o.sc _ (w781586 o x)).1.symm
    have : Nonempty (a.A →+* ℂ) := (ex x u).nonempty
    choose! ε hε using ex
    have nb := (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self one_pos)).and (((w615513 K o a.hu.1 _
      (w781586 o x)).tendsto.comp w731930).eventually_ne (hr ▸ (a.hu.1 r x).trans_ne (mul_ne_zero (pow_ne_zero _ r.ne_zero) u)))
    refine ⟨fun z => ε (o.sec (w z)), nb.eventually_nhds.mono fun z p => ?_⟩
    obtain ⟨p1, p2⟩ := p.self_of_nhds
    have h := hε _ p2
    have e := (o.sc _ (w661122.2.1 z p1)).1
    have r := e ▸ w510753 _ (w747505 a p2)
    have v := e ▸ w390841 w265582 h
    have w774227 := e ▸ (f _ _ h).1
    have q : ∀ b : a.A, (fun z => ε (o.sec (w z)) b) =ᶠ[𝓝 z] fun z => μ.val (w z) (ψ b) := fun b => p.mono fun z p =>
      (w390841 w265582 (hε _ p.2) b).2.symm.trans (congrArg (μ.val · _) (o.sc _ (w661122.2.1 z p.1)).1)
    have q' := fun j => (q (P.t j)).deriv_eq.trans (congrArg (fun t => deriv (fun z => μ.val (w z) t) z) (dt.re.co j).1)
    simp only [q']
    refine ⟨h, fun b => ((w969316 w661122 p1 r (v b).1).congr_of_eventuallyEq (q b)).congr_deriv (sum_congr rfl fun j _ => congrArg _
      ((congrArg _ ((dt.re.co j).2.1 b)).symm.trans (v _).2)), fun i k => (w969316 w661122 p1 r (w774227 i k)).congr_deriv ?_⟩
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    exact congrArg _ ((congrArg (fun M => μ.val _ (M i k)) (dt.re.co j).2.2.2).trans
      (w445168.mul r.1 (fun _ _ => v _) (fun i k => ⟨w774227 i k, rfl⟩) i k).2)

end w581521.w704916.P
