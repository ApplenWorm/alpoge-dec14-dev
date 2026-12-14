import P.M92730
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)

theorem w092135.v903242 {P : Set ℂ} (hP : P.Finite) (hn : P.Nonempty) {s t : ℂ} (h : w092135 P s t) :
    t ∈ ball s (infDist s P) := by
  have h0 := w965933 hP hn h.1
  have h1 := h.2.2
  have h2 := min_le_left (infDist s P) (infDist t P)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  linarith

theorem w555565 : w465956 := by
  intro _ w030712 uniq lift g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ w628036 S b o Set.univ, p.1 ∉ w095070 h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ w628036 S b o Set.univ, 0 < infDist p.1 (w095070 h b o) := fun p hp => w965933 hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ w628036 S b o Set.univ, ∃ β : ℂ → v996760 g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (w095070 h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (w095070 h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have w039537 : ∀ p ∈ w628036 S b o Set.univ, ∀ q, r p q → q ∈ w628036 S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.v903242 hP hn)⟩
  have agree : ∀ p ∈ w628036 S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := w039537 p hp q hr
    uniq g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.v903242 hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have w419095 : ∀ p ∈ w628036 S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).v903242 hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ w628036 S b o Set.univ, ∀ γ ∈ Γ, (p.1, w468274 γ p.2) ∈ w628036 S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.w050415 γ hγ _ hp.2⟩
  have w464246 : ∀ p ∈ w628036 S b o Set.univ, ∀ γ : w467740 g,
      AnalyticOnNhd ℂ (fun t => w468274 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    w773406 w030712 γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ w628036 S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, w468274 γ p.2)) (fun t => w468274 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (w464246 p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.w050415 γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (w468274 γ) (h2 p hp).symm))
  have ok : ∀ p ∈ w628036 S b o Set.univ, (el p).v014755 := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨w674956 hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨w419095 p hp q hr,
    ⟨ok p hp, ok q (w039537 p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.v903242 hP hn)).trans (congrArg (w468274 γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (w464246 p hp γ t ht),
      fun t ht => hH _ (hc.w050415 γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
  rintro A p q ⟨c, w672386⟩
  have hu : ∀ t, c t ∈ w628036 S b o Set.univ := fun t => ⟨trivial, (w672386 t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : v383305 =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ w628036 S b o A ∧ y ∈ w628036 S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have w915672 : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    w915672.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t w747348 w583709 w462446
  have w825371 := w674956 hP hn (hnot _ (hu s)) w747348.le
  have hr : r (c s) (c t) :=
    ⟨w825371, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (w825371.v903242 hP hn), w462446⟩ ⟨(hu t).2, w583709⟩ rfl)⟩
  exact ⟨.single ⟨hr, w672386 s, w672386 t⟩, .single ⟨w419095 _ (hu s) _ hr, w672386 t, w672386 s⟩⟩

theorem w921153 (w367541 : w468798.w153466) {g : ℕ} {e : Type} {q : v996760 g e} (hq : q.1 ∈ w624951 g) : w468274 1 q = q := by
  rw [w468274, (w367541 g).2.2.1 _ hq]
theorem w749674 (w367541 : w468798.w153466) {g : ℕ} {e : Type} {q : v996760 g e} (hq : q.1 ∈ w624951 g) (γ δ : w467740 g) :
    w468274 (γ * δ) q = w468274 γ (w468274 δ q) := by
  rw [w468274, w468274, w468274, ((w367541 g).2.2.2 δ _ hq).2.2.2 γ]

@[reducible] def w309913 (w367541 : w468798.w153466) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (w052118 g d e)} {Γ : Subgroup (w467740 g)} (hc : w925139 h S Γ) (hH : w539166 S) (b o : d → ℂ) :
    MulAction Γ (w628036 S b o Set.univ) where
  smul γ x := ⟨(x.1.1, w468274 γ.1 x.1.2), trivial, hc.w050415 γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, w468274 1 x.1.2) = x.1 by rw [w921153 w367541 (q := x.1.2) (hH _ x.2.2)])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, w468274 (γ.1 * δ.1) x.1.2) = (x.1.1, w468274 γ.1 (w468274 δ.1 x.1.2)) by
    rw [w749674 w367541 (q := x.1.2) (hH _ x.2.2)])

theorem w199109 : w877252 := by
  classical
  intro w367541 w909598 _ move ⟨C, two⟩ w942729 w593857
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY w981415 hρ w168412 ⟨q₀, hq₀⟩ hj => ?_⟩
  have w321856 : w775528 h S := ⟨fun p hp => (hc.mem p hp).1, w909598 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := w593857 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ w628036 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [w628036]
  let act := w309913 w367541 hc hH b o
  let el : w628036 S b o Set.univ → w901829 g := fun p => ⟨p.1.1, infDist p.1.1 (w095070 h b o), fun t => (σ p.1 t).1⟩
  let r : w628036 S b o Set.univ → w628036 S b o Set.univ → Prop := fun p q =>
    w092135 (w095070 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : w628036 S b o Set.univ) s, w175802 (w092135 (w095070 h b o)) k x.1.1 s →
      ∃ y : w628036 S b o Set.univ, y.1.1 = s ∧ w175802 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, w575020.1 hs, w575020.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := w879376.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.v903242 hP hn)⟩, rfl, w879376.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, w857782, -, w828013⟩ := w168412 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (w628036 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : w628036 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) w857782, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : w628036 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := w942729 Γ (w628036 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ w717044 (w095070 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY w981415 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' w321856 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := w828013 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨w979360, G2⟩ := key
  have adj : ∀ x y, r x y → v393366 (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, w175802 r k f₀ (γ • x) → w175802 v393366 (k + 1) (el f₀) ((el x).map (w177209 γ.1)) :=
    fun k γ x a => w879376.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (w979360.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : v996760 g e => w177209 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩

end w810138.w527224
