import P.M31225
import P.M31695
import P.M58825

set_option autoImplicit false
noncomputable section
namespace w056784.w675311
open Matrix Complex MvPolynomial Filter Topology
open w810138 w228282 w810138.w645496.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}

def w430761 (M : ℕ) (P : MvPolynomial (w247873 g r M) ℂ) : Set (W g r) := {w | ∃ T, v667774 w T ∧ eval (w228282.co M T) P = 0}

theorem v667774.eq (h1 : v804937) (w166225 : w907858) {w : W g r} {ε : ℝ} (c : w915899 ε w.1) {T T'} (h : v667774 w T) (h' : v667774 w T') : T' = T := by
  rw [← ((w166225 g r).1 T h.1).1, ← ((w166225 g r).1 T' h'.1).1, h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2,
    w324158 h1 h.2.1.1 h'.2.1.1 (w799224 h1 c h.2.1 h'.2.1.2)]

theorem w305471 {T : w300491 (g + r)} (h : T ∈ w982834 g r) : ∀ᶠ T' in 𝓝 T, T'ᵀ = T' → T' ∈ w982834 g r :=
  ((((continuous_id.matrix_submatrix (Fin.castAdd r) (Fin.castAdd r)).matrix_map continuous_im).tendsto T).eventually
    (w864904 h.2.2)).mono fun _ k s => ⟨s, IsSymm.submatrix s _, k ((IsSymm.submatrix s _).map _)⟩

theorem w341602 (w747348 : w971503) (P : MvPolynomial (w247873 g r M) ℂ) {α : Type} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {F : α → w300491 (g + r)} {x : α} (hF : ∀ i j, AnalyticAt ℂ (fun y => F y i j) x) (h : F x ∈ w982834 g r) :
    AnalyticAt ℂ (fun y => eval (w228282.co M (F y)) P) x :=
  (AnalyticOnNhd.eval_mvPolynomial P _ trivial).comp (f := fun y => w228282.co M (F y)) (analyticAt_pi_iff.2 fun _ =>
    (((w747348 g r).1 _ h).2.2.1 _).comp (f := fun y i j => F y i j) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hF i)))

theorem w634281 {𝒯} (b : w521616 g r M 𝒯) {γ : w467740 (g + r)} (h : w419489 γ) {P : MvPolynomial (w247873 g r M) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) : ∃ P' : MvPolynomial (w247873 g r M) ℂ, P'.IsHomogeneous e ∧ ∀ T ∈ w982834 g r,
      v089970 γ.1 T ∈ w982834 g r → (eval (w228282.co M (v089970 γ.1 T)) P' = 0 ↔ eval (w228282.co M T) P = 0) := by
  obtain ⟨n, n0, H⟩ := b.mono
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  refine ⟨aeval (fun k => C (ζ k)⁻¹ * X (k.1, π k.1 k.2)) P, by
    simpa using hP.aeval _ fun k => (isHomogeneous_X ℂ _).C_mul _, fun T hT hT' => ?_⟩
  obtain ⟨s, -, hs⟩ := H T hT
  obtain ⟨c, hc⟩ := (b.off _ hT').2 none
  have s0 : s ≠ 0 := fun e => hc (by simpa [e] using hs (none, (π none).symm c))
  rw [← mul_eq_zero_iff_left (b := eval _ P) (pow_ne_zero e s0), ← w479638 hP, aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁,
    aeval_eq_eval]
  refine Eq.congr_left (congrArg (eval · P) (funext fun k => ?_))
  have : ζ k ≠ 0 := fun e => by simpa [e, n0.ne'] using z k
  simp only [map_mul, eval_C, eval_X, aeval_eq_eval, hs, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem w891996 {w u : W g r} {T} {a b : ℝ} (n : a ≠ b) (h : v667774 (w + a • u) T) (h' : v667774 (w + b • u) T) (s : ℝ) :
    v667774 (w + s • u) T := by
  have k : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {x y : V}, x + a • y = x + b • y → y = 0 := fun e =>
    (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 (by rw [sub_smul, add_left_cancel e, sub_self])
  have w456038 := k (h.2.2.1.symm.trans h'.2.2.1)
  have w475049 := k (Matrix.map_injective ofReal_injective (h.2.2.2.symm.trans h'.2.2.2))
  have e : ∀ c : ℝ, w040329 (v918804 T) * (w + c • u).1 = (w + c • u).1 * w040329 (v918804 T) ↔
      w040329 (v918804 T) * w.1 - w.1 * w040329 (v918804 T) + c • (w040329 (v918804 T) * u.1 - u.1 * w040329 (v918804 T)) = 0 := fun c => by
    rw [← sub_eq_zero]
    refine Eq.congr_left ?_
    simp only [Prod.fst_add, Prod.smul_fst, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  have w303567 := k (((e a).1 h.2.1.2).trans ((e b).1 h'.2.1.2).symm)
  exact ⟨h.1, ⟨h.1.2, (e s).2 (by simpa [w303567] using (e a).1 h.2.1.2)⟩, by simpa [w456038] using h.2.2.1, by
    simpa [w475049] using h.2.2.2⟩

variable (f : w645496.Frame) (w166225 : w907858) (w747348 : w971503) (w209527 : w299695.w346314)
include f w166225 w747348 w209527

theorem w459133 {P : MvPolynomial (w247873 g r M) ℂ} {w u : W g r} {ε : ℝ} (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, w915899 ε (w + s • u).1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : ∀ᶠ s' in 𝓝 s, w + s' • u ∈ w430761 M P) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ w430761 M P := by
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image (f := fun s : ℝ =>
    ((Fintype.card (w613553 g) : ℝ) - ((w.1 + s • u.1) * (w.1 + s • u.1)).trace) / (2 * ε))
    ((continuous_const.sub (Continuous.matrix_trace (by fun_prop))).div_const _).continuousOn
  let Φ : ℝ × w300491 g → w300491 (g + r) := fun p => v749107 p.2 (w + p.1 • u).2.1 (v708981 (w + p.1 • u).2.2)
  have w897715 : Continuous Φ := (w166225 g r).2.2.2.2.2.1.comp (f := fun p : ℝ × w300491 g => (p.2, (w + p.1 • u).2.1,
    v708981 (w + p.1 • u).2.2)) (continuous_snd.prodMk (Continuous.prodMk (by fun_prop)
      (Continuous.matrix_map (by fun_prop) continuous_ofReal)))
  have cm : Continuous (v152324 (G := g + r)) := continuous_matrix fun i j => continuous_apply _
  have K := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (w115587 f.w831488 b)).inter_right
    (isClosed_eq w897715.matrix_transpose w897715)).image (f := fun p => Sum.elim (fun _ : Unit => (p.1 : ℂ)) (v676901 (Φ p)))
    (continuous_pi (by
      rintro (_ | q)
      exacts [continuous_ofReal.comp continuous_fst, w897715.matrix_elem _ _]))
  refine w228768 (Z := {s | w + s • u ∈ w430761 M P}) (fun s _ H => ?_) hs h
  refine (v273582 w209527 (.inl ()) (U := {x | v152324 x ∈ w982834 g r}) (f := fun x => eval (w228282.co M (v152324 x)) P) (w624527 w u) K ?_
    (H.mono ?_)).mono fun s' ⟨x, x1, w838305, w862646, w023185⟩ => ⟨_, (w228303 f.w831488 w166225 w u s' x1).1 (w838305 ▸ w862646), w023185⟩
  · rintro _ ⟨p, hp, rfl⟩
    have m : Φ p ∈ w982834 g r := ⟨hp.2, by convert hp.1.2.1; ext; simp [Φ, v749107]⟩
    exact ⟨w341602 w747348 P (fun i j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w421579 (g + r) => ℂ)
      (.inr (i, j))).analyticAt _) m,
      ((cm.tendsto' _ (Φ p) rfl).eventually (w305471 m)).mono fun y hy z => hy z.2.1⟩
  · rintro s' ⟨⟨T, h1, h2⟩, h3⟩
    have h4 := Set.Ioo_subset_Icc_self h3
    have e : Φ (s', v918804 T) = T := by
      simp only [Φ, ← h1.2.2.1, ← h1.2.2.2]; exact ((w166225 g r).1 T h1.1).1
    refine ⟨_, ⟨(s', v918804 T), ⟨⟨h4, h1.1.2, le_trans ((le_div_iff₀' (by linarith [(c s' h4).1])).2
      (mul_assoc 2 ε _ ▸ (c s' h4).w236842 f.w831488 h1.2.1)) (hb ⟨s', h4, rfl⟩)⟩, by
        show (Φ (s', v918804 T))ᵀ = Φ (s', v918804 T)
        rw [e]; exact h1.1.1⟩, rfl⟩, rfl, ?_⟩
    beta_reduce
    rw [e]
    exact ⟨(w228303 f.w831488 w166225 w u s' h1.1).2 h1, h2⟩

attribute [local irreducible] w299695.E w299695.w731930

omit w166225 in
theorem w252617 (G : w486896) (l : w326116) (cn : w804152) {R : ℕ} (lv : v080436 6 g M) (w785716 : w863139 g r M R) (A : w299695.w767388 g M R) {𝒯}
    (b : w521616 g r M 𝒯) {P : MvPolynomial (w247873 g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R) {w u : W g r}
    (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, w915899 1 (w + s • u).1 ∧ (∀ i j, |(w + s • u).1 i j| ≤ R) ∧
      (∀ i j, |(w + s • u).2.1 i j| ≤ R) ∧ ∀ i j, |(w + s • u).2.2 i j| ≤ R) {Q : ℕ} (hQ : w299695.E 14 R ≤ Q)
    (h : ∀ k : ℕ, k ≤ Q * Q → w + (k / (Q * Q : ℕ) : ℝ) • u ∈ w430761 M P) : ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ w430761 M P := by
  classical
  have w166225 := l.w176739
  obtain ⟨hR, hκ⟩ := w299695.w389216 A
  obtain ⟨Γ, g1, g2⟩ := v738330 f l.w051665 w166225 (A.mono (w299695.w633640 1 R)) (w299695.w718892 1 ((Nat.le_add_left r g).trans w785716.2))
  rw [w299695.w579519] at g1
  obtain ⟨C, hC, c1⟩ : ∃ C, C = w299695.w731930 (Fintype.card Unit + 40) (R + 2 + Fintype.card Unit + w299695.E 9 R) ∧
      Γ.card * C ≤ Q := ⟨_, rfl, le_trans (w299695.v791119 (k := 13) hR ((w299695.Le.v570375 g1).mul fun h =>
    (w299695.w249048 (by simp) _).trans (w299695.w566885 98 (w299695.v791119 (k := 12) hR (by
      rw [Fintype.card_unit]; have := w299695.w633640 12 R; have := w299695.up (k := 12) (le_refl (w299695.E 9 R)); repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775))))) hQ⟩
  have w413276 : 0 < Q := lt_of_lt_of_le (show 0 < 65536 by norm_num) ((hR.E 14).mono hQ)
  have w828684 : 0 < Q * Q := Nat.mul_pos w413276 w413276
  obtain ⟨N, hN⟩ : ∃ N, N = Q * Q := ⟨_, rfl⟩
  rw [← hN] at h w828684
  have w314287 : (0 : ℝ) < N := Nat.cast_pos.2 w828684
  have I : ∀ k : ℕ, k ≤ N → (k / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg k.cast_nonneg w314287.le, div_le_one_of_le₀ (Nat.cast_le.2 hk) w314287.le⟩
  choose! T t1 t2 using h
  choose! γ a1 a2 a3 using fun k (hk : k ≤ N) => g2 (T k) (t1 k hk).1 (by
    have w456038 := (c _ (I k hk)).1.w236842 f.w831488 (t1 k hk).2.1
    have w475049 := (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _
      fun i _ => w954770 (c _ (I k hk)).2.1 (c _ (I k hk)).2.1 i i))
    have w303567 := ((f.w831488 g).1 _ (t1 k hk).1.2).2.2.1.posSemidef.trace_nonneg
    rw [nsmul_eq_mul, Finset.card_univ] at w475049
    refine le_trans ?_ ((add_le_add_right w475049 (Fintype.card (w613553 g))).trans (w299695.w813788 hR (by
      simp only [Fintype.card_sum, Fintype.card_fin]; have := le_refl R; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775)))
    exact le_trans (by linarith! [w303567]) (w456038.trans_eq (sub_eq_add_neg _ _)))
    (fun i j => (t1 k hk).2.2.1 ▸ w299695.w003310 1 ((c _ (I k hk)).2.2.1 i j))
    fun i j => (t1 k hk).2.2.2 ▸ w299695.w003310 1 ((c _ (I k hk)).2.2.2 i j)
  obtain ⟨δ, -, hδ⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.range (N + 1)) (t := Γ)
    (f := γ) (n := C * Q) (fun k hk => a1 k (Finset.mem_range_succ_iff.1 hk)) (by
      rw [Finset.card_range, hN, ← mul_assoc]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ c1))
  generalize hS : (Finset.range (N + 1)).filter (γ · = δ) = S at hδ
  replace hS : ∀ k ∈ S, k ≤ N ∧ w419489 δ ∧ w334230 (v089970 δ.1 (T k)) := fun k hk => by
    obtain ⟨x, rfl⟩ := Finset.mem_filter.1 (hS ▸ hk)
    have := Finset.mem_range_succ_iff.1 x
    exact ⟨this, a2 k this, a3 k this⟩
  obtain ⟨k₀, w450000⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hδ)
  have i := (hS _ w450000).2.1
  by_cases inj : Set.InjOn (fun k => v089970 δ.1 (T k)) S
  swap
  · simp only [Set.InjOn, not_forall] at inj
    obtain ⟨k, hk, k', hk', e, n⟩ := inj
    have := congrArg (v089970 δ⁻¹.1) e
    rw [w303234 G l i (t1 k (hS k hk).1).1, w303234 G l i (t1 k' (hS k' hk').1).1] at this
    exact fun s _ => ⟨_, w891996 (by simpa [div_left_inj' w314287.ne'] using n) (t1 k (hS k hk).1)
      (this ▸ t1 k' (hS k' hk').1) s, t2 k (hS k hk).1⟩
  obtain ⟨w', u', mv⟩ := move f l.w051665 w166225 i w ((N : ℝ)⁻¹ • u)
  simp only [smul_smul, ← div_eq_mul_inv] at mv
  obtain ⟨P', p1, p2⟩ := w634281 b i hP
  have back : ∀ (s : ℝ), ∀ T' ∈ w982834 g r, w273579 w' u' s T' → ∃ T₀, T' = v089970 δ.1 T₀ ∧ v667774 (w + (s / N) • u) T₀ :=
    fun s T' m q => by
      have m' := w893910 G l (w208700 l i) m
      have e := w303234 G l (w208700 l i) m
      rw [inv_inv] at e
      exact ⟨_, e.symm, (mv s _ m').1 (e.symm ▸ (w228303 f.w831488 w166225 _ _ s m).1 q)⟩
  choose! κ w525533 w607539 using fun p (hp : p ∈ S.image fun k => v089970 δ.1 (T k)) => Finset.mem_image.1 hp
  obtain ⟨p, -, p', hp, T', d, r1, r2, w080042, w773159, -, ⟨z, w617143, w020316⟩, w126696⟩ := cn g M lv r R w785716 R 2 Unit
    {F : MvPolynomial (w421579 (g + r)) ℂ // F.totalDegree ≤ 3 ∧ ∀ y, w273579 w' u' (y (.inl ())) (v152324 y) → eval y F = 0} Unit N _
    (fun p _ => κ p) (fun _ => P') (·.1) two_pos (Nat.one_le_cast.2 w828684) (fun _ => ⟨⟨e, he, p1⟩, fun _ => trivial⟩)
    (fun F => F.2.1.trans (le_trans (by norm_num) hR)) (fun p hp => by
      obtain ⟨x, -, y⟩ := hS _ (w525533 p hp)
      have q := (w228303 f.w831488 w166225 _ _ _ y.1).2 ((mv _ _ (t1 _ x).1).2 (t1 _ x))
      have q' := (p2 _ (t1 _ x).1 y.1).2 (t2 _ x)
      rw [w607539 p hp] at y q q'
      exact ⟨⟨y.1, p, y, fun i j => by simp⟩, fun _ => q', fun F => F.2.2 _ q, fun _ => by simpa using x⟩) (by
      rw [Finset.card_image_of_injOn inj, ← hC, hN, one_div, Nat.cast_mul, ← sq,
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) two_ne_zero]
      exact_mod_cast hδ)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, w273579 w' u' (d t ()) (T' t) := fun t ht =>
    w624527 w' u' (Sum.elim (d t) (v676901 (T' t))) fun F a b => (w126696 t ht).2 ⟨F, a, b⟩
  have d0 : d 0 () = ((κ p' : ℝ) : ℂ) := congrFun w773159 ()
  have x := I _ (hS _ (w525533 p' hp)).1
  have := w754461 (p := fun y => ∃ T₁ ∈ w982834 g r, w273579 w' u' y T₁ ∧ eval (w228282.co M T₁) P' = 0) ((r2 ()).analyticAt B) d0
    (eventually_of_mem B fun t ht => ⟨_, r1.2 t ht, q t ht, (w126696 t ht).1 ()⟩) fun H => w020316 (by
      have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
      have e := ((r2 ()).analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected o H w617143
      obtain ⟨T₀, e0, w253539⟩ := back _ _ (r1.2 0 o) (d0 ▸ q 0 o)
      obtain ⟨T₁, e1, w223984⟩ := back _ _ (r1.2 z w617143) ((show d z () = _ from e.trans d0) ▸ q z w617143)
      rw [← w080042, e0, e1, v667774.eq f.w831488 w166225 (c _ x).1 w253539 w223984])
  refine w459133 f w166225 w747348 w209527 (fun s hs => (c s hs).1) x ((((continuous_mul_const (N : ℝ)).tendsto' _ _
    (div_mul_cancel₀ _ w314287.ne')).eventually this).mono fun s ⟨T₁, m, q, y⟩ => ?_)
  obtain ⟨T₀, rfl, w253539⟩ := back _ _ m q
  rw [mul_div_cancel_right₀ _ w314287.ne'] at w253539
  exact ⟨_, w253539, (p2 _ w253539.1 m).1 y⟩

end w056784.w675311
