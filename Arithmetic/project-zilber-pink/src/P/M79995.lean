import P.M62738
import P.M89270
import P.M23218
import P.M51934
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix Filter Topology W.w438850 w632733.A
open MvPolynomial (eval X aeval)
open w810138 (w300491 v460876 w499241 w073643 w199037 w465531 w814753 w478944 w529675)
open W (w093127 w409063 v699051 Int v426578 w748115)
open w964983 (v376252 v930430)
open w632733 (v749107 w131897)
open w632733.K (w688233)
open H (w820551)
open w569026.w725121 (w484330 v905798)
theorem w373619 (w925231 : w399838.w930260.w006228) (w293067 : w399838.w930260.w883958) (lw : w399838.w930260.w089537) (fl : w810138.w666576) (w924829 : F.w311857) (w059037 : w632733.w363655) (mu : w179089) (w145165 : w705102) (w791763 : w859029) (fg : w569026.w541723)
    (w845117 : w902960) (bp : w052711) (pr : w487890) : w381029 := fun g => by
  obtain ⟨M₀, m0, lv⟩ := lw g
  obtain ⟨M₁, m1, mu⟩ := mu g
  obtain ⟨M₂, w066881, w791763⟩ := w791763 g
  refine ⟨M₀ * M₁ * M₂, by positivity, fun M M0 w269440 D r τ B q p b 𝒥 Γ Y d w277002 p0 s h w456816 w841755 L sp => ?_⟩
  have n0 : 0 < 3 * d := mul_pos three_pos sp.1
  have d0 := dvd_of_mul_right_dvd w269440
  replace w791763 := w791763 M M0 (dvd_of_mul_left_dvd w269440) D r τ B q
  obtain ⟨w763775, L₀⟩ := lv M M0 (dvd_of_mul_right_dvd d0)
  obtain ⟨𝒯, L'⟩ := lv _ (mul_pos M0 n0) ((dvd_of_mul_right_dvd d0).mul_right _)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, w747348⟩ := id L₀
  obtain ⟨-, -, _, _, _, -, -, -, -, -, w583709⟩ := id L'
  obtain ⟨β, hβ⟩ := (w059037 D).1
  obtain ⟨cd, c⟩ := w632733.K.ex w059037 hβ
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := w822764 w145165 s h (N := 3 * (2 * (M * (3 * d)) ^ 2)) (by positivity)
  have L₂ := w767663 L L₁
  have mv : ∀ γ ∈ Γ ⊓ Γ₁, w737117 D p b τ 𝒥 (M * (3 * d)) γ := fun γ a => (u γ a.2).elim fun δ e => w838996 h w456816 L' n0 w841755 (L.1 a.1)
    (((w810138.w146316 g _ 𝒯 L').1 δ).1 ((mu _ (mul_pos M0 n0) ((dvd_of_mul_left_dvd d0).mul_right _)).2 δ fun i j =>
      (Int.natCast_dvd_natCast.2 (Dvd.intro_left 3 rfl)).trans (e.1 i j)))
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro _ rfl)).trans (e.1 i j)) fun y m => e.2 y m.1
  have sz := fun x y => w687922 h w456816 L' n0 w841755 (x := x) (y := y) L.1 (mul_comm d 3).dvd sp
  have w462446 := fun k f (a : D.w387038 3 (p * k) f) => (w791763 p b 𝒥 s h w456816).2 _ 1 k f ⟨le_rfl, by simp⟩ (w484330.2 a)
  have w426023 := fun y => w426023 h w456816 (y := y)
  have fn := fun k f γ y (v : w737117 D p b τ 𝒥 (M * (3 * d)) γ) => v.v688623 h w456816 (k := k) (f := f) (y := y) L.1
  have w490573 : ∀ T ∈ 𝒯, ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖w814753 (M * (3 * d)) (τ y)‖ ^ 4 ^ g ≤
      ‖eval (w814753 (M * (3 * d)) (τ y)) (∏ i ∈ T, X i)‖ → ∃ y' ∈ K, ∃ γ ∈ Γ ⊓ Γ₁, y = v089970 γ y' := fun T t ε e0 => by
    obtain ⟨K₀, w456038, w475049, w303567⟩ := w810138.w070886 g _ 𝒯 L' ε e0
    obtain ⟨ρ, w824431⟩ := w475049.exists_bound_of_continuousOn (f := v885041 M) (((((continuousOn_pi.2 fun i => (w747348.w499379 i).continuousOn :
      ContinuousOn (w814753 M) (w499241 g)).norm.pow 2).pow 2).mul (continuous_id.matrix_map Complex.continuous_im).matrix_det.continuousOn).mono w456038)
    refine (w056660 h w456816 bp pr s c p0 L₂ w462446 ρ).imp fun K => And.imp_right (And.imp_right fun a y m l => a y m ?_)
    obtain ⟨δ, -, σ, o, e⟩ := w303567 T t _ (w114934 h m) (by simpa only [map_prod, MvPolynomial.eval_X, w810138.w344779] using l)
    rw [e, w575826 L₀ δ (w456038 o)]
    exact (le_abs_self _).trans (w824431 σ o)
  have hz : ∀ i, D.w750543 fun y => w814753 (M * (3 * d)) (τ y) i := fun i => w543708 h w456816 (u := (w814753 _ · i)) (w583709.w499379 i)
  have nz : ∀ y ∈ D.X, w814753 (M * (3 * d)) (τ y) ≠ 0 := fun y m => (w810138.w146316 g _ 𝒯 L').2.2.2.1 _ (w114934 h m)
  have w596062 : ∀ y ∈ D.X, ∃ T ∈ 𝒯, eval (w814753 (M * (3 * d)) (τ y)) (∏ i ∈ T, X i) ≠ 0 := fun y m => by
    simpa only [map_prod, MvPolynomial.eval_X] using w583709.w344779 _ (w114934 h m)
  have hh : ∀ T ∈ 𝒯, (∏ i ∈ T, X i : MvPolynomial _ ℂ).IsHomogeneous (4 ^ g) := fun T t => by
    simpa [w583709.card T t] using MvPolynomial.IsHomogeneous.prod T X (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i
  have im := fun y m => (w810138.w580270 g _ 𝒯 L' _ _ _ _ _ (by rintro _ ⟨v, a, rfl⟩; exact w114934 h (c.mem _ a).1)
    (w205784 h c (fun i j => w543708 h w456816 (u := (· i j)) (by unfold w810138.w131941; simp only [of_apply]; fun_prop)) (y := y) m)).2
  have w302158 : ∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous (2 * b * j) → w380327 D (Γ ⊓ Γ₁) 1 (p * j) fun y =>
      𝒥 y ^ j * eval (w814753 (M * (3 * d)) (τ y)) P := fun j P a => w484330.2 ⟨(w791763 _ _ _ s h (w230358 w456816 j)).1 _ n0 P (mul_assoc 2 b j ▸ a),
    fun γ o y m => by
      obtain ⟨t, -, t1, t2⟩ := mv γ o y m
      beta_reduce
      rw [t1, w386578.w615984 a, pow_mul, pow_mul _ p, ← mul_assoc, ← mul_pow, t2, mul_pow, mul_assoc]⟩
  have it : ∀ k f, w380327 D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) fun y => w814753 (M * (3 * d)) (τ y) :=
    fun k f a => w034678 (up n0) w426023 (by
      simp only [w931321]
      exact (fg D _ _ p _ (w514042 D τ M b 𝒥) s L₂ p0 (fun i => by
        simpa only [mul_one, pow_one, map_pow, MvPolynomial.eval_X, w931321, w514042] using w302158 1 (X (up n0 i) ^ (2 * b * 1))
          (MvPolynomial.isHomogeneous_X_pow _ _)) w462446).2 Γ Y k f L a)
  have ir := w569026.w725121.w403806 w924829 D
  obtain ⟨Δ, hd⟩ := w490832 w845117 s ir L₂ (mul_pos two_pos w277002) p0 hz (nz _ w964983.P.w350410) w426023 w302158
  intro z
  have w902116 : ∀ {σ : Type} [Fintype σ] (w : σ → ℕ) (u : w295602 D.n ℝ → σ → ℂ) (ι : _ → σ), (∀ y, u y ∘ ι = z y) → (∀ o, D.w750543 (u · o)) →
      IsDomain (w682062 D.X w u) ∧ ContinuousOn u D.X ∧ ∀ y ∈ D.X, w151962 D.X u ι y fun v => v749107 D β (cd y + v) := fun w u ι e a =>
    ⟨w515554 (fun _ _ P P' _ _ o => ir _ _ (w632733.K.w690205 (RingHom.id ℂ) a P) (w632733.K.w690205 (RingHom.id ℂ) a P') fun y m =>
      (map_mul (eval (u y)) P P').symm.trans (o y m)) ⟨_, w964983.P.w350410⟩, continuousOn_pi.2 fun o => c.v046139 (a o), fun y m =>
      have o : cd y + 0 ∈ w131897 D β := by simpa using (c.inv y m).1
      ⟨by simpa using (c.inv y m).2, ((continuous_const_add _).continuousAt.eventually_mem (c.op.mem_nhds o)).mono fun v q => (c.mem _ q).1,
        fun i => AnalyticAt.comp (f := (cd y + ·)) (c.w464246 (a i) _ o) (analyticAt_const.add analyticAt_id), by
          simp only [e]; exact im y m⟩⟩
  refine ⟨fun y m => ?_, fun k f a => ⟨it k f a, ?_⟩⟩
  · obtain ⟨T, t, h0⟩ := w596062 y m
    obtain ⟨_, w144888, ch⟩ := w902116 1 z id (fun _ => rfl) hz
    have w044465 : w682678 D.X 1 z id (4 ^ g) (∏ i ∈ T, X i) := fun ε e0 => (w490573 T t ε e0).imp fun K k => ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m l
      let ⟨σ, _, w731638, _⟩ := mv γ g1 y' (k.1 o)
      ⟨y', o, σ, g2 ▸ w731638.trans (w645020 (w := 1) (u := z) (ι := id) (fun _ => rfl) σ y').symm⟩⟩
    rw [← w386578.w209626]
    refine w516834 w144888 nz (hh T t) w044465 (v169393 (ι := id) (fun _ => rfl) w144888 nz (hh T t) w044465 fl (by positivity) hd (fun T _ => w632733.A.gen T)
      fun y m => ⟨_, ch y m⟩) m h0 (ch y m) fun x o e => ?_
    obtain ⟨γ, g1, rfl, g2⟩ := sz x y o m e
    have w731638 := fun y => w964983.P.w893910 (y := y) (v905798 (L.1 g1))
    refine ⟨fun v => cd (v089970 γ v) - cd (v089970 γ x), tendsto_sub_nhds_zero_iff.2 (c.cc.comp
      (continuous_const.matrix_mulVec continuous_id).continuousOn w731638 x o), fun v a => ?_⟩
    rw [add_sub_cancel, (c.inv _ (w731638 v a)).2]
    exact (g2 v a).imp fun _ b => ⟨b.1, b.2.1⟩
  obtain ⟨T, t, h0⟩ := w596062 _ w964983.P.w350410
  obtain ⟨u, e1, e2⟩ : ∃ u : w295602 D.n ℝ → Option _ → ℂ, (fun y => f y / 𝒥 y ^ k) = (u · none) ∧ z = (u · ∘ some) :=
    ⟨fun y o => o.elim (f y / 𝒥 y ^ k) (z y), rfl, rfl⟩
  have w694113 := fun y => (congrFun e2 y).symm
  obtain ⟨_, w144888, ch⟩ := w902116 (w788783 (2 * b * k)) u some w694113 fun o => o.rec (e1 ▸ w964983.P.w065635 (w484330.1 a).1.1 w456816.w499379.1 w426023 k) fun i =>
    (funext fun y => congrFun (w694113 y) i : (u · (some i)) = _) ▸ hz i
  have pi := w645020 (w := w788783 (2 * b * k)) (u := u) (ι := some) fun _ => rfl
  have mu : ∀ γ ∈ Γ, w737117 D p b τ 𝒥 (M * (3 * d)) γ → ∀ y ∈ D.X, ∃ σ, u (v089970 γ y) = v071449 (w788783 (2 * b * k)) u (σ, y) := fun γ o v y m =>
    (fn k f γ y v o a m).imp fun σ e => funext fun i => i.rec ((congrFun e1 _).symm.trans (e.2.2.trans (congrArg _ (congrFun e1 y))))
      (congrFun ((w694113 _).trans (e.2.1.trans ((pi σ y).trans (congrArg _ (w694113 y))).symm)))
  have all : ∀ T, W.w438850.w056596 T → (∀ i, w284578 D.X (w788783 (2 * b * k)) u (X (some i)) ∈ T) → ∀ x, x ∈ T := fun T t o => w632733.A.gen T fun i =>
    i.rec (w866055 (a := 1) (k := 2 * b * k) (fun i => MvPolynomial.isWeightedHomogeneous_X ℂ _ (some i))
      ((one_mul (2 * b * k)).symm ▸ MvPolynomial.isWeightedHomogeneous_X ℂ _ none) (by
        have : Int D.X Set.univ _ _ z := it k f a
        rw [e1, e2] at this
        simp only [MvPolynomial.eval_X]
        exact this) t o) o
  have nu : ∀ y ∈ D.X, u y ∘ some ≠ 0 := fun y m => (w694113 y).trans_ne (nz y m)
  have w379032 := v169393 (w := w788783 (2 * b * k)) (ι := some) (fun _ => rfl) w144888 nu (hh T t) (fun ε e0 => (w490573 T t ε e0).imp fun K k =>
    ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m (by rwa [w694113] at l)
      ⟨y', o, g2 ▸ mu γ g1.1 (mv γ g1) y' (k.1 o)⟩⟩) fl (by positivity) (e2.subst (motive := fun z => w943908 D.X 1 z (v426578 D) Δ) hd) all
      fun y m => ⟨_, ch y m⟩
  simp only [congrFun e1, ← w694113]
  refine w972899 all w964983.P.w350410 (by rwa [w694113]) ?_
  rintro _ ⟨y, m, s, rfl⟩ x' o v e
  obtain ⟨y', m', s', rfl⟩ := w379032 x' o (e ▸ v)
  replace e := (pi s' y').symm.trans (e.trans (pi s y))
  have s0 : s ≠ 0 := fun o => v ((congrArg (eval · _) (pi s y)).trans (by
    rw [w386578.w615984 (hh T t), o, zero_pow (by positivity), zero_mul]))
  have s1 : s' ≠ 0 := left_ne_zero_of_smul (e.trans_ne (smul_ne_zero s0 (nu y m)))
  obtain ⟨γ, g1, rfl, g2⟩ := sz y y' m m' ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, show z y' = _ • z y by
    rw [← w694113, ← w694113, mul_smul, ← e, inv_smul_smul₀ s1]⟩
  obtain ⟨σ, w731638⟩ := mu γ g1 g2 y m
  rw [w731638, pi, smul_smul] at e
  funext o
  rw [w731638, v071449, ← mul_assoc, ← mul_pow, smul_left_injective ℂ (nu y m) e]
end w581521.w926680.U
