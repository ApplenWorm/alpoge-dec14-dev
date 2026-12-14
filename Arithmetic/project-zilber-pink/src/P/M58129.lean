import P.M83796
import P.M54073
import P.M42012

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.v132643.G
open Matrix Complex MvPolynomial w581521.w964983 w581521.w964983.P
open w810138 (w478944)
open w581521.v783488 (w122178)
open w933418 (w940399 v159054 v083616 w277309)
variable {D D' : w063846} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {M N w : ℕ} {j : w295602 D.n ℝ → ℂ}
  {f : w295602 D'.n ℝ → ℂ} {F : v549765 D}

structure w861890 (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (j : w295602 D.n ℝ → ℂ) : Prop where
  (m : j ∈ D.w414667) (m768693 : j⁻¹ ∈ D.w414667) (nz : ∀ y ∈ D.X, j y ≠ 0)
  w692588 : ∀ g g', D.v463352 D g → D'.v463352 D' g' → α * g = g' * α → ∀ y ∈ D.X, D'.w825404 (v083616 g') (v159054 α y) * j y = j (v159054 g y) * D.w825404 (v083616 g) y
  wr : ∀ (c : w122178 D) (c' : w122178 D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ), s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.w414667) → ∀ y ∈ D.X,
    w234091.v778588 c (fun i x => f i (v159054 α x)) y * j y = s * w234091.v778588 c' (f ∘ Fin.cast e) (v159054 α y)
variable (α j) in
def v921748 (w : ℕ) (f : w295602 D'.n ℝ → ℂ) (F : v549765 D) : Prop := ∀ y : D.X, F.1 y = f (v159054 α y.1) * (j y)⁻¹ ^ w
theorem ext {F G : v549765 D} (h : ∀ y, ev y F = ev y G) : F = G := Subtype.ext (funext h)
theorem w708655 {κ : Type} {a b : κ → ℂ} (h : w478944 a b) {s t : ℂ} (s0 : s ≠ 0) (t0 : t ≠ 0) : w478944 (fun i => a i * s) fun i => b i * t := by
  obtain ⟨r, w575353, rfl⟩ := h
  exact ⟨r * t / s, div_ne_zero (mul_ne_zero w575353 t0) s0, funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
theorem v784864 {W E s t a l : ℂ} {n : ℕ} (k : W ^ w = a * E) (e : s = t ^ w * a) :
    E * (s * l ^ w) ^ (n * w + 1) = ((s * l ^ w) ^ n * (t * W * l)) ^ w := by
  rw [mul_pow _ (t * W * l), mul_pow _ l, mul_pow t, k, ← mul_assoc _ a, ← e, pow_succ, pow_mul]
  ring
theorem w406235 (a : w272355) {y : a.Y} {f : Fin (a.n + 1) → a.H} (h : a.ev y (a.v778588 f) ≠ 0) :
    ∃ σ : Fin (a.n + 1) → Fin (a.n + 1), a.ev y (f (σ 0) * a.v778588 (f ∘ σ)) ≠ 0 := by
  obtain ⟨i, k⟩ := not_forall.1 fun z : ∀ i, a.ev y (f i) = 0 => h (((a.ev y).map_det _).trans (det_eq_zero_of_column_eq_zero 0 z))
  refine ⟨Equiv.swap 0 i, ?_⟩
  rw [Equiv.swap_apply_left, show a.v778588 (f ∘ Equiv.swap 0 i) = _ * a.v778588 f from det_permute (Equiv.swap 0 i)
    (of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H), map_mul, map_mul, map_intCast]
  exact mul_ne_zero k (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) h)
variable (c : w122178 D) (Y : w947202) (w344810 : w120082) (h : w813652 D D' α β) (J : w861890 α j)
theorem w365014 (g : w354531 D) : (w996675 c Y w344810).j g ^ w * (w996675 c Y w344810).π g F = F ↔ ∀ y : D.X, F.1 (g • y) = D.w825404 (v083616 g.1.1) y ^ w * F.1 y := by
  have : ∀ y : D.X, ev (g • y) ((w874362 c Y g).det ^ w * v024928 c Y g⁻¹ F) = D.w825404 (v083616 g.1.1) y ^ w * F.1 y := fun y => by
    rw [map_mul, map_pow, w436519]; exact congrArg (_ * F.1 ·) (inv_smul_smul g y)
  exact ⟨fun e y => (congrArg (ev (g • y)) e).symm.trans (this y), fun e => ext ((MulAction.surjective g).forall.2 fun y =>
    (this y).trans (e y).symm)⟩
theorem w013412 (f : Fin (c.N + 1) → v549765 D) (y : D.X) : ev y ((w996675 c Y w344810).v778588 f) = w234091.v778588 c (fun i => w541791 (f i).1) y :=
  ((ev y).map_det _).trans (congrArg det (Matrix.ext fun i => Fin.cases (w795995 (f i).1 y.2).symm fun _ => rfl))
include h
theorem w020667 {x} (m : x ∈ D'.X) : ∃ y : D.X, v159054 α y.1 = x := ⟨⟨v159054 β x, h.2.1.2 x m⟩, h.symm.w601501 x⟩
theorem inj {y y' : D.X} (e : v159054 α y.1 = v159054 α y'.1) : y = y' := Subtype.ext ((h.w601501 _).symm.trans ((congrArg _ e).trans (h.w601501 _)))
theorem w058314 (p : 0 < M) : h.v080436 M ∈ (w996675 c Y w344810).Op := w020710.v111333 h p
theorem w954378 {A} (o : A ∈ (w996675 c Y w344810).Op) (M : ℕ) : ∃ N, 0 < N ∧ h.v080436 (M * N) ≤ A :=
  let ⟨_, p, l⟩ := o; (h.v111333 w020710 p).imp fun N k => ⟨k.1, (h.le (dvd_mul_left N M)).trans (k.2.trans l)⟩
include Y J
theorem w389911 (m : f ∈ D'.w414667) (w : ℕ) : ∃ F, v921748 α j w f F := ⟨mk ((w902096 D).mul_mem (w783427 (Y.w130284 D).choose (Y.w130284 D').choose Y.hc Y.ce h.1 m)
  ((w902096 D).pow_mem J.m768693 w)), fun _ => rfl⟩
theorem w227794 (F : v549765 D) (w : ℕ) : ∃ f ∈ D'.w414667, v921748 α j w f F := ⟨_, w783427 (Y.w130284 D').choose (Y.w130284 D).choose Y.hc Y.ce h.2.1
  ((w902096 D).mul_mem (w408523 F) ((w902096 D).pow_mem J.m w)), fun y => by
    simp only [h.w601501, Pi.mul_apply, Pi.pow_apply, w795995 _ y.2, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero w (J.nz _ y.2))]⟩
theorem v008408 (p : v921748 α j w f F) (γ : D'.w499190 1) : (w996675 c Y w344810).j (h.lam γ) ^ w * (w996675 c Y w344810).π (h.lam γ) F = F ↔
    ∀ x ∈ D'.X, f (v089970 γ.1 x) = D'.w825404 (v930430 D' γ.1) x ^ w * f x := by
  have : ∀ y : D.X, F.1 (h.lam γ • y) = D.w825404 (v083616 (h.lam γ).1.1) y ^ w * F.1 y ↔
      f (v089970 γ.1 (v159054 α y.1)) = D'.w825404 (v930430 D' γ.1) (v159054 α y.1) ^ w * f (v159054 α y.1) := fun y => by
    have e : D'.w825404 (v083616 (w277309 γ.1.1)) _ * _ = j (h.lam γ • y).1 * _ := J.w692588 _ _ (w160565 _).v939934 (w287438 γ.2) (h.w356490.1 rfl) _ y.2
    rw [p, p, h.w061240, show v930430 D' γ.1 = v083616 (w277309 γ.1.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      (eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2 e, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero w (J.nz _ (h.lam γ • y).2))]
    exact Eq.congr_right (by ring)
  exact (w365014 c Y w344810 _).trans ⟨fun e x m => (w020667 h m).elim fun y k => k ▸ (this y).1 (e y), fun e y => (this y).2 (e _ (h.1.2 _ y.2))⟩
theorem w170227 (m : f ∈ D'.w414667) (p : v921748 α j w f F) : (w996675 c Y w344810).w387038 (h.v080436 N) w F ↔ D'.w387038 N w f :=
  ⟨fun e => ⟨m, fun γ a => (v008408 c Y w344810 h J p ⟨γ, w234091.w912113 (one_dvd N) a⟩).1 (e _ ⟨_, a, rfl⟩)⟩,
    fun e _ ⟨γ, a, k⟩ => k ▸ (v008408 c Y w344810 h J p γ).2 (e.2 γ a)⟩
theorem w763651 (C : D'.v410370) (p : 0 < M) (d : 3 ∣ M) (wt : v568754.w654877 D' M (C.θ M) w) : ∃ (s : ℂ) (θ : Fin (C.r M) → v549765 D), s ≠ 0 ∧
    (∀ y i, ev y (θ i) = C.θ M (v159054 α y.1) i * (s * (j y)⁻¹ ^ w)) ∧ (w996675 c Y w344810).w794653 (h.v080436 M) w θ (C.𝒯 M) := by
  obtain ⟨c', -⟩ := Y.w130284 D'
  obtain ⟨e, t, t0, W⟩ := J.wr c c'
  obtain ⟨a, a0, w619114⟩ := w624951.P.w619114 c' Y.a2 L.w229411 Y.w924829 Y.w059456 Y.w858088 Y.wo Y.wz Y.w732350 Y.pc Y.hk p d wt
  have B := (C.base M p d).1
  obtain ⟨s, hs⟩ : ∃ s, s = t ^ w * a := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ mul_ne_zero (pow_ne_zero w t0) a0
  choose θ hθ using fun i => w389911 Y h J ((w902096 D').mul_mem (B.w499379 i) ((w902096 D').algebraMap_mem s)) w
  replace hθ : ∀ y i, ev y (θ i) = C.θ M (v159054 α y.1) i * (s * (j y)⁻¹ ^ w) := fun y i => (hθ i y).trans (mul_assoc _ _ _)
  have w702372 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have w691979 : ∀ {i} {P : MvPolynomial _ ℂ}, P.IsHomogeneous i → ∀ y, aeval (fun l => ev y (θ l)) P =
      eval (C.θ M (v159054 α y.1)) P * (s * (j y)⁻¹ ^ w) ^ i := fun k y => by simp only [hθ]; exact w209888.v511044.w942729 k _ _
  have wr : ∀ (I : Fin (c.N + 1) → _) y, ev y ((w996675 c Y w344810).v778588 (θ ∘ I)) = (s * (j y)⁻¹ ^ w) ^ (c.N + 1) *
      (t * w234091.v778588 c' (fun i x => C.θ M x (I (Fin.cast e i))) (v159054 α y.1) * (j y)⁻¹) := fun I y => by
    refine (w013412 c Y w344810 (θ ∘ I) y).trans ((w624951.P.w072504 c (F' := fun i x => s * (j x)⁻¹ ^ w * C.θ M (v159054 α x) (I i)) (fun i x m =>
      (w795995 _ m).trans ((hθ ⟨x, m⟩ (I i)).trans (mul_comm _ _))) y.2).trans ?_)
    exact (w624951.P.w367182 c Y.hc Y.ce Y.cn y.2 ((w902096 D).mul_mem ((w902096 D).algebraMap_mem s) ((w902096 D).pow_mem J.m768693 w)).1 fun i =>
      (w783427 c c' Y.hc Y.ce h.1 (B.w499379 (I i))).1).trans (congrArg _ ((eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2
        (W (fun i x => C.θ M x (I i)) (fun i => B.w499379 (I i)) _ y.2)))
  have X := fun y : D.X => h.1.2 _ y.2
  refine ⟨s, θ, s0, hθ, ⟨⟨w058314 c Y w344810 h p, wt.1⟩, fun i F => ⟨fun k => ?_, ?_⟩, fun y m i l => ?_, fun I => ?_, fun y => ?_⟩,
    fun A o => ?_, ?_, fun A l y y' n => ?_, fun y _ z => B.model.ne _ (X y) (funext fun i => (mul_eq_zero_iff_right (w702372 y)).1
      ((hθ y i).symm.trans (congrFun z i))), fun y _ => (B.model.w344779 _ (X y)).imp fun T k => ⟨k.1, Finset.prod_ne_zero_iff.2 fun i m =>
        (hθ y i).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.1 k.2 i m) (w702372 y))⟩, fun x u v z => ?_⟩
  · obtain ⟨f, m, q⟩ := w227794 Y h J F (w * i)
    obtain ⟨P, b, k⟩ := (wt.2 i f).1 ((w170227 c Y w344810 h J m q).1 k)
    refine ⟨_, b.C_mul (s⁻¹ ^ i), ext fun y => (q y).trans (.symm ((comp_aeval_apply θ (ev y) _).trans ((w691979 (b.C_mul _) y).trans ?_)))⟩
    rw [map_mul, eval_C, k (v159054 α y.1) (X y), mul_pow, pow_mul, mul_comm (_ ^ i), mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero i s0)]
  · rintro ⟨P, b, rfl⟩
    have k := (wt.2 i _).2 ⟨_, b.C_mul (s ^ i), fun _ _ => rfl⟩
    exact (w170227 c Y w344810 h J k.1 fun y => (comp_aeval_apply θ (ev y) P).trans ((w691979 b y).trans (by rw [map_mul, eval_C]; ring))).2 k
  · exact ((congrArg₂ (· / ·) (hθ y i) (hθ y l)).trans (mul_div_mul_right _ _ (w702372 y))).symm.subst (motive := (· ∈ w397618.w340002))
      (w234091.v747052.w183156 Y.a2 Y.w059456 Y.w858088 C p d (w520031 Y h.v939934 m) i l)
  · obtain ⟨Q, w087246, w105579, w358612⟩ := w619114 fun i => I (Fin.cast e i)
    obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap w397618.w340002 ℂ).2 fun x (m : x ∈ Q.coeffs) =>
      let ⟨ν, _, k⟩ := mem_coeffs_iff.1 m; ⟨⟨_, mem_algebraicClosure_iff.2 (w105579 ν)⟩, k.symm⟩
    rw [e] at w087246
    refine ⟨Q, w087246.of_map (algebraMap w397618.w340002 ℂ).injective, ext fun y => (map_pow (ev y) _ w).trans ((congrArg (· ^ w) (wr I y)).trans
      (.symm ((comp_aeval_apply θ (ev y) _).trans ((w691979 w087246 y).trans ?_))))⟩
    exact v784864 (w358612 (v159054 α y.1) (X y)) hs
  · obtain ⟨I, k⟩ := (Y.wz D' M _ _ _ p d B c' _ (X y)).2
    exact (w406235 (w996675 c Y w344810) (f := θ ∘ I ∘ Fin.cast e.symm) ((wr _ y).trans_ne (mul_ne_zero (pow_ne_zero _ (w702372 y)) (mul_ne_zero
      (mul_ne_zero t0 k) (inv_ne_zero (J.nz _ y.2)))))).elim fun σ k => ⟨(I ∘ Fin.cast e.symm) ∘ σ, k⟩
  · obtain ⟨N, q, l⟩ := w954378 c Y w344810 h o 1
    have := ((Y.w899098 D').1 _ (mul_pos one_pos q)).2
    have := Subgroup.finiteIndex_of_le (Subgroup.map_le_iff_le_comap.1 l)
    exact (Subgroup.relIndex_comap _ h.lam _).symm.trans_ne Subgroup.FiniteIndex.index_ne_zero
  · rintro _ ⟨γ, m, rfl⟩ y k
    rw [show γ = 1 from Subtype.ext (Y.w187008 D' γ (w234091.w912113 d m) _ (X y) ((h.w061240 γ y).symm.trans (congrArg (v159054 α ·.1) k)))]
    exact h.lam.map_one
  · obtain ⟨b, -, w603763⟩ := Y.w603763 D' ((Subgroup.comap h.lam A).map (D'.w499190 1).subtype) (Subgroup.map_subtype_le _)
    obtain ⟨f, ⟨k, u⟩, f1, w085608⟩ := w603763 _ (X y') {v159054 α y.1} (Set.singleton_subset_iff.2 (X y)) (Set.finite_singleton _) (by
      rintro ⟨_, ⟨γ, m, rfl⟩, _, rfl, z⟩
      exact n _ m (inj h (z.trans (h.w061240 γ y).symm)))
    obtain ⟨F, q⟩ := w389911 Y h J (b ⟨k, u⟩) k
    refine ⟨k, F, fun g m => ?_, (q y').trans_ne (mul_ne_zero f1 (pow_ne_zero k (inv_ne_zero (J.nz _ y'.2)))),
      (q y).trans (mul_eq_zero_of_left (w085608 _ rfl) _)⟩
    obtain ⟨γ, -, rfl⟩ := l m
    exact (v008408 c Y w344810 h J q γ).2 (u.2.1 γ ⟨γ, m, rfl⟩)
  obtain ⟨τ, m, k⟩ := B.model.image x u v fun k P b n => z k P b fun y _ => (w691979 b y).trans (mul_eq_zero_of_left (n _ (X y)) _)
  obtain ⟨y, rfl⟩ := w020667 h m
  have := w708655 k (w702372 y) one_ne_zero
  simp only [mul_one, ← hθ] at this
  exact ⟨y, trivial, this⟩
theorem v111333 (C : D'.v410370) (A) (o : A ∈ (w996675 c Y w344810).Op) : (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → v549765 D), (w996675 c Y w344810).w053045 Γ w θ) ∧
    ∀ w (f : Option (Fin (c.N + 1)) → v549765 D), (∀ o, (w996675 c Y w344810).w387038 A w (f o)) →
      ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0 := by
  obtain ⟨N, q, l⟩ := w954378 c Y w344810 h o 3
  have p := mul_pos three_pos q
  have B := (C.base _ p (dvd_mul_right 3 N)).1
  obtain ⟨w, wt⟩ := B.full
  obtain ⟨_, θ, -, -, m⟩ := w763651 c Y w344810 h J C p (dvd_mul_right 3 N) wt
  refine ⟨⟨_, l, w, _, θ, m.tow053045⟩, fun w F k => ?_⟩
  choose f f1 f2 using fun o => w227794 Y h J (F o) w
  obtain ⟨c', -⟩ := Y.w130284 D'
  obtain ⟨P, P0, z⟩ := w234091.w801962.rel Y.sl Y.du p (dvd_mul_right 3 N) ((Y.wz D' _ _ _ _ p (dvd_mul_right 3 N) B c' _ w350410).1.symm.trans
    (Nat.succ.inj (J.wr c c').1)) fun o => (w170227 c Y w344810 h J (f1 o) (f2 o)).1 fun g m => k o g (l m)
  obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent P).trans_ne P0)
  refine ⟨i, _, n, homogeneousComponent_isHomogeneous i P, ext fun y => (comp_aeval_apply F (ev y) _).trans ((w209888.v511044.co _ P i).symm.trans
    (congrArg (·.coeff i) (Polynomial.funext (q := 0) fun s => (comp_aeval_apply _ (Polynomial.aeval s) P).trans (.trans
      (congrArg (aeval · P) (funext fun o => ?_)) ((z _ (h.1.2 _ y.2) (s * (j y)⁻¹ ^ w)).trans Polynomial.eval_zero.symm)))))⟩
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm, mul_assoc, mul_comm _ (f o _)]
  exact congrArg _ (f2 o y)
theorem w083164 (C : D'.v410370) (p : 0 < M) (d : 3 ∣ M) {σ x x' u} (m : C.w180751 σ x x' u) :
    (w996675 c Y w344810).w704268 σ (fun N => h.v080436 (M * N)) fun N (y y' : D.X) => C.w202300 σ u (M * N) (v159054 α y.1) (v159054 α y'.1) := by
  obtain ⟨⟨u', -, m', w136914⟩, -, -, w258653⟩ := w234091.v674970 D' (w234091.w964141 C) σ x x' u m
  have t : ∀ {σ x x' u}, C.w180751 σ x x' u → ∀ N, 0 < N → ∀ y : D.X, ∃ y' : D.X, C.w202300 σ u (M * N) (v159054 α y.1) (v159054 α y'.1) :=
    fun m N q y => by
      obtain ⟨z, v, k⟩ := ((C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m).choose_spec.2 _ (h.1.2 _ y.2)).1
      obtain ⟨y', rfl⟩ := w020667 h (C.wf _ _ _ _ k.1).2.1
      exact ⟨y', v, k⟩
  have cm : ∀ {σ v} {y y' : D.X}, C.w180751 σ (v159054 α y.1) (v159054 α y'.1) v → D.w296332 y → D.w296332 y' := fun {_ _ _ y'} k a =>
    (h.w601501 y'.1).subst (motive := D.w296332) (w520031 Y h.symm.v939934 (Y.w858088 D' C _ _ _ _ k (w520031 Y h.v939934 a)).1)
  refine ⟨fun A o => w954378 c Y w344810 h o M, fun N q => ⟨t m N q, fun y' => (t m' N q y').imp fun y => (w136914 _ (mul_pos p q) _ _).2,
    fun y y' k => ⟨⟨cm k.choose_spec.1, cm (C.inv _ _ _ _ k.choose_spec.1).choose_spec.1⟩, fun L l =>
      (w258653 _ _ _ (mul_pos p q) (d.mul_right N) k).1 _ (mul_dvd_mul_left M l)⟩⟩, fun N q => ?_⟩
  obtain ⟨w, wt⟩ := (C.base _ (mul_pos p q) (d.mul_right N)).1.full
  obtain ⟨s, θ, s0, e, b⟩ := w763651 c Y w344810 h J C (mul_pos p q) (d.mul_right N) wt
  obtain ⟨B, w858269, k⟩ := C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m
  refine ⟨w, _, θ, B, b.tow053045, w858269, fun (y y' : D.X) ⟨v, a⟩ => ?_⟩
  have w702372 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have := w708655 ((k (v159054 α y.1) (h.1.2 _ y.2)).2 _ v a.1 a.2) ((map_ne_zero σ).2 (w702372 y)) (w702372 y')
  simp only [← map_mul, mulVec, dotProduct, Finset.sum_mul, mul_assoc _ (C.θ _ _ _), ← e] at this
  exact this

end w581521.v132643.G
