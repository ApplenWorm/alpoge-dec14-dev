import P.M54926
import P.M85863
import P.M52653

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix w581521.w380013 w581521.w380013.K Filter Topology
open w692049 (w042895 v558972 v080436)
variable {D : w063846} {C : D.v410370} {p : ℕ}

theorem w862979 {s : w681938} {E : w196953 s D} {Z w} (h : w433119 s E Z w) (c : ℂ) : w433119 s E (c • Z) fun z => w (z * c) :=
  ⟨w777485 h.1 c, (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually h.2).mono fun z a => by rwa [smul_smul]⟩
theorem w267591 (ln : w314186) {s : w681938} {E : w196953 s D} {Z y} (a : v071449 s E 0 y) (h : ad s.H.L ℂ Z ^ 3 = 0) : ∃ w, w433119 s E Z w :=
  ((ln D s E y a).2.2.2.2 Z h).1
theorem w511977 (ln : w314186) {s : w681938} {E : w196953 s D} {Z w y} (a : v071449 s E 0 y) (h : w433119 s E Z w) : (fun z => w z - y) =O[𝓝 0] fun z => z :=
  (((ln D s E y a).2.2.2.2 Z h.1).2 w h).2
theorem w828223 (ln : w314186) {s : w681938} {E : w196953 s D} {Z w y} (a : v071449 s E 0 y) (h : w433119 s E Z w) : Tendsto w (𝓝 0) (𝓝[D.X] y) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1 ((w511977 ln a h).trans_tendsto tendsto_id),
    h.2.mono fun _ => And.left⟩
theorem w485839 (ln : w314186) (ho : v568754.w444342) {s : w681938} {E : w196953 s D} {Z w y} (a : v071449 s E 0 y) (h : w433119 s E Z w) :
    ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ D.X ∧ ∀ f, D.w750543 f → (∀ᶠ z in 𝓝 (0 : ℂ), f (w z) = 0) → f (w z) = 0 := by
  obtain ⟨r, w575353, k⟩ := Metric.eventually_nhds_iff_ball.1
    ((((ln D s E y a).2.2.2.2 Z h.1).2 w h).1.eventually_analyticAt.and h.2)
  refine eventually_of_mem (Metric.ball_mem_nhds 0 w575353) fun z m => ⟨(k z m).2.1, fun f o b => ?_⟩
  obtain ⟨φ, c, e⟩ := ((ho D).2.1 f o).2.1
  exact (AnalyticOnNhd.congr Metric.isOpen_ball (g := fun z => f (w z)) (fun z m => (c _ ⟨_, (k z m).2.1, rfl⟩).comp_of_eq (k z m).1 rfl)
    fun z m =>
    (e _ (k z m).2.1).symm).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self w575353) b m
variable [Fact p.Prime] {e : w579524 D C p}
theorem w091605 {i κ f y} (c : w933418.w151962 e.w C i y) : v115716 C e.v κ f y = e.v.ν (f y / C.θ 3 y i ^ κ) := by
  obtain ⟨-, l, q⟩ := w285094 (C := C) e.v c.1
  rw [v115716, map_div₀, map_pow, (q.trans_le ((div_le_one (e.v.ν.pos c.2.1)).1 ((map_div₀ e.v.ν _ _).symm.trans_le
    ((e.w285451 _).1 (c.2.2.1 l))))).antisymm (w255983 e.v y i)]
theorem w102355 {B : ℕ} {Z} (h : w943200 e B Z) (a : e.w.V) : w943200 e B (a.1 • Z) := ⟨w777485 (s := e.tow681938) h.1 _, fun i =>
  (map_mul _ _ _).trans_le ((mul_le_of_le_one_left (e.v.ν.nonneg _) (w420102 a)).trans (h.2 i))⟩
theorem w449071 {B j : ℕ} {Z} (h : w943200 e (B + j) Z) : ∃ Z₀, w943200 e B Z₀ ∧ Z = (p : ℂ) ^ j • Z₀ :=
  ⟨((p : ℂ) ^ j)⁻¹ • Z, ⟨w777485 (s := e.tow681938) h.1 _, fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, e.v.hp.2, inv_mul_le_iff₀' (pow_pos (inv_pos.2
      (Nat.cast_pos.2 v387606.pos)) j), ← pow_add]
    exact h.2 i⟩, (smul_inv_smul₀ (pow_ne_zero j (Nat.cast_ne_zero.2 v387606.ne_zero)) Z).symm⟩

theorem v280951 (ho : v568754.w444342) : w291528 := fun red ln w962180 w353206 pos w488423 li nb D C g w996693 => by
  obtain ⟨c₁, h, red⟩ := red D C g w996693
  obtain ⟨c₂, -, pos⟩ := pos D C g w996693
  obtain ⟨c₃, -, w488423⟩ := w488423 D C g w996693
  obtain ⟨c₄, -, li⟩ := li D C g w996693
  obtain ⟨w319233, -, nb⟩ := nb D C g w996693
  refine ⟨c₁ + c₂ + c₃ + c₄ + w319233, by omega, fun p _ e o c M k Λ P Δ ρ U ev g y E U' w521630 g' y' E' m r u a u' a' => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M k
  replace nb := (nb p e o (by omega) Λ P Δ).2 ρ
  obtain ⟨-, P₀, n0, a0⟩ := Δ.w332229
  obtain ⟨i, f₀, cd, -⟩ := e.w369873.fn 3 Δ.c a0.1
  replace w488423 := w488423 p e o (by omega) M k P₀ Δ.c _ _ ((MvPowerSeries.map e.ι).comp Δ.F) m a0 i f₀ cd
  obtain ⟨-, e2, w694113⟩ := w353206 p e.toLoc Δ.m
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 v387606.pos
  have w575353 := (inv_pos.2 p0).trans_le r
  have w125775 : ∀ (v : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) i,
      v.toRingHom.comp (MvPowerSeries.map e.ι) (.X i) = v (.X i) := fun v i => congrArg v (MvPowerSeries.map_X _ _)
  have w823203 : ∀ κ f, w042895 C e.v M κ f → ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, w135607 e.H e.μ Λ Z → w943200 e B Z → v010796 U g Z Q →
      w765278 M k Q x F → v115716 C e.v κ f x ≤ p ^ (-A)) → ∀ U' w521630 g' y' E', Δ.w662836 ρ U' w521630 g' → w765278 M k U' y' E' →
        v115716 C e.v κ f y' ≤ ρ ^ (A / B) := fun κ f b A B w858269 h U' w521630 g' y' E' u' a' => by
    obtain ⟨G, hG⟩ := w488423 κ f b
    have v : ∀ (w : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) Q g x F, Δ.w662836 ρ Q (w.toRingHom.comp
        (MvPowerSeries.map e.ι)) g → w765278 M k Q x F → v115716 C e.v κ f x = e.v.ν (w G).1 := fun w Q g x F u a => by
      have := hG w Q _ x F (((red _ _).2 ((red _ _).2 n0.1).1).2.1 Q (.inl u.1)) u.2.2.2.2.2 a
      rw [w091605 this.1, this.2]
    obtain ⟨w, rfl⟩ := e2 ev u.2.1
    obtain ⟨w', rfl⟩ := e2 w521630 u'.2.1
    refine (v w' _ _ _ _ u' a').trans_le (w694113 G w w' A ρ B w858269 ((pow_le_of_le_one (inv_pos.2 p0).le (r.trans u.2.2.2.1.le)
      w858269.ne').trans r) u.2.2.2.1 (fun i => ((congrArg e.v.ν (sub_eq_add_neg _ _)).trans_le (e.v.w173738 _ _)).trans (max_le
        (w125775 w' i ▸ u'.2.2.1 i) ((e.v.ν.map_neg _).trans_le (w125775 w i ▸ u.2.2.1 i)))) fun w'' d => ?_)
    obtain ⟨Z, Q, g'', l, s, q, n⟩ := ((nb U _ g u).2 r).2 B (w''.toRingHom.comp (MvPowerSeries.map e.ι)) w858269
      (fun x => (congrArg w'' (MvPowerSeries.map_C _ _)).trans (w''.commutes _)) fun i => by rw [w125775, w125775]; exact d i
    obtain ⟨x, F, b⟩ := (p1 M k U y E m a).2.1 Q q.1.1 n.2.2.2.2.2.2.1
    exact (v w'' _ _ _ _ n b).symm.trans_le (h Z Q x F l s q b)
  have w603763 := (p2 U g (nb U ev g u).1).1 M k y E a
  have w456816 := fun i => ((ho D).2.1 _ ((C.base 3 three_pos dvd_rfl).1.w499379 i).1).1
  have t1 : ∀ κ f, w042895 C e.v M κ f → ∀ n : ℕ, (∀ Z w, w135607 e.H e.μ Λ Z → w433119 e.tow681938 (g⁻¹ * E) Z w →
      (fun z => f (w z)) =O[𝓝 0] fun z : ℂ => ‖z‖ ^ n) → ∀ U' w521630 g' y' E', Δ.w662836 ρ U' w521630 g' → w765278 M k U' y' E' →
        v115716 C e.v κ f y' ≤ ρ ^ n := fun κ f b n h U' w521630 g' y' E' u' a' => by
    have l := (Real.continuousAt_const_rpow w575353.ne').tendsto.comp
      (((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (n : ℝ)).comp (tendsto_add_atTop_nat 1))
    rw [one_mul, Real.rpow_natCast] at l
    refine ge_of_tendsto' l fun B => (w823203 κ f b ((B + 1) * n : ℕ) (1 + (B + 1)) (by positivity) (fun Z Q x F l s q d => ?_)
      U' w521630 g' y' E' u' a').trans_eq (congrArg (ρ ^ ·) (by simp only [Function.comp]; push_cast; ring))
    obtain ⟨Z, s₀, rfl⟩ := w449071 s
    obtain ⟨w, t⟩ := w267591 ln w603763 s₀.1
    obtain ⟨i, ch, hS⟩ := li U g y E Z w m (nb U ev g u).1 a s₀ t
    obtain ⟨S, s1, s2⟩ := hS κ f b
    obtain ⟨v, w573381⟩ := w977724 w353206 e.toLoc B
    obtain ⟨S, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 fun j (q : j < n) => Subtype.ext (w399836 s1 (by
      simpa only [div_eq_mul_inv, mul_one, Function.comp_apply] using (h Z w (fun i z => l i (mul_ne_zero (pow_ne_zero _
        (Nat.cast_ne_zero.2 v387606.ne_zero)) z)) t).mul (((((w456816 i y ch.1).tendsto.comp (w828223 ln w603763 t)).pow κ).inv₀
          (pow_ne_zero κ ch.2.1)).isBigO_one ℝ)) j q)
    have := s2 v Q x F (w573381 ▸ q) d
    rw [w091605 this.1, this.2, map_mul, map_pow, Real.rpow_neg p0.le, Real.rpow_natCast, ← inv_pow, ← e.v.hp.2, pow_mul,
      ← map_pow e.v.ν, ← w573381, ← map_pow e.v.ν]
    exact (map_mul _ _ _).trans_le (mul_le_of_le_one_right (e.v.ν.nonneg _) (w420102 (v S)))
  refine ⟨fun S cl h Z w l t => ?_, fun κ f b => ⟨fun n o => t1 κ f b n (fun Z w _ t => (o.comp_tendsto
    (w828223 ln w603763 t)).trans ((w511977 ln w603763 t).norm_norm.pow n)) U' w521630 g' y' E' u' a',
      fun A B w858269 h => w823203 κ f b A B w858269 h U' w521630 g' y' E' u' a'⟩⟩
  have w384715 := (nb U' w521630 g' u').1
  have w454102 := (p2 U' g' w384715).1 M k y' E' a'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  refine (w485839 ln ho w454102 t).mono fun z q => by_contra fun n => ?_
  obtain ⟨κ, f, b, w085608, f1⟩ := (w962180 D C p e.v k₀ M wt m.1 m.2.1).2.2.1 S cl _ q.1 n
  obtain ⟨j, hj⟩ := w244142 e.toLoc Z (pow_pos (inv_pos.2 p0) 1)
  have s : w943200 e 1 ((p : ℂ) ^ j • Z) := ⟨w777485 t.1 _, hj⟩
  obtain ⟨i, ch, hS⟩ := li U' g' y' E' _ _ m w384715 a' s (w862979 t _)
  obtain ⟨T, s1, s2⟩ := hS κ f b
  obtain rfl : T = 0 := w558381 w353206 fun v _ => by
    obtain ⟨Q, q⟩ := ((p2 U' g' w384715).2 _ (w102355 s (v .X))).1
    obtain ⟨_, _, n⟩ := ((nb U' w521630 g' u').2 r).1 _ Q (w102355 s (v .X)) q fun i z => (w952639 (w952639 l _) _ i z).2
    obtain ⟨x, F, d⟩ := (p1 M k U' y' E' m a').2.1 Q q.1.1 n.2.2.2.2.2.2.1
    have := s2 v Q x F q d
    exact Subtype.ext (e.v.ν.eq_zero.1 ((ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one w575353.le u.2.2.2.1) fun j =>
      ((w091605 this.1).trans (congrArg _ this.2)).symm.trans_le (t1 κ f b j (fun Z w l t => (Asymptotics.isBigO_zero _ _).congr'
        ((h Z w l t).mono fun z m => (f1 _ m).symm) .rfl) Q _ _ x F n d)).antisymm (e.v.ν.nonneg _)))
  have w271445 : (p : ℂ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.2 v387606.ne_zero)
  exact w085608 (q.2 f b.1.1 (((((continuous_id.div_const ((p : ℂ) ^ j)).tendsto' 0 0 (zero_div _)).eventually
    ((w502178 s1).2 (map_zero _))).and (((w456816 i y' ch.1).tendsto.comp (w828223 ln w454102 t)).eventually_ne ch.2.1)).mono
      fun z d => (div_eq_zero_iff.1 (by simpa only [id, div_mul_cancel₀ z w271445, Function.comp_apply] using d.1)).resolve_right (pow_ne_zero κ d.2)))

theorem w208304 {B j : ℕ} {Z} {q : w427199 e.s.N ℂ} (h : w943200 e (B + j) Z) (a : Lie.v298013 e.H.L q) (b : ∀ i i', e.v.ν (q i i') ≤ p ^ j) :
    w943200 e B (q *ᵥ Z) := by
  obtain ⟨q', u⟩ := a.1.exists_right_inv
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 v387606.pos
  refine ⟨a.1.mul_left_eq_zero.1 (((SemiconjBy.pow_right (a.2 Z) 3).eq.symm.trans (by rw [h.1, mul_zero]))), fun i => ?_⟩
  obtain ⟨l, -, k⟩ := e.v.w173738.finset_image_add_of_nonempty (fun l => q i l * Z l) ⟨i, Finset.mem_univ i⟩
  refine k.trans ((map_mul _ _ _).trans_le ((mul_le_mul (b i l) (h.2 l) (e.v.ν.nonneg _) (by positivity)).trans_eq ?_))
  rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ p0.ne', one_pow, mul_one]
theorem w403997 {B j : ℕ} {Z} (h : w943200 e (B + j) Z) : w943200 e B Z := ⟨h.1, fun i => (h.2 i).trans (pow_le_pow_of_le_one (by positivity)
  (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 v387606.pos)) (B.le_add_right j))⟩
theorem w825371 : w638078 := fun red _ pr pos nb w875373 hk D C g w996693 => by
  obtain ⟨c₁, h, red⟩ := red D C g w996693
  obtain ⟨c₂, -, pos⟩ := pos D C g w996693
  obtain ⟨c₃, -, nb⟩ := nb D C g w996693
  obtain ⟨c₄, -, w875373⟩ := w875373 D C g w996693
  obtain ⟨w319233, -, hk⟩ := hk D C g w996693
  refine ⟨2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + w319233), by omega, fun p _ e o c M k k' Λ P P' Δ Δ' r j a A U U' A' v₁ v₂ v₃ w093647
    g₁ g₂ g₃ g₄ y E y' E' m w575353 hb u₁ w188269 u₃ u₄ mv b a₁ a₄ κ f n F or => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  replace w875373 := w875373 p e o (by omega) M
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 v387606.one_lt
  have p0 := one_pos.trans p1'
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 w575353
  have ρ : (p : ℝ)⁻¹ ≤ p ^ (-1 / r : ℝ) := (Real.rpow_neg_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le p1'.le (by
    rw [neg_div, neg_le_neg_iff]; exact div_le_self zero_le_one r1))
  have rr : ∀ {P A U : w300491 e}, v035323 P A → v035323 P U → v035323 A U := fun a b => ((red _ _).2 ((red _ _).2 a).1).2.1 _ (.inl b)
  obtain ⟨x, G, a₂⟩ := (p1 M k A y E m a₁).2.1 U (rr u₁.1 w188269.1) w188269.2.2.2.2.2.2.1
  obtain ⟨x', G', a₃⟩ := (p1 M k' A' y' E' m a₄).2.1 U' (rr u₄.1 u₃.1) u₃.2.2.2.2.2.2.1
  obtain ⟨α, w317976, w321127, w589688⟩ := (p1 M k' U' x' G' m a₃).2.2 j U k x G mv a₂
  obtain ⟨N, Ψ, w314287, w966260, w997924, w693812⟩ := pr D C p e.v j a M κ f _ m hb F ⟨α, w317976⟩
  have l₂ := ((nb P Δ).2 _ U v₂ g₂ w188269).1
  have l₃ := ((nb P' Δ').2 _ U' v₃ g₃ u₃).1
  have q := w559729.w939312 (w559729.w860305 (w550488 w188269.2.2.2.2.1)) (w550488 u₃.2.2.2.2.1)
  have w382937 : ∀ {k Q h x G}, w925012 Q h → w765278 M k Q x G → x ∈ D.X := fun l a => ((p2 _ _ l).1 M _ _ _ a).1
  have s := ((w875373 k' Λ P' Δ' _ U' v₃ g₃ x' G' A' w093647 g₄ y' E' m ρ u₃ a₃ u₄ a₄).2 _ Ψ w997924).2 (n / r) (2 + j) (by omega)
    fun Z Q' z' F' l s t' d' => by
      have s' := w208304 s q.1 b
      obtain ⟨Q, t⟩ := ((p2 U g₂ l₂).2 _ (w403997 (j := 1) s')).1
      obtain ⟨_, _, w⟩ := (((nb P Δ).2 _ U v₂ g₂ w188269).2 ρ).1 _ Q (w403997 (j := 1) s') t (w056938 q.2 fun i z => (l i z).2)
      obtain ⟨z, F₀, d⟩ := (p1 M k U x G m a₂).2.1 Q t.1.1 w.2.2.2.2.2.2.1
      obtain ⟨γ, w674276, δ, w930011, rfl⟩ := hk p e o (by omega) M k' k U' U Q' Q g₃ g₂ x' G' x G _ α Z z' F' z F₀ m l₃ l₂ a₃ a₂ w317976.1
        w321127 w589688 (w403997 s) s' t' t d' d
      have := ((w875373 k Λ P Δ _ A v₁ g₁ y E Q _ _ _ F₀ m ρ u₁ a₁ w d).2 κ f F).1 n or
      rw [← w149260, ← w149260, ← w354353, ← w354353, ← Real.rpow_mul_natCast p0.le] at this
      exact (((w693812 z' (w382937 (((p2 U' g₃ l₃).2 Z (w403997 (j := 1 + j) (add_assoc 1 1 j ▸ s))).2 Q' t').1 d')).1 _
        (w620528 v387606 w317976 w930011 w674276)).1.trans this).trans_eq (congrArg _ (by ring))
  obtain ⟨β, w704652, w113818⟩ := (w693812 y' (w382937 ((nb P' Δ').2 _ A' w093647 g₄ u₄).1 a₄)).2
  refine ⟨β, w704652, le_of_pow_le_pow_left₀ w314287.ne' (by positivity) ((w113818.trans (mul_le_mul_of_nonneg_left s
    (by positivity))).trans ?_)⟩
  rw [← Real.rpow_mul p0.le, ← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  have w : (N * (2 + j : ℕ) : ℝ) ≤ p ^ ((2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + w319233)) * (j + 1)) := by
    exact_mod_cast (Nat.mul_le_mul w966260 ((add_comm 2 j).trans_le (Nat.lt_pow_self (n := j + 1) v387606.one_lt))).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right v387606.pos (by
        nlinarith [Nat.mul_le_mul_right (j + 1) (show 1 ≤ c₁ + c₂ + c₃ + c₄ + w319233 by omega)])))
  have N2 : (0 : ℝ) < N := Nat.cast_pos.2 w314287
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left n.cast_nonneg (by positivity)
    (mul_le_mul_of_nonneg_left w (by positivity : (0 : ℝ) ≤ r ^ 2))) N2.le
  rw [show (n : ℝ) / (r ^ 2 * (N * (2 + j : ℕ))) * N = -(-1 / r * (n / r / (2 + j : ℕ))) by field_simp] at this
  push_cast at this ⊢
  linarith

end w581521.w438664.Q
