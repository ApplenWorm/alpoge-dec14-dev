import P.M29979
import P.M92043
import P.M79231
import P.M01129

namespace w595962

open w242173.K w217432 v790910 w239205.T w123946 w892023 w357067 w357067.w664428 Matrix Filter Topology

variable {g m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {σ : RingAut ℂ}

theorem w221340 (s : w421579 Ω) {a a'} {d : ℂ} (h : ∀ b, σ (v821038 m Ω a b) = d * v821038 m Ω a' b) :
    w717140 (w619250 m Ω) σ (w443008 Ω a) (w443008 Ω a') := by
  simp only [s.w176660, Pi.smul_apply, smul_eq_mul, map_mul] at h
  exact ⟨_, funext fun b => ((eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (w561525.w714227 _))).2 (h b)).trans (by
    rw [← mul_assoc d, ← mul_assoc]
    rfl)⟩

theorem w458186 {k : ℕ} (k₀ : k ≠ 0) {z w} (h : w717140 (w619250 (4 * k) Ω) σ z w) :
    w717140 (w619250 4 Ω) σ (k • z) (k • w) := by
  have lt (a : Fin 4) : k * a < 4 * k := by nlinarith [a.2, k₀.bot_lt]
  have sub (b : w529675 (Fin g) 4) : ∃ b', ∀ z, w619250 4 Ω (k • z) b = w619250 (4 * k) Ω z b' := by
    refine ⟨(fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩), fun z => ?_⟩
    rw [w619250, w619250, show v749107 (m := 4 * k) _ = v749107 b by ext <;> simp only [v749107] <;> push_cast <;> field_simp,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, Nat.cast_mul, mul_assoc]
  refine h.imp fun c hc => funext fun b => ?_
  obtain ⟨b', e⟩ := sub b
  rw [Pi.smul_apply, e, e]
  exact congrFun hc b'

theorem w161942 {E : ℚ → w340002} {θ : w811617 (Fin g) → w340002} (h : w702885 2 E θ) {U : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)} (m₀ : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ w123946.w829584 _ → U a - a ∈ w123946.w829584 _) {a b} (ha : m • a ∈ w123946.w829584 _) (hb : m • b ∈ w123946.w829584 _) :
    E (w419095 (U a) (U b)) = E (w419095 a b) := by
  have key {a} (ha : m • a ∈ w123946.w829584 (Fin g)) : ∃ y ∈ w123946.w829584 _, U a = a + (2 * m) • y := by
    obtain ⟨b, rfl⟩ := w547089 (m := 2 * m) (by positivity) a
    exact ⟨_, hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha),
      by rw [smul_sub, add_sub_cancel, map_nsmul]⟩
  obtain ⟨x, hx, p⟩ := key ha
  obtain ⟨y, hy, q⟩ := key hb
  obtain ⟨r, -, e₁, -⟩ := w663529.w901582 ha hy
  obtain ⟨s, -, e₂, -⟩ := w663529.w901582 hx hb
  obtain ⟨t, -, e₃, -⟩ := w663529.w901582 hx hy
  rw [p, q, ← mul_one (E (w419095 a b)), ← w896446 h (r + s + 2 * m ^ 2 * t), ← h.add]
  congr 1
  simp only [w136695.w584172, map_add, map_nsmul, LinearMap.smul_apply, LinearMap.add_apply] at e₁ e₂ e₃ ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ ⊢
  push_cast
  linear_combination 2 * e₁ + 2 * e₂ + 4 * m ^ 2 * e₃

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {j : V (Fin g) →+ w632472 A e} {hσ : ∀ z ∈ K, σ (e z) = e z}

open CategoryTheory in
theorem w208490 (t : w062698 A Ω j) {n : ℕ} {a'} (h : j (n • a') = 0) : ∃ a, j (n • a) = 0 ∧ w391106 A hσ (j a) = j a' := by
  obtain ⟨a, ha⟩ := t.w069986 (w391106 A (σ := σ.symm) (fun z m => σ.symm_apply_eq.2 (hσ z m).symm) (j a'))
  refine ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, h, map_zero], ?_⟩
  rw [ha]
  refine v790910.w300491.ext ?_
  change v790910.w756521 (σ : ℂ →+* ℂ) ≫ v790910.w756521 (σ.symm : ℂ →+* ℂ) ≫ (j a').v207258 = _
  rw [← Category.assoc, ← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp]
  simp

theorem w926444 (t : w062698 A Ω j) (h : ∀ (n : ℕ) a a', n ≠ 0 → j (n • a) = 0 → w391106 A hσ (j a) = j a' →
    w717140 (w619250 4 Ω) σ (w443008 Ω a) (w443008 Ω a')) {a a'} (p : w391106 A hσ (j a) = j a') :
    w717140 (w619250 4 Ω) σ (w443008 Ω a) (w443008 Ω a') := by
  have s := t.sg
  obtain ⟨Λ, -, w420966⟩ := w532184 s
  obtain ⟨P, hP⟩ := s.w867373
  obtain ⟨q, hq⟩ := t.v650697 hσ (P a')
  have key : ∀ i l, q (P a') i * w619250 4 Ω (P a') l = q (P a') l * w619250 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (w420966.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (w602049 a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨⟨n, v, n₀, r⟩, _, w⟩ => ?_)
    obtain ⟨k, k₀, hk⟩ := t.ker.2
    obtain ⟨b₀, z, y⟩ := w208490 (hσ := hσ) t (n := k * n) (a' := b) (by
      rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, r, hk _ (w118873.2 ⟨v, rfl⟩)])
    obtain ⟨d, hd⟩ := w _ _ y (by rw [hP])
    obtain ⟨c, hc⟩ := h _ _ _ (mul_ne_zero k₀ n₀) z y
    have d0 : d ≠ 0 := fun z => (w697240 (w993465 s) σ).ne b₀ (by rw [hd, z, zero_smul])
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun hc i
    simp only [s.w176660, map_mul, e2, Pi.smul_apply, smul_eq_mul] at e1
    refine mul_left_cancel₀ d0 ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← e1, ← e1, hP]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (s.w937067 (m := 4) (by decide) four_ne_zero a')
  refine w221340 s (d := d * q (P a') l / v821038 4 Ω a' l) fun i => ?_
  rw [congrFun hd i, div_mul_eq_mul_div, eq_div_iff hl, s.w176660, ← hP]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, mul_left_comm (q _ i), key, mul_left_comm _ (q _ l), ← mul_assoc]

theorem w358078 [NumberField K] (t : w062698 A Ω j) (principal : ∀ l, j (w502884 l) = 0) {M : ℕ} (M₀ : M ≠ 0) (w376869 : 8 ∣ M)
    (root : σ (ex (1 / 8)) = ex (1 / 8)) (fixed : ∀ P, (4 * M ^ 2) • P = 0 → w391106 A hσ P = P) :
    (∀ b : w529675 (Fin g) M, σ (w855666 b) = w855666 b) ∧
      ∀ a a', w391106 A hσ (j a) = j a' → w717140 (w619250 M Ω) σ (w443008 Ω a) (w443008 Ω a') := by
  have s := t.sg
  obtain ⟨P, hP⟩ := s.w867373
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨_, _, X, π, w774495, rfl, hπ⟩ := w954979 t hε
  obtain ⟨γ, hγ⟩ := w488465 e hσ
  have inj := v790910.w350878 A (i := algebraMap K w340002) e rfl
  have ker (a) : j a = 0 ↔ a ∈ w433119 g := ⟨fun h => t.ker.1 h, fun h => (w118873.1 h).elim fun l q => q ▸ principal l⟩
  have act (Q : v790910.w207321 A) : w391106 A hσ (v790910.w300491.map A e rfl Q) = v790910.w300491.map A e rfl (γ • Q) :=
    (w409063.w462507 rfl _ _ (w509223 hσ) Q).trans (w409063.w462507 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * M ^ 2) (Q : v790910.w207321 A) (h : n • Q = 0) : γ • Q = Q := inj ((act Q).symm.trans
    (fixed _ (d.elim fun c q => by rw [← map_nsmul, q, mul_nsmul, h, nsmul_zero, map_zero])))
  have zero (a) (h : a ∈ w123946.w829584 _) : π (1 • a) = 0 := inj (by rw [one_smul, hπ, map_zero, ker, w959501]; exact h)
  obtain ⟨c, θ, w457948, law⟩ := (w774495.v482476 one_ne_zero zero).v008408
  replace law := law γ (w774495.w384715 one_ne_zero zero (e.injective (by rw [← hγ, hε]; simpa using root))
    (fix ((w376869.trans (dvd_pow_self M two_ne_zero)).mul_left 4)))
  have w178655 := X.w691979.w178655 2 le_rfl
  have up {m n : ℕ} {a : w811617 (Fin g)} (d : m ∣ n) (h : m • a ∈ w123946.w829584 _) : n • a ∈ w123946.w829584 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one {N : ℕ} {U : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)} (u : ∀ a, (4 * M ^ 2 * N) • a ∈ w123946.w829584 _ → Unit →
      γ • π a = π (U a)) (a) (h : (4 * M ^ 2) • a ∈ w123946.w829584 _) : U a - a ∈ w123946.w829584 _ := w774495.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← u a (up (dvd_mul_right _ _) h) (),
      fix dvd_rfl _ (by rw [← map_nsmul, ← zero _ h, one_smul]), sub_self])
  have c₀ : c ≠ 0 := (w335630 w457948 0).elim fun _ => left_ne_zero_of_mul
  have mem (a) : w443008 X.Ω a ∈ v610481 X.Ω ↔ j a = 0 := by
    rw [ker, w118873]
    exact ⟨fun ⟨l, q⟩ => ⟨_, P.injective (by rw [hP, ← q]; exact (w996971 _ l).symm)⟩,
      fun ⟨l, q⟩ => ⟨Sum.elim l.1 l.2, q ▸ (w996971 _ _).symm⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {a} (h : j (n • a) = 0) : ∃ b, v382633 b = a := w663529.w831424
    ((w118873.1 ((ker _).1 h)).elim fun l q => ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n a).trans q⟩)
  have val (m a b) : v821038 m X.Ω (v382633 a) b = c * e (w972854 m ε θ a b) := by
    rw [← w407663.w689758, w123946.w972854, w123946.w972854, map_mul, w457948.ex, w457948.w456816, mul_left_comm]
  have tor {m : ℕ} (h : Even m) (m₀ : m ≠ 0) : v261831 e (v610481 X.Ω) (w619250 m X.Ω) :=
    have k := w037338 s h m₀
    ⟨k.1, k.2, k.4, k.3, k.5, fun z n n₀ q => by
      obtain ⟨a, rfl⟩ := P.surjective z
      rw [← map_nsmul, hP, mem] at q
      obtain ⟨a, rfl⟩ := rat n₀ q
      exact ⟨_ * c, w972854 m ε θ a, hP ▸ ((eq_inv_smul_iff₀ (w561525.w714227 _)).2 (s.w176660 m (v382633 a)).symm).trans
        (funext fun b => by rw [Pi.smul_apply, val]; exact (mul_assoc _ _ _).symm)⟩⟩
  have fin {m : ℕ} (h : Even m) (d : m ∣ M) (n : ℕ) (a a') (n₀ : n ≠ 0) (q : j (n • a) = 0)
      (p : w391106 A hσ (j a) = j a') : w717140 (w619250 m X.Ω) σ (w443008 X.Ω a) (w443008 X.Ω a') := by
    have m₀ := ne_zero_of_dvd_ne_zero M₀ d
    obtain ⟨a, rfl⟩ := rat n₀ q
    replace q := up (dvd_mul_left n (4 * M ^ 2)) (w871522.1 ((ker _).1 q))
    obtain ⟨U, ⟨-, u₁⟩, w188269⟩ := law (4 * M ^ 2 * n) (by positivity)
    refine (w164218 (tor h m₀) (w221340 s (a' := v382633 (U a)) (d := σ c / c) fun b => ?_)).2 (by
      rw [← hP, ← map_sub, hP, mem, map_sub, ← p, ← hπ, ← hπ, act]
      exact sub_eq_zero.2 (congrArg _ (w188269 a q ()).symm))
    obtain ⟨y, y₁, y₂, y₃⟩ := w286834 w178655 m₀ (fun x k => one w188269 x
      (up (mul_dvd_mul (by decide) (pow_dvd_pow_of_dvd d 2)) k)) (w938414.w454351 m₀ b)
    have w477336 := up ((d.trans (dvd_pow_self M two_ne_zero)).mul_left 4 |>.mul_right n) (w938414.w454351 m₀ b)
    have w342685 : (4 * M ^ 2 * n) • m • a ∈ w123946.w829584 _ := by rw [smul_comm]; exact nsmul_mem q m
    have w855738 := (w603196 s one_ne_zero).w443008 (m • U a + w837989 b) y y₁
    beta_reduce at w855738
    rw [w457948.w456816, w457948.w456816, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at w855738
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, w972854, w972854, map_mul γ.1,
      (u₁ _ w477336).2 _ w342685, (u₁ _ (by rw [smul_add]; exact add_mem w342685 w477336)).1, map_add, map_nsmul, y₂, ← add_assoc, w855738,
      ← mul_assoc, ← w178655.add, ← mul_one (ε (w419095 (w837989 b) _)), ← y₃, ← w178655.add]
    congr 4
    simp only [w419095, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (m • U a).1,
      dotProduct_comm (m • U a).2]
    ring
  have ev : Even M := even_iff_two_dvd.2 (.trans (by decide) w376869)
  refine ⟨fun b => ?_, fun a a' p => ?_⟩
  · have := NeZero.mk M₀
    obtain ⟨U, ⟨-, u₁⟩, w188269⟩ := law (4 * M ^ 2 * 1) (by positivity)
    have d : M ∣ 4 * M ^ 2 * 1 := ⟨4 * M, by ring⟩
    rw [show w855666 b = e (ε (w419095 (w837989 (b.1, 0)) (w837989 (0, b.2)))) by
      simp [hε, w855666, w419095, w837989, v749107, w040329, dotProduct], hγ, (u₁ _ (up d (w938414.w454351 M₀ _))).2 _
      (up d (w938414.w454351 M₀ _)), w161942 w178655 M₀ (fun x k => one w188269 x (up ⟨2, by ring⟩ k)) (w938414.w454351 M₀ _)
      (w938414.w454351 M₀ _)]
  obtain ⟨φ, hφ⟩ : ∃ φ, w850312 (Λ := v610481 X.Ω) (w619250 M X.Ω) σ φ := by
    refine w173335.w113294 (tor ev M₀) hγ (fun z n n₀ q => ?_) fun w w' n n₀ q q' => ?_
    · obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', ha⟩ := t.w069986 (w391106 A hσ (j a))
      rw [← map_nsmul, hP, mem] at q
      exact ⟨_, hP ▸ fin ev dvd_rfl n _ _ n₀ q ha.symm⟩
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    rw [← map_nsmul, hP, mem] at q q'
    obtain ⟨a, ha, ha'⟩ := w208490 (hσ := hσ) t q
    obtain ⟨b, hb, hb'⟩ := w208490 (hσ := hσ) t q'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨fin ev dvd_rfl n _ _ n₀ ha ha', fin ev dvd_rfl n _ _ n₀ hb hb', fin ev dvd_rfl n _ _ n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩
  have four := w926444 t (fin (by decide) (.trans (by decide) w376869)) p
  obtain ⟨k, rfl⟩ := (show 4 ∣ 8 by decide).trans w376869
  have k₀ := right_ne_zero_of_mul M₀
  obtain ⟨z, hz⟩ : ∃ z, k • z = w443008 X.Ω a :=
    ⟨(k : ℂ)⁻¹ • _, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀)]⟩
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (φ z)
  rw [← hz] at four ⊢
  refine hφ _ _ ?_
  rw [QuotientAddGroup.mk_nsmul, map_nsmul, ← hw, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem]
  exact (w164218 (tor (by decide) four_ne_zero) (w458186 k₀ (hφ _ _ hw.symm))).1 four

end w595962
