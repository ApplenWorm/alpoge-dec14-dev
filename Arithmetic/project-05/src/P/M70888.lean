import P.M94749
import P.M64476

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix NumberField IntermediateField

def w500549 (δ u : w687479) (v : Set w687479) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def w655541 (K : w158202) (δ z : w687479) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p) (γ : w115993 K),
  ‖ι δ‖ = 1 → w762857 ι 1 γ.1 → γ.1 z = z

structure w838412.w085875 {g k m : ℕ} (c : w838412 g k m) (K : w158202) (δ : w687479) :
    Prop where
  w442916 : ∀ a b : v892385 (Fin g) 8, w500549 δ (c.w071700 a) (c.w071700 '' {b' | ∃ t,
    w881019 b' = w881019 b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    w881019 l = (4 * w019135 g k) • (w881019 a + k • t) →
    ∀ i j, w655541 K δ (c.value i l / c.value j l)

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.w393261 w403962.v227629 w403962.w732699
namespace w595962

open Matrix

def w798036 {p g : ℕ} [Fact p.Prime] (ι : w456366 →+* PadicAlgCl p) (y : v892385 (Fin g) 8 →
    w456366) : Prop :=
  ∀ a b : v892385 (Fin g) 8, ∃ b' t, w881019 b' = w881019 b + 2 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

private theorem w650494 {p g : ℕ} [Fact p.Prime] {ι : w456366 →+* PadicAlgCl p}
    {y : v892385 (Fin g) 8 → w456366} : w798036 ι y ↔
    ∀ b : v892385 (Fin g) 8, ∃ b',
      (∃ l, 4 • (w680086 b' - w680086 b) = w099752 l) ∧ y b' ≠ 0 ∧ ∀ a,
      ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have w305471 (b b' : v892385 (Fin g) 8) (t) :
    w881019 b' = w881019 b + 2 • t ↔
    4 • (w680086 b' - w680086 b) = w099752 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (w305471 b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (w305471 b c t).2 q, z, le a⟩

theorem w683817.w032898 {K : w982096} [NumberField K] {A : w440208 K}
    {e : w456366 →+* ℂ} {g k : ℕ}
    (F : w683817 A e g) {Ω} {y : v892385 (Fin g) 8 →
      w456366} (k₀ : k ≠ 0) (cover : w041200 F.exp.ker Ω k)
    (rep : v760179 e y (w071700 8 Ω)) {w : w745039 K} (odd : ¬ w267244 w 2) :
    w145920 A w ↔ ∀ E : w758628 w, w798036 E.e y ∧ ∀ s : w115993 K,
      w762857 E.e 1 s.1 →
      ∀ P : w620177 A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, w568087, hy⟩ := rep
  simp only [w650494]
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨P, hP⟩ := s.w643088
  let j : w340506 (Fin g) →+ w552837.w967473 (w552837.w209709 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ w635763 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    w552837.w244067 (A := w552837.w209709 A) (j := j) ⟨F.dim_eq, s,
    ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact w467943.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (w552837.w156334 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := w467943.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (w552837.w156334 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, N₀, hj⟩ hε
  have point (c : v892385 (Fin g) 8) :
    w940000 (w560311 c) = w680086 c := by
      ext <;> simp [w680086, w940000, w560311]
  have value (c) : κ * e (y c) = X.c * e (X.θ (w560311 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.w457948.w456816 (w560311 c) :)
  have c₀ : X.c ≠ 0 := (w229436 X.w457948 0).elim fun _ => left_ne_zero_of_mul
  have w305471 (c c' : v892385 (Fin g) 8) :
    4 • (w560311 c' - w560311 c) ∈ w429632 _ ↔ ∃ l,
    4 • (w680086 c' - w680086 c) = w099752 l := by
    rw [w145018,
      show w940000 (4 • (w560311 c' - w560311 c)) = 4 • (w680086
      c' - w680086 c) by
        ext <;> simp [w680086, w940000, w560311]]
  have w269440 (E : w758628 w) (m : ℕ) : w267244 w m ↔ E.p ∣ m :=
    (w922753.w522751 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : w758628 w) :=
    w597144 (ι := E.e) b (fun q => odd ((w269440 E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c =>
    ((h E).1 c).imp fun c' q =>
    ⟨(w305471 c c').2 q.1, w906315 _ w568087 value q.2⟩⟩ γ f m R fun d => o ((w269440 E m).2 d)⟩
  obtain ⟨four, w599872⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((w269440 E m).1 d)
  exact ⟨fun c => (w599872 c).imp fun c' q =>
    ⟨(w305471 c c').1 q.1, w906315 E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.w732699
namespace w595962

open Matrix

variable {g k m n : ℕ} {K : w158202}

def w838412.w847327 (c : w838412 g k m) (γ : RingAut w687479) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, w881019 l = (4 * w019135 g k) • (w881019 a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem w838412.v225906.w539331 [NumberField K] {c : w838412 g k m} (v : c.v225906 K n) :
    ∃ A : w440208 K, w752377 A = g ∧ c.w012522 A ∧ ∀ w, ¬ w267244 w 2 →
      (w145920 A w ↔
      ∀ E : w758628 w, w798036 E.e c.w071700 ∧ ∀ s : w115993 K, w762857 E.e 1 s.1 →
        c.w847327 s.1) := by
  obtain ⟨e, Ω, κ, w976298, w568087, table⟩ := v.w551539
  have k₀ := v.ne_zero
  have M₀ : w019135 g k ≠ 0 := by
    unfold w019135 w100696
    positivity
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : v422919 (w019135 g k)
    (w881019 (0 : v892385 (Fin g) (16 * k * w019135 g k))) = 0 :=
    (congrArg _ w677266).trans (smul_zero _)
  have hy (b) : w595962.w071700 8 Ω b = κ * e (c.w071700 b) := by
    obtain ⟨b', q⟩ := w867931 (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, w944069 w976298, w360844, w497796,
      zero_add, w881204 b', q,
      show w099752 ((2 * k) • w881019 b) = (2 * k) • w099752
        (w881019 b) from map_nsmul (w089635 g) _ _, w595962.w071700,
        w881204]
    simp only [Complex.ofReal_zero, mul_zero, w922061, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := w457869 w976298 k₀ (L := c.v922057) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.w780163 w568087 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show w595962.w071700 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ w568087]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.w223354.trans (by
      simp only [c.w392247 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.w039242
  have cone := @h.w838394 _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := w976298.w643088
  have w071161 (l) {a} (q : 16 • a = v422919 (w019135 g k) (w881019 l)) :
    v760179 e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have w622566 : v760179 e c.origin (f 0) := by
    simpa only [origin, map_zero] using w071161 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : w523151 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, w281695, coord, w670872⟩ := w847612 K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨w622566.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.w129731.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.w129731.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (w511088.w560990 A (i := algebraMap K w687479) e rfl) :=
    w973172 (w552837.w209709 A) e rfl
  have rep (Q : w620177 A) : ∃ a, w511088.w560990 A e rfl Q = F.exp (T (P a)) :=
    ((F.w930496.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have w165262 (l x) (hl : w881019 l = (4 * w019135 g k) • x) : ∃ R : w620177 A,
      w511088.w560990 A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • w089635 g x))) ∧
        ∀ γ : w115993 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (w019135 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := w071161 l (a := (4 : ℝ)⁻¹ • w089635 g x) (by
      rw [v422919, hl, show w099752 (_ • x) = _ • w089635 g x from map_nsmul (w089635 g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (w281695 _ _ y).imp fun R hR => ⟨hR, fun γ => w670872 R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 w622566, fun y => ?_⟩, fun w odd =>
    (F.w032898 k₀ ⟨w976298, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ,
      w568087, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun w431396 Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have w382262 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.w382262, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (w382262 y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (w382262 y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : v760179 e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (w281695 _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact w134258.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := w134258.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := w165262 l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : w340506 (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.v922057, ∃ R : w620177 A,
        w511088.w560990 A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • w089635 g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ :=
          w158364 (m := 4 * k) (w881019 a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show w881019 (0 : v892385 (Fin g) (4 * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ :=
          w867931 (s := 4 * w019135 g k) (t := 16 * k * w019135 g k) (by
            positivity)
          (by ring) r
        obtain ⟨R, hR, iff⟩ := w165262 l _ hl
        refine ⟨R, ?_, (iff γ).2 (w431396 l a ha (t - 4 • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • w089635 g u = k • w089635 g u by module,
            (ker _).2 ((mem (k • w089635 g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]

open CategoryTheory in
theorem w926949.w916235 {A B : w440208 K} (i : w926949 A B) {w : w745039 K}
    (h : w145920 B w) : w145920 A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg w511088.w361092 (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change w376987 _ (w001536 γ) ≫ (φ P).w361092 = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem w838412.v225906.w032898 [NumberField K] {c : w838412 g k m} (v : c.v225906 K n)
    {A : w440208 K}
    (d : c.w012522 A) (w : w745039 K) (h : ¬ w267244 w 2) : w145920 A w ↔
      ∀ E : w758628 w, w798036 E.e c.w071700 ∧ ∀ s : w115993 K, w762857 E.e 1 s.1 →
        c.w847327 s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.w539331
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(w297701 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).w916235,
    (w297701 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).w916235⟩ (good w h)

end w595962

end

section

open w403962 w403962.v724242 w403962.v050459 w403962.v227629
namespace w595962

open NumberField IntermediateField

section
variable {K : w158202} [NumberField K] {g k m n : ℕ} {c : w838412 g k m}
    {A : w440208 K}

omit [NumberField K] in
theorem v699351 {w : w745039 K} (E : w758628 w) (x : 𝓞 K) :
    ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge,
    le_antisymm (w877358.w914980 (E.e.comp (algebraMap K w687479)) x)⟩

theorem w838412.v225906.w921658 (v : c.v225906 K n) (d : c.w012522 A) (x : 𝓞 K) :
    c.w085875 K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : w745039 K) (E : w758628 w),
      ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → w145920 A w := by
  have odd {w : w745039 K} (E : w758628 w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) :
    ¬ w267244 w 2 := fun o =>
    (v699351 E _).1 h (w.asIdeal.mul_mem_right x (by simpa [w267244] using o))
  refine ⟨fun h w E u => (v.w032898 d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (v699351 E' _).2 ((v699351 E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.w442916 a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : w758628 (w877358.w980628 (ι.comp (algebraMap K w687479))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (v.w032898 d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

end w595962

end
