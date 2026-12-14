import P.M83929

section

open w403962.v724242 w403962.v050459 w403962.v227629
namespace w595962

open NumberField IntermediateField

section
variable {K : w158202} [NumberField K] {g k m n : ℕ} {c : w838412 g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem w253231 {A : w440208 K} (x : 𝓞 K) :
    (∀ (w : w745039 K) (E : w758628 w), ‖E.e (x : K)‖ = 1 → w145920 A w) ↔
    (∀ (w : w745039 K) (E : w758628 w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 →
      w145920 A w) ∧
      ∀ (w : w745039 K) (E : w758628 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        w145920 A w := by
  simp only [v699351]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by
      simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

end

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699
namespace w595962

open Matrix NumberField

variable {g k m n : ℕ} {K : w158202}

private theorem w951904 :
    Function.Injective (w881019 : v892385 (Fin g) m → _) :=
  fun _ _ e =>
  Prod.ext (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.fst e) i)))
    (funext fun i => Fin.ext (Int.natCast_inj.1 (congrFun (congrArg Prod.snd e) i)))

private theorem w702363 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    {a : v892385 (Fin g) t}
    {x} (e : w881019 a = s • x) :
    ∃ b : v892385 (Fin g) r, w881019 b = x := by
  subst h
  have one (u : Fin (s * r)) (z : ℤ) (e : ((u : ℕ) : ℤ) = s • z) :
    ∃ v : Fin r, ((v : ℕ) : ℤ) = z := by
    have p : (0 : ℤ) < s := Nat.cast_pos.2 s₀.bot_lt
    have q : ((u : ℕ) : ℤ) < s * r := by exact_mod_cast u.2
    rw [nsmul_eq_mul] at e
    lift z to ℕ using nonneg_of_mul_nonneg_right (e ▸ Nat.cast_nonneg _) p
    exact ⟨⟨z, Int.ofNat_lt.1 (lt_of_mul_lt_mul_left (e ▸ q) p.le)⟩, rfl⟩
  choose u hu using fun i => one _ _ (congrFun (congrArg Prod.fst e) i)
  choose v w573381 using fun i => one _ _ (congrFun (congrArg Prod.snd e) i)
  exact ⟨(u, v), Prod.ext (funext hu) (funext w573381)⟩

theorem w838412.v225906.w911203 [NumberField K] {c : w838412 g k m} (v : c.v225906 K n) :
    ∃ (A : w440208 K) (e : w687479 →+* ℂ) (F : w683817 A e g) (Ω : _) (κ : ℂ),
      c.w012522 A ∧
      w041200 F.exp.ker Ω k ∧ κ ≠ 0 ∧ (∀ l, w881019 l = 0 → ∀ b,
        w498431 Ω (w680086 b) = κ * e (c.table l b)) ∧
      ∀ r s : ℕ, r ≠ 0 → s * r = 16 * w019135 g k → ∀ γ : w115993 K,
        (∀ P : w620177 A, r • P = 0 → γ • P = P) ↔
        ∀ l, ∀ a ∈ c.classes, ∀ t, w881019 l = s • (w881019 a + k • t) →
          ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
  obtain ⟨e, Ω, κ, w976298, w568087, table⟩ := v.w551539
  have k₀ := v.ne_zero
  have M₀ : w019135 g k ≠ 0 := by
    unfold w019135 w100696
    positivity
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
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
  have w647547 (b) : w498431 Ω (w680086 b) = κ * e (c.table 0 b) := by
    rw [← table, t₀, w944069 w976298, w360844, w497796, zero_add]
    simp only [Complex.ofReal_zero, mul_zero, w922061, one_mul]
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
  have w165262 {r s : ℕ} (r₀ : r ≠ 0) (sr : s * r = 16 * w019135 g k) (l x)
    (hl : w881019 l = s • x) : ∃ R : w620177 A,
      w511088.w560990 A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • w089635 g x))) ∧
        ∀ γ : w115993 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (w019135 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have y := w071161 l (a := (r : ℝ)⁻¹ • w089635 g x) (by
      rw [v422919, hl, show w099752 (_ • x) = _ • w089635 g x from map_nsmul (w089635 g) _ _]
      match_scalars
      field_simp
      exact_mod_cast sr.symm.trans (mul_comm s r))
    exact (w281695 _ _ y).imp fun R hR => ⟨hR, fun γ => w670872 R _ γ ((coord R _ _ hR).2 y)⟩
  have cancel {r : ℕ} (r₀ : r ≠ 0) (x : w340506 (Fin g)) :
    r • (r : ℝ)⁻¹ • x = x ∧ (r : ℝ)⁻¹ • r • x = x := by
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0),
      inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0), and_self]
  refine ⟨A, e, F, Ω, κ, ⟨ch, (coord 0 _ 0 (by simp)).2 w622566, fun y => ?_⟩,
    ⟨w976298, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩, w568087,
    fun l hl => w951904 (hl.trans rfl : w881019 l = w881019 0) ▸ w647547,
    fun r s r₀ sr γ => ⟨fun four l a ha t hl => ?_, fun w431396 Q hQ => ?_⟩⟩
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
  · obtain ⟨R, hR, iff⟩ := w165262 r₀ sr l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero, (cancel r₀ _).1]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have := NeZero.mk (mul_ne_zero r₀ k₀)
    have all : ∀ l ∈ c.v922057, ∃ R : w620177 A,
        w511088.w560990 A e rfl R = F.exp (T (P ((r : ℝ)⁻¹ • w089635 g l))) ∧ γ • R = R :=
          fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨x, hr⟩ :=
          w158364 (m := r * k) (w881019 a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show w881019 (0 : v892385 (Fin g) (r * k)) = 0 from rfl, zero_add,
          zero_add] at hu
        obtain ⟨l, hl⟩ := w867931 (s := s) (t := 16 * k * w019135 g k)
          (left_ne_zero_of_mul (sr.trans_ne (by positivity))) (by rw [← mul_assoc, sr]; ring) x
        obtain ⟨R, hR, iff⟩ := w165262 r₀ sr l _ hl
        refine ⟨R, ?_, (iff γ).2 (w431396 l a ha (t - r • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            natCast_zsmul, mul_smul, (cancel r₀ _).2,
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
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (r • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, (cancel r₀ _).2])]

theorem w838412.v225906.w644295 {K : w158202} [NumberField K] {g k m n : ℕ}
    {c : w838412 g k m} (v : c.v225906 K n)
    (nine : 9 ∣ k) (w129731 : ∀ B : w440208 K, w752377 B = g → c.w012522 B →
      w702416 B) {A : w440208 K} (d : c.w012522 A)
    (x : 𝓞 K) : c.w367364 K ((3 * x : 𝓞 K) : K) ↔
      ∀ (w : w745039 K) (E : w758628 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 →
        w145920 A w := by
  obtain ⟨B, e, F, Ω, κ, d', cover, w568087, table, w431396⟩ := v.w911203
  have k₀ := v.ne_zero
  obtain ⟨k, rfl⟩ := nine
  have s₀ : 16 * k ≠ 0 := by omega
  have w437849 : 16 * (9 * k) / 9 = 16 * k := by omega
  have e₃ : 16 * (9 * k) / 3 = 3 * (16 * k) := by omega
  have : NeZero (16 * (9 * k) * w019135 g (9 * k)) := ⟨by simp [w019135, w100696, k₀]⟩
  choose u hu using w867931 (g := g) (r := 9) (t := 16 * (9 * k)) s₀ (by ring)
  have rep : v760179 e (fun b => c.table 0 (u b)) (w595962.w071700 9 Ω) :=
    ⟨κ, w568087, funext fun b => by
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine .trans (congrArg (w498431 Ω) ?_) (table 0 rfl (u b))
    rw [w881204 (u b), hu,
      show w099752 ((16 * k) • w881019 b) = (16 * k) • w099752
      (w881019 b) from map_nsmul (w089635 g) _ _, w881204]
    push_cast
    match_scalars
    field_simp⟩
  have iso (w) : w145920 A w ↔ w145920 B w := by
    obtain ⟨a, a₀, ha⟩ := d
    obtain ⟨b, b₀, hb⟩ := d'
    exact ⟨(w297701 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).w916235,
      (w297701 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).w916235⟩
  have good {w : w745039 K} (E : w758628 w) (h : ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1) :=
    (iso w).trans
    (F.w486358 k₀ cover rep (w129731 B F.dim_eq d') fun o =>
      (v699351 E _).1 h (w.asIdeal.mul_mem_right x (by simpa [w267244] using o)))
  have three := w431396 3 (16 * w019135 g (9 * k) / 3) three_ne_zero
    (Nat.div_mul_cancel ⟨16 * (16 * (3 * k) * w100696 g (16 * (9 * k))), by
      rw [w019135]; ring⟩)
  have lift {a : v892385 (Fin g) (16 * (9 * k))} {t} (h : w881019 a = (16 * k) • t) :
    ∃ b, u b = a ∧ w881019 b = t :=
    (w702363 (r := 9) s₀ (by ring) h).imp fun b q => ⟨w951904 (by
      rw [hu, q, h]), q⟩
  refine ⟨fun h w E o => (good E o).2 fun E' => ?_, fun h => ?_⟩
  · replace o := (v699351 E' _).2 ((v699351 E _).1 o)
    refine ⟨fun a b => ?_, fun s f => (three s).2 fun l a ha t q i j =>
      h.fixed l a ha t q i j E'.p E'.e s o f⟩
    obtain ⟨_, ⟨b', ⟨t, q⟩, rfl⟩, z⟩ :=
      h.w442916 0 rfl (u a) (u b) ⟨_, w437849 ▸ hu a⟩ ⟨_, w437849 ▸ hu b⟩ E'.p E'.e o
    obtain ⟨b', rfl, q'⟩ :=
      lift (t := w881019 b + 3 • t) (by
        rw [q, hu, e₃, smul_add, mul_comm 3, mul_smul (16 * k)])
    exact ⟨b', t, q', z⟩
  have key (p : ℕ) [Fact p.Prime] (ι : w687479 →+* PadicAlgCl p) (o : ‖ι ((3 * x : 𝓞 K) : K)‖ = 1) :=
    let E : w758628 (w877358.w980628 (ι.comp (algebraMap K w687479))) :=
      ⟨p, ι, fun _ => Iff.rfl⟩
    (good E o).1 (h _ E o) E
  refine ⟨?_, fun l a ha t q i j p _ ι s o f => (three s).1 ((key p ι o).2 s f) l a ha t q i j⟩
  rintro l hl a b ⟨s, hs⟩ ⟨t, ht⟩ p _ ι o
  obtain rfl : l = 0 := w951904 hl
  obtain ⟨a, rfl, -⟩ := lift (w437849 ▸ hs)
  obtain ⟨b, rfl, -⟩ := lift (w437849 ▸ ht)
  obtain ⟨b', t', q, z⟩ := (key p ι o).1 a b
  exact ⟨_, ⟨u b', ⟨t', by rw [hu, hu, q, e₃, smul_add, mul_comm 3, mul_smul (16 * k)]⟩, rfl⟩, z⟩

end w595962

end
