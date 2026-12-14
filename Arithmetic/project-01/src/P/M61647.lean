import P.M18342
import P.M72936
import P.M84162

namespace w595962

open w242173.K w242173.K.w561525 Matrix w807688

variable {g k m n : ℕ} {K : w870640}

def w838412.w847327 (c : w838412 g k m) (γ : RingAut w340002) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, up l = (4 * w019135 g k) • (up a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem w838412.v225906.w539331 [NumberField K] {c : w838412 g k m} (v : c.v225906 K n) :
    ∃ A : w589644 K, dim A = g ∧ c.w012522 A ∧ ∀ w, ¬ w385141 w 2 → (w966096 A w ↔
      ∀ E : v200799 w, w798036 E.e c.w071700 ∧ ∀ s : v419327 K, w963085 E.e 1 s.1 → c.w847327 s.1) := by
  obtain ⟨e, Ω, κ, w976298, w568087, table⟩ := v.w551539
  have k₀ := v.ne_zero
  have M₀ : w019135 g k ≠ 0 := by
    unfold w019135 w100696
    positivity
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : v422919 (w019135 g k) (up (0 : w529675 (Fin g) (16 * k * w019135 g k))) = 0 :=
    (congrArg _ w488219).trans (smul_zero _)
  have hy (b) : w595962.w071700 8 Ω b = κ * e (c.w071700 b) := by
    obtain ⟨b', q⟩ := w467824 (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, w791820 w976298, v159054, w313575, zero_add, w971033 b', q,
      show w502884 ((2 * k) • up b) = (2 * k) • w502884 (up b) from map_nsmul (w089635 g) _ _, w595962.w071700, w971033]
    simp only [Complex.ofReal_zero, mul_zero, w287139, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := w457869 w976298 k₀ (L := c.v922057) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.w780163 w568087 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show w595962.w071700 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ w568087]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.w223354.trans (by
      simp only [c.w392247 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.w039242
  have cone := @h.w838394 _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := w976298.w867373
  have w071161 (l) {a} (q : 16 • a = v422919 (w019135 g k) (up l)) : v760179 e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have w622566 : v760179 e c.origin (f 0) := by
    simpa only [origin, map_zero] using w071161 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : w807688.v050344 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, w281695, coord, w670872⟩ := w847612 K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨w622566.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.w129731.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.w129731.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (w300491.map A (i := algebraMap K w340002) e rfl) := v790910.w350878 (w357067.w664428.w321856 A) e rfl
  have rep (Q : w207321 A) : ∃ a, w300491.map A e rfl Q = F.exp (T (P a)) :=
    ((F.w930496.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have w165262 (l x) (hl : up l = (4 * w019135 g k) • x) : ∃ R : w207321 A,
      w300491.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • w089635 g x))) ∧ ∀ γ : v419327 K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (w019135 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := w071161 l (a := (4 : ℝ)⁻¹ • w089635 g x) (by
      rw [v422919, hl, show w502884 (_ • x) = _ • w089635 g x from map_nsmul (w089635 g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (w281695 _ _ y).imp fun R hR => ⟨hR, fun γ => w670872 R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 w622566, fun y => ?_⟩, fun w odd =>
    (F.w032898 k₀ ⟨w976298, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ, w568087, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun w431396 Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have w382262 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.w382262, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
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
    exact w308501.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := w308501.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := w165262 l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.v922057, ∃ R : w207321 A,
        w300491.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • w089635 g l))) ∧ γ • R = R := fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ := v040221 (m := 4 * k) (up a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show up (0 : w529675 (Fin g) (4 * k)) = 0 from rfl, zero_add, zero_add] at hu
        obtain ⟨l, hl⟩ := w467824 (s := 4 * w019135 g k) (t := 16 * k * w019135 g k) (by positivity)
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
theorem w926949.w916235 {A B : w589644 K} (i : w926949 A B) {w : w793557 K} (h : w966096 B w) : w966096 A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg w300491.hom (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change w985940 _ (w815726 γ) ≫ (φ P).hom = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem w838412.v225906.w032898 [NumberField K] {c : w838412 g k m} (v : c.v225906 K n) {A : w589644 K}
    (d : c.w012522 A) (w : w793557 K) (h : ¬ w385141 w 2) : w966096 A w ↔
      ∀ E : v200799 w, w798036 E.e c.w071700 ∧ ∀ s : v419327 K, w963085 E.e 1 s.1 → c.w847327 s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.w539331
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(w297701 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).w916235,
    (w297701 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).w916235⟩ (good w h)

end w595962
