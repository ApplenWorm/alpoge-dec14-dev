import P.M82381
import P.M02884

namespace w595962

open w242173.K w242173.K.w561525 Matrix w807688

variable {g k m n : ℕ} {K : w870640}

theorem w308501 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ v610481 Ω ↔ ∃ l, w443008 Ω (w502884 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      w443008 Ω (w502884 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [w443008, w502884, w040329, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, w573381⟩ => ⟨_, (e v).symm.trans w573381⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem w467824 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t) (b : w529675 (Fin g) r) :
    ∃ b' : w529675 (Fin g) t, up b' = s • up b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [up, f]⟩

namespace w838412
variable (c : w838412 g k m)

def v922057 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := .closure {x | ∃ a ∈ c.classes, ∃ t, x = up a + k • t}

theorem w392247 (k₀ : k ≠ 0) (b : w529675 (Fin g) (16 * k)) :
    c.w779492 b ↔ w101243 (c.v922057.map (w089635 g)) ((16 : ℝ) • v749107 b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, sym ((16 : ℝ) • v749107 b) (w089635 g l) = z) ↔ (k : ℤ) ∣ (up b).1 ⬝ᵥ l.2 - (up b).2 ⬝ᵥ l.1 := by
    rw [w971033, smul_smul, w370283, show w089635 g l = w502884 l from rfl, w319795,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add, dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q => simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p => simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end w838412

theorem w828499 (good : w299474) : w842928 := by
  intro g k m c K _ n hn v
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
  have hy (b) : w071700 8 Ω b = κ * e (c.w071700 b) := by
    obtain ⟨b', q⟩ := w467824 (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, w791820 w976298, v159054, w313575, zero_add, w971033 b', q,
      show w502884 ((2 * k) • up b) = (2 * k) • w502884 (up b) from map_nsmul (w089635 g) _ _, w071700, w971033]
    simp only [Complex.ofReal_zero, mul_zero, w287139, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := w457869 w976298 k₀ (L := c.v922057) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.w780163 w568087 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show w071700 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ w568087]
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
  refine ⟨A, (good K A e g F Ω k n c.w071700 hn k₀ ⟨w976298, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_,
    fun z q => ?_⟩ ⟨κ, w568087, funext hy⟩).2 ⟨v.w442916, fun w E γ Q hp hγ hQ => ?_⟩, ch,
    (coord 0 _ 0 (by simp)).2 w622566, fun y => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact w308501.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := w308501.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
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
        have M₁ : (w019135 g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
        have y := w071161 l (a := (4 : ℝ)⁻¹ • w089635 g (up r)) (by
          rw [v422919, hl, show w502884 (_ • up r) = _ • w089635 g (up r) from map_nsmul (w089635 g) _ _]
          match_scalars
          field_simp
          norm_num)
        obtain ⟨R, hR⟩ := w281695 _ _ y
        refine ⟨R, ?_, (w670872 R _ γ ((coord R _ _ hR).2 y)).2 fun i j => v.w595605 l a ha (t - 4 • u) ?_ i j
          E.p E.e γ.1 hp hγ⟩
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

end w595962
