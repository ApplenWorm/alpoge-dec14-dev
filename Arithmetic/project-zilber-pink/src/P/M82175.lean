module
public import P.M85044
public import P.M40635
public import P.M03215
public import P.M48255
public import P.M93608

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189.w098341
open w357961 w903466 v767560

namespace w486722

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w869434 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (w904492.w781849 x e).map φ = w904492.w781849 (φ x.1, φ x.2) e := by
  ext i j
  simp [w904492.w781849, map_mul, map_pow]

theorem w284442 {K : Type} [Field K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A B : M.Sub ι) : w919496.rel (A.map t) (B.map t) ≤ w919496.rel A B := by
  rw [← w322504.w377411, ← w322504.w377411]
  exact ENNReal.toReal_mono (w322504.w306537 _ _) (w924590.w112482 _ t A B)

theorem w184832 {k : ℕ} (E : h.w555175 k) (p : v921748 L) {E₁ E₂ : w904492.v999155 (h.A.res p.1.P).M k}
    (h₁ : E.w540751 p E₁) (h₂ : E.w540751 p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', w092209, ap', z', R', it'⟩
  obtain ⟨hg1, w922698, hR1⟩ := h₁
  obtain ⟨hg2, hz2, w043364⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (w922698 v).trans (hz2 v).symm
  have w694113 : R = R' := hR1.trans w043364.symm
  subst e1 e2 w694113
  rfl

theorem w437097 {k : ℕ} (E : h.w555175 k) (q : v921748 L) (E' : w904492.v999155 (h.A.res q.1.P).M k) (hE : E.w540751 q E')
    (e : ℕ) : 0 ≤ w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) := by
  have h1 := w322504.w367611.monotone (h.w864523 E q E' hE e)
  rw [(h.res q).w884336] at h1
  linarith

theorem w028376 {k : ℕ} (E : h.w555175 k) (p : 𝓞 L × 𝓞 L) (q : v921748 L) (e : ℕ) :
    ((h.res q).red (E.w977455 e e)).map (w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e) ≤
      (h.res q).red ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) := by
  have w000881 : toF (w904492.w781849 p e) = w904492.w781849 ((p.1 : L), (p.2 : L)) e := w869434 _ p e
  have w597734 : (w904492.w781849 p e).map q.1.ι = w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e := w869434 _ p e
  rw [← w000881, ← w597734]
  exact (h.res q).w738573 _ _

theorem w430113 {k : ℕ} (E : h.w555175 k) (p : 𝓞 L × 𝓞 L) (q : v921748 L) (e : ℕ) :
    0 ≤ w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) -
      w322504.w553964 (M := (h.A.res q.1.P).M) (((h.res q).red (E.w977455 e e)).map (w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e)) := by
  have h1 := w322504.w367611.monotone (w028376 h E p q e)
  rw [(h.res q).w884336] at h1
  linarith

theorem w836243 {k : ℕ} (E : h.w555175 k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) (q : v921748 L)
    (E' : w904492.v999155 (h.A.res q.1.P).M k) (hE : E.w540751 q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) (e : ℕ) :
    w919496.v560712 ((h.res q).red ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)))
        ((E'.w977455 e e).map (w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e)) ≤
      2 * ((w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) -
        w322504.w553964 (M := (h.A.res q.1.P).M) (((h.res q).red (E.w977455 e e)).map (w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e))) +
        w919496.rel ((h.res q).red (E.w977455 e e)) (E'.w977455 e e)) +
      (w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e)) := by
  have hxa := w028376 h E p q e
  set a := (h.res q).red ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) with ha
  set b := (E'.w977455 e e).map (w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e) with hb
  set x := ((h.res q).red (E.w977455 e e)).map (w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e) with hx
  have hla : w322504.w553964 (M := (h.A.res q.1.P).M) a =
      w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) := (h.res q).w884336 _
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    have w860464 : p.1 = 0 := by exact_mod_cast h1
    have h2' : p.2 = 0 := by exact_mod_cast h2
    exact Prod.ext w860464 h2'
  have w446975 : w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) = E.w687699 e := by
    rw [← E.w515711 e hp', w904492.w657597.w453610 _ hp', E.w541162]
  have w120960 : w322504.w553964 b = E'.w687699 e := by
    rw [hb, ← E'.w515711 e hq, w904492.w657597.w453610 _ hq, E'.w541162]
  have w064738 : w919496.rel a b ≤ w919496.rel a x + w919496.rel x b := w919496.w668624 _ _ _
  have hax : w919496.rel a x = w322504.w553964 a - w322504.w553964 x := by
    rw [w919496.w759258, sup_eq_left.2 hxa, w322504.w230914, w322504.w230914]
  have hxb : w919496.rel x b ≤ w919496.rel ((h.res q).red (E.w977455 e e)) (E'.w977455 e e) :=
    w284442 _ _ _
  have hd : w919496.v560712 a b = 2 * w919496.rel a b + (w322504.w553964 b - w322504.w553964 a) := by
    have w573381 := w919496.w557622 a b
    rw [w322504.w230914, w322504.w230914] at w573381
    rw [w919496.w189959]
    linarith
  have hg1 := w437097 h E q E' hE (e - 1)
  have w712491 : E'.w687699 e - E.w687699 e ≤ w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) := by
    unfold w904492.v999155.w687699
    linarith
  rw [hd]
  linarith

end w486722

namespace w486722

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w889613 {k : ℕ} (E : h.w555175 k) (c : ℝ) :
    2 * (E.w492462 : ℝ) * (∑ v, h.v319926 (E.z v) + c * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462)) ≤
      w877549 h (2 + 2 * max c 0) E 1 := by
  have hS := w293266 h E
  have hΛ := w608687 h E
  have hm : 0 ≤ max c 0 := le_max_right _ _
  have w672386 : c ≤ max c 0 := le_max_left _ _
  have hr : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  rw [w974301]
  unfold v095923
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  set S := ∑ v, h.v319926 (E.z v)
  set r : ℝ := (E.w492462 : ℝ)
  set Λ := Real.log (2 * E.H * (r + 1))
  rcases eq_or_lt_of_le hr with h0 | hpos
  · have hR : 0 ≤ (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    have hL : 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r)) = 0 := by rw [← h0]; ring
    rw [hL]
    exact hR
  · have h1 : (1 : ℝ) ≤ r := by
      have h3 : (1 : ℕ) ≤ E.w492462 := by
        rcases Nat.eq_zero_or_pos E.w492462 with h' | h'
        · exfalso
          have h4 : r = 0 := by simp only [r, h', Nat.cast_zero]
          linarith
        · exact h'
      have h2 : ((1 : ℕ) : ℝ) ≤ (E.w492462 : ℝ) := Nat.cast_le.2 h3
      simpa [r] using h2
    have w308160 : 0 ≤ Real.log (2 * E.H * r) := Real.log_nonneg (by nlinarith)
    have hl : Real.log (2 * E.H * r) ≤ Λ := Real.log_le_log (by positivity) (by nlinarith)
    have hA : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
      have e1 : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * r ^ 2 * Real.log (2 * E.H * r) := by
        have : 0 ≤ r ^ 2 * Real.log (2 * E.H * r) := mul_nonneg (sq_nonneg _) w308160
        nlinarith
      have e2 : r ^ 2 * Real.log (2 * E.H * r) ≤ (r + 1) ^ 2 * Λ := by
        have : r ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
        exact mul_le_mul this hl w308160 (by positivity)
      have w694113 : max c 0 * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e2 hm
      linarith
    have hB : S + c * r ^ 2 * Real.log (2 * E.H * r) ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) := by
      have : 0 ≤ (r + 1) ^ 2 * Λ := mul_nonneg (sq_nonneg _) hΛ
      nlinarith
    have hB0 : 0 ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (by linarith) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    calc 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r))
        ≤ 2 * r * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by
          apply mul_le_mul_of_nonneg_left hB; positivity
      _ ≤ 2 * (r + 1) * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by nlinarith
      _ = (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) := by ring

end w486722

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

open w486722 in
theorem w595755 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → v921748 L → ℝ, ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.w492462 → (∀ q, 0 ≤ ε e q) ∧
      (∀ s : Finset (v921748 L), ∑ q ∈ s, ε e q * h.w866283 q ≤ w877549 h c E Hp) ∧
      ∀ (q : v921748 L) (E' : w904492.v999155 (h.A.res q.1.P).M k), E.w540751 q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        w919496.v560712 ((h.res q).red ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)))
          ((E'.w977455 e e).map (w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e)) ≤ ε e q := by
  classical
  obtain ⟨c1, hc1, H1⟩ := w039521 h
  obtain ⟨c2, w009678, H2⟩ := w394563 h
  obtain ⟨w915672, w478572⟩ := w508407.w470306 h
  have hc3 : 0 ≤ 2 + 2 * max w915672 0 := by have := le_max_right w915672 0; linarith
  refine ⟨2 * c1 + 2 * c2 + (2 + 2 * max w915672 0), by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  let ev : ℕ → v921748 L → ℝ := fun e q =>
    w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) -
      w322504.w553964 (M := (h.A.res q.1.P).M) (((h.res q).red (E.w977455 e e)).map (w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e))
  let G : ℕ → v921748 L → ℝ := fun e =>
    if he : 1 ≤ e ∧ e ≤ 2 * E.w492462 then Classical.choose (H2 E e he.1 he.2) else fun _ => 0
  let X : v921748 L → ℝ := fun q =>
    if hx : ∃ E' : w904492.v999155 (h.A.res q.1.P).M k, E.w540751 q E' then
      ∑ e ∈ Finset.Icc 1 (2 * E.w492462), (w322504.w553964 (hx.choose.w915440 e) - w322504.w553964 (E.w915440 e)) else 0
  have w966046 : ∀ q, 0 ≤ X q := fun q => by
    simp only [X]
    split_ifs with hx
    · exact Finset.sum_nonneg fun e _ => w437097 h E q _ hx.choose_spec e
    · exact le_rfl
  have w784804 : ∀ s : Finset (v921748 L), ∑ q ∈ s, X q * h.w866283 q ≤ w877549 h (2 + 2 * max w915672 0) E 1 := fun s => by
    have hs : ∑ q ∈ s, X q * h.w866283 q =
        ∑ q ∈ s.filter (fun q => ∃ E' : w904492.v999155 (h.A.res q.1.P).M k, E.w540751 q E'), X q * h.w866283 q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hx
      · rfl
      · simp [X, hx]
    rw [hs]
    refine (w478572 E _ X fun q hq => ?_).trans (w889613 h E w915672)
    have hx := (Finset.mem_filter.1 hq).2
    exact ⟨hx.choose, hx.choose_spec, by simp only [X, dif_pos hx]⟩
  refine ⟨fun e q => 2 * (ev e q + G e q) + X q, ?_⟩
  intro e he1 w441559
  have hG : G e = Classical.choose (H2 E e he1 w441559) := by simp only [G, dif_pos (And.intro he1 w441559)]
  have w391614 := Classical.choose_spec (H2 E e he1 w441559)
  rw [← hG] at w391614
  obtain ⟨w736210, w468081, w912953⟩ := w391614
  refine ⟨fun q => ?_, fun s => ?_, fun q E' hE hq => ?_⟩
  · have := w430113 h E p q e
    have := w736210 q
    have := w966046 q
    simp only [ev] at *
    linarith
  · have h1 := H1 E p Hp hp hHp hp1 hp2 e he1 w441559 s
    have h2 := w468081 s
    have h3 := w784804 s
    have hb1 := w065632 h w009678 E hHp
    have w924906 := w065632 h hc3 E hHp
    have hsplit : ∑ q ∈ s, (2 * (ev e q + G e q) + X q) * h.w866283 q =
        2 * ∑ q ∈ s, ev e q * h.w866283 q + 2 * ∑ q ∈ s, G e q * h.w866283 q + ∑ q ∈ s, X q * h.w866283 q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have w482615 : w877549 h (2 * c1 + 2 * c2 + (2 + 2 * max w915672 0)) E Hp =
        2 * w877549 h c1 E Hp + 2 * w877549 h c2 E Hp + w877549 h (2 + 2 * max w915672 0) E Hp := by
      simp only [w974301]; ring
    rw [w482615]
    simp only [ev] at h1 ⊢
    linarith
  · have hd := w836243 h E p hp q E' hE hq e
    have hrel := w912953 q E' hE
    have w984751 : w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) ≤ X q := by
      have hx : ∃ E'' : w904492.v999155 (h.A.res q.1.P).M k, E.w540751 q E'' := ⟨E', hE⟩
      have hu : hx.choose = E' := w184832 h E q hx.choose_spec hE
      simp only [X, dif_pos hx, hu]
      exact Finset.single_le_sum (f := fun e => w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e))
        (fun e _ => w437097 h E q E' hE e) (Finset.mem_Icc.2 ⟨he1, w441559⟩)
    simp only [ev]
    linarith

end w883580.Field.w696189.w098341
