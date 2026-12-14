import P.M39371
import P.M37035
import P.M88644

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField Height Module Real w439130.V.w618655 w374723 v746865

private theorem w930194 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem w379044 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b.factorial ≤ G b :=
  (Nat.factorial_le_pow b).trans ((Nat.pow_le_pow_left (by omega) b).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)))

private theorem v555435 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (s : ℕ) : G^[k] s ≤ G' s :=
  (hL.1.1.monotone_iterate_of_le_map (by have := w930194 hL.1 s; omega) hk).trans (hL.2 s)

private theorem w968506 {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem w175912 {n : ℕ} {X : w523590 n} {E : Type} [Field E] {z : w267866 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.w597018 z e') : X.w597018 z e :=
  fun f hf => hz f (w968506 h hf)

private theorem w590140 {n r : ℕ} {X : w523590 n} {s s' : ℕ} {e : Fin r → X.K} (h : s ≤ s') (he : X.w889322 s e) :
    X.w889322 s' e :=
  ⟨he.1.trans h, fun i => w968506 h (he.2 i)⟩

private theorem w028185 {n : ℕ} {X : w523590 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : w267866 X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := hz
  exact ⟨hn.trans h, hτ, r, w, w590140 h hw, hgen, hadj⟩

private theorem w430670 {n : ℕ} {X : w523590 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : w267866 X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : w678714 s' X.τ := by
  obtain ⟨hn, -, r, w, ⟨hr, hw⟩, hgen, -⟩ := hz
  exact ⟨X.basis.1, hn.trans h, r, hr.trans h, w, fun l => w968506 h (hw l), hgen⟩

private theorem w800575 {n : ℕ} {X : w523590 n} {E : Type} [Field E] [NumberField E]
    {P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop} {val : X.K → E} {w : w877358 E} {s s' m : ℕ} {b : X.K}
    (h : s ≤ s') (hb : X.w588642 P val w s m b) : X.w588642 P val w s' m b := by
  obtain ⟨w055743, hbs, r, t, ht, w895881, hP⟩ := hb
  exact ⟨w055743, w968506 h hbs, r, t, w590140 h ht, w895881, hP⟩

private theorem w922366 {n : ℕ} {X : w523590 n} {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
    {z : w267866 X.K E} {v : FinitePlace E} {s s' m : ℕ} {b : X.K} (h : s ≤ s') (hb : X.w419391 z F v s m b) :
    X.w419391 z F v s' m b := by
  obtain ⟨Y, ι, r, w, b', hι, hw, hgen, w789555, hb', hat⟩ := hb
  exact ⟨Y, ι, r, w, b', hι, w590140 h hw, hgen, w789555, hb', w800575 h hat⟩

private theorem w402508 (hM : w524718) {n : ℕ} {X : w523590 n} {F E : Type} [Field F] [Field E]
    [NumberField E] [Algebra F E] {z : w267866 X.K E} {v : FinitePlace E} {s m : ℕ} {b : X.K}
    (hb : X.w419391 z F v s m b) : w854558 s X.τ b := by
  obtain ⟨Y, ι, -, -, b', hι, -, -, -, rfl, hat⟩ := hb
  exact (((hM n X).1 Y ι hι).2.2.1 s b').2 hat.2.1

private theorem w394141 {n : ℕ} (X : w523590 n) (l : Fin n) : w854558 2 X.τ (X.τ l) := by
  have hX : ∀ i, v992012 1 (MvPolynomial.X i : MvPolynomial (Option (Fin n)) ℤ) :=
    (w951798 (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1
  have hneg := (w951798 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (hX _)
  have hsum := (w951798 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none)
    (-MvPolynomial.X (some l))).2.2.2.2.2.1 (hX none) hneg
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), ?_, by rw [sub_eq_add_neg]; exact hsum, by simp⟩
  exact sub_ne_zero.mpr ((MvPolynomial.X_injective (R := ℤ)).ne (by simp))

private theorem w146851 {E : Type} [Field E] [NumberField E] (w : w877358 E) : w.norm 1 = 1 := by
  cases w <;> simp [w877358.norm]

private theorem w488754 (hP : w110534) {n : ℕ} {X : w523590 n} {E : Type} [Field E] [NumberField E]
    (z : w267866 X.K E) : 0 ≤ X.v319926 z := by
  have hx1 : (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  unfold w523590.v319926
  rw [(hP E).2.2.2.2 (Fin (n + 1)) _ hx1]
  refine finsum_nonneg fun w => Real.log_nonneg ?_
  have h0 : w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) 0) = 1 := by simp [w146851]
  exact h0 ▸ le_ciSup (f := fun i => w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) i))
    (Set.finite_range _).bddAbove 0

private theorem w624136 {n : ℕ} {X : w523590 n} {E : Type} [Field E] [NumberField E] {z : w267866 X.K E} {w : w877358 E}
    {m : ℕ} {b : X.K} {c : ℝ} (hc0 : 0 ≤ c) (hb : log (w.norm (z.val b)) ≤ c)
    (hτ : ∀ l, log (w.norm (z.val (X.τ l))) ≤ c) : 0 ≤ X.w045661 z w m b ∧ X.w045661 z w m b ≤ (1 + 2 * m * n) * c := by
  have hpos : ∀ x : ℝ, log x ≤ c → log⁺ x ≤ c := fun x hx => by
    rw [Real.posLog_def]
    exact max_le hc0 hx
  have h2 : ∑ l, log⁺ (w.norm (z.val (X.τ l))) ≤ n * c := by
    calc _ ≤ ∑ _l : Fin n, c := Finset.sum_le_sum fun l _ => hpos _ (hτ l)
      _ = n * c := by simp
  have h3 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (X.τ l))) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have h1 := hpos _ hb
  have hm : (0 : ℝ) ≤ 2 * m := by positivity
  unfold w523590.w045661
  constructor
  · have := mul_nonneg hm h3
    linarith [Real.posLog_nonneg (x := w.norm (z.val b))]
  · have := mul_le_mul_of_nonneg_left h2 hm
    linarith

private theorem w956940 {α : Type} {f : α → ℝ} (r : ℝ) (h : f.support.Finite) :
    (fun a => r * f a).support.Finite :=
  h.subset fun a ha h0 => ha (by simp only [h0, mul_zero])

private theorem w864208 {α β : Type} {c : β → ℝ} (hc : c.support.Finite) :
    ∑ᶠ w : α ⊕ β, Sum.elim (fun _ => (0 : ℝ)) c w = ∑ᶠ v, c v := by
  rw [finsum_eq_sum c hc, finsum_eq_sum_of_support_subset _ (s := hc.toFinset.map Function.Embedding.inr) ?_]
  · rw [Finset.sum_map]
    rfl
  · rintro (a | v) h
    · simp at h
    · simpa using h

theorem w849921 : w989642 := by
  intro hP hM hB G G' hL w982678 w786050 w282145 w962639 s
  have hG := hL.1
  set s₁ := s + 2 with hs₁
  set s₂ := 2 * (1 + 2 * (s * s)) * G s₁ with hs₂
  set s₃ := G s₂ with hs₃
  have hb := w930194 hG
  set a₁ := G s with ha₁
  set a₂ := G a₁ with ha₂
  set a₃ := G a₂ with ha₃
  set a₄ := G a₃ with w350645
  set a₅ := G a₄ with w043861
  set a₆ := G a₅ with w720244
  set a₇ := G a₆ with w449426
  set a₈ := G a₇ with w678812
  have h₀ := hb s
  have h₁ := hb a₁
  have h₂ := hb a₂
  have h₃ := hb a₃
  have h₆ := hb a₆
  have h₇ := hb a₇
  have h₈ := hb a₈
  have hA : s₁ + 2 ≤ G s₁ := by have := hb s₁; omega
  have e2 : G s₁ ≤ a₂ := hG.1 (by omega)
  have hk : 2 * (1 + 2 * (s * s)) ≤ a₃ := by omega
  have w285968 : s₂ ≤ a₄ := (Nat.mul_le_mul hk (e2.trans (by omega))).trans h₃.2
  have w924829 : s₃ ≤ a₅ := hG.1 w285968
  have w568345 : G s₃ ≤ a₆ := hG.1 w924829
  have w636167 : (G s₂).factorial ≤ a₆ := (w379044 hG s₃).trans w568345
  have hBC : s₂ + 2 ≤ s₃ := by have := hb s₂; omega
  have hAB : G s₁ ≤ s₂ := Nat.le_mul_of_pos_left _ (by positivity)
  have hsa : s ≤ a₆ := by
    have := hb a₄; have := hb a₅; omega
  have w180261 : s * G s₃ ≤ G a₆ := (Nat.mul_le_mul hsa w568345).trans h₆.2
  have w775682 : s * s ≤ G a₆ := (Nat.mul_le_mul hsa hsa).trans h₆.2
  have w412565 : s * s * ((G s₂).factorial + s) ≤ G a₇ := (Nat.mul_le_mul w775682 (by omega)).trans h₇.2
  have w497427 : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G a₈ := by omega
  have hC : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G' s := w497427.trans (v555435 hL (k := 9) (by norm_num) s)
  have w340996 : G s₁ ≤ G' s := e2.trans (v555435 hL (k := 2) (by norm_num) s)
  have w993374 : G s₂ ≤ G' s := w924829.trans (v555435 hL (k := 5) (by norm_num) s)
  have w860108 : G s₃ ≤ G' s := w568345.trans (v555435 hL (k := 6) (by norm_num) s)
  refine ⟨(G s₂).factorial, Nat.factorial_dvd_factorial (by omega), ?_⟩
  intro n m X F E _ _ _ _ _ _ z S b hO hm0 hms hd hz w430589 w213324 hinf hfin
  set N := (G s₂).factorial with hN
  have hn : n ≤ s := hO.1
  have hz₁ : X.w597018 z (G s₁) := w175912 w340996 hz
  have hz₂ : X.w597018 z (G s₂) := w175912 w993374 hz
  have w510505 : X.w597018 z (G s₃) := w175912 w860108 hz
  have w239256 : w678714 s₂ X.τ := w430670 (by omega) hO
  have w326625 : w678714 s₃ X.τ := w430670 (by omega) hO
  obtain ⟨c, w968205, hc, w863149⟩ := hB F E S N w430589 (Nat.factorial_pos _)
  obtain ⟨w593578, w105070, w661948, w860387⟩ := w982678 s₁ n X E z (by omega) hz₁
  have hbs : ∀ w, w854558 s X.τ (b w) := by
    rintro (v | v)
    · exact (hinf v).2.1
    · by_cases h : v ∈ v834982 E S ∨ v (N : E) ≠ 1
      · exact ((hfin v).1 h).2.1
      · push Not at h
        exact w402508 hM ((hfin v).2 h.1 h.2)
  let P : w877358 E → ℝ := fun w => X.w045661 z w m (b w)
  let cc : w877358 E → ℝ := Sum.elim (fun _ => 0) c
  let ℓ : w877358 E → ℝ := fun w => (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w
  have w106157 : ∀ w, 0 ≤ P w ∧ P w ≤ (1 + 2 * m * n) * w593578 w := fun w =>
    w624136 (w860387 w).1 ((w860387 w).2 _ (w968506 (by omega) (hbs w)))
      (fun l => (w860387 w).2 _ (w968506 (by omega) (w394141 X l)))
  have w155656 : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have w463900 : ∀ w, X.w588642 X.w611105 z.val w s m (b w) → cc w = w.w370835 →
      ∃ u, X.w012146 s₃ u ∧ ℓ w ≤ X.v535315 z w u + log (w.bound (v038148 s₃)) := by
    intro w hw w351557
    obtain ⟨u, hu, hle⟩ := (w786050 s₂ n m X (b w) E z w w239256 (by omega) hz₂).1 (w800575 (by omega) hw)
    refine ⟨u, hu, ?_⟩
    have w055743 : 0 ≤ log (w.bound (v038148 s₃)) := Real.log_nonneg ((hP E).2.1 w _ 1).1
    have hmb : log (w.bound (v038148 s₃)) ≤ m * log (w.bound (v038148 s₃)) := le_mul_of_one_le_left w055743 hm1
    have hP0 : 0 ≤ P w / (s₂ + 1) := div_nonneg (w106157 w).1 (by positivity)
    show (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w ≤ _
    rw [w351557, sub_le_iff_le_add, div_le_iff₀ w155656]
    linarith
  have hfr : ∀ w, ∃ u, X.w012146 s₃ u ∧ ℓ w ≤ X.v535315 z w u + log (w.bound (v038148 s₃)) := by
    rintro (v | v)
    · exact w463900 _ (hinf v) rfl
    · by_cases h : v ∈ v834982 E S ∨ v (N : E) ≠ 1
      · exact w463900 _ ((hfin v).1 h) ((hc v).1 h)
      · push Not at h
        obtain ⟨u, c', hu, hc', hle⟩ := w282145 s₂ n m X (b (.inr v)) F E z v (w028185 (by omega) hO) (by omega) hz₂
          h.2 (w922366 (by omega) ((hfin v).2 h.1 h.2))
        refine ⟨u, hu, ?_⟩
        have hcc : c' ≤ c v := by
          rcases hc' with ⟨rfl, w401429⟩ | w844735
          · exact (hc v).2.1 w401429
          · exact (hc v).2.2 c' w844735
        have w055743 : 0 ≤ log (w877358.bound (.inr v : w877358 E) (v038148 s₃)) := Real.log_nonneg ((hP E).2.1 _ _ 1).1
        have w171211 := mul_le_mul_of_nonneg_left hcc w155656.le
        show (log (v (z.val (b (.inr v)))) - X.w045661 z (.inr v) m (b (.inr v)) / (s₂ + 1)) / m - c v ≤ _
        rw [sub_le_iff_le_add, div_le_iff₀ w155656]
        have := mul_nonneg w155656.le w055743
        linarith
  have w629003 : cc.support.Finite := (w968205.image Sum.inr).subset (by
    rintro (a | v) h
    · simp [cc] at h
    · exact ⟨v, h, rfl⟩)
  have w510055 : P.support.Finite := w105070.subset fun w hw h0 =>
    hw (le_antisymm (by simpa [h0] using (w106157 w).2) (w106157 w).1)
  have w209595 : (fun w : w877358 E => log (w.norm (z.val (b w)))).support.Finite :=
    w213324.subset fun w hw h1 => hw (by simp only [h1, Real.log_one])
  have w171780 : ℓ.support.Finite := by
    refine ((w209595.union w510055).union w629003).subset fun w hw => ?_
    by_contra hw'
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hw'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw'
    exact hw (by simp [ℓ, h1, h2, h3])
  have w137697 := w962639 s₃ n X E z w326625 (by omega) w510505 ℓ w171780 hfr
  have w554030 : (fun w : w877358 E => log (w.norm (z.val (b w)))) =
      fun w => (m : ℝ) * ℓ w + ((m : ℝ) * cc w + ((s₂ : ℝ) + 1)⁻¹ * P w) := by
    funext w
    simp only [ℓ]
    field_simp
    ring
  have hcc : ∑ᶠ w, cc w = ∑ᶠ v, c v := w864208 w968205
  have hsum : ∑ᶠ w : w877358 E, log (w.norm (z.val (b w))) =
      m * ∑ᶠ w, ℓ w + (m * ∑ᶠ v, c v + ((s₂ : ℝ) + 1)⁻¹ * ∑ᶠ w, P w) := by
    rw [w554030, finsum_add_distrib (w956940 _ w171780)
        (((w956940 _ w629003).union (w956940 _ w510055)).subset
          (Function.support_add _ _)),
      finsum_add_distrib (w956940 _ w629003) (w956940 _ w510055),
      ← mul_finsum, ← mul_finsum, ← mul_finsum, hcc]
  have hh := w488754 hP z
  have w077374 : ∑ᶠ w, P w ≤ (1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.v319926 z)) :=
    calc ∑ᶠ w, P w ≤ ∑ᶠ w, (1 + 2 * m * n : ℝ) * w593578 w :=
          finsum_le_finsum w510055 (w956940 _ w105070) fun w => (w106157 w).2
      _ = (1 + 2 * m * n) * ∑ᶠ w, w593578 w := (mul_finsum _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left w661948 (by positivity)
  have hdr : (finrank ℚ E : ℝ) ≤ s := by exact_mod_cast hd
  have w670618 : (m : ℝ) ≤ s := by exact_mod_cast hms
  have hEF : (finrank F E : ℝ) ≤ finrank ℚ E := by
    have : finrank F E ≤ finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ F E]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact_mod_cast this
  have f1 : (m : ℝ) * (X.v319926 z / (s₃ + 1)) ≤ X.v319926 z / 2 := by
    have h2 : 2 * G s₁ ≤ s₂ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 (by positivity))
    have h3 : (2 * s + 2 : ℝ) ≤ s₃ := by exact_mod_cast (by omega : 2 * s + 2 ≤ s₃)
    have h4 : (m : ℝ) / (s₃ + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (m : ℝ) * (X.v319926 z / (s₃ + 1)) = X.v319926 z * (m / (s₃ + 1)) := by ring
      _ ≤ X.v319926 z * (1 / 2) := mul_le_mul_of_nonneg_left h4 hh
      _ = X.v319926 z / 2 := by ring
  have f2 : ((s₂ : ℝ) + 1)⁻¹ * ((1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.v319926 z))) ≤
      (finrank ℚ E + X.v319926 z) / 2 := by
    have hk : (1 + 2 * m * n) * G s₁ * 2 ≤ s₂ := by
      have : m * n ≤ s * s := Nat.mul_le_mul hms hn
      calc (1 + 2 * m * n) * G s₁ * 2 = 2 * (1 + 2 * (m * n)) * G s₁ := by ring
        _ ≤ 2 * (1 + 2 * (s * s)) * G s₁ := Nat.mul_le_mul_right _ (by omega)
    have hk' : ((1 + 2 * m * n : ℝ)) * G s₁ * 2 ≤ s₂ + 1 := by
      have : (((1 + 2 * m * n) * G s₁ * 2 : ℕ) : ℝ) ≤ s₂ := by exact_mod_cast hk
      push_cast at this
      linarith
    have w954294 : (0 : ℝ) ≤ finrank ℚ E + X.v319926 z := by positivity
    rw [inv_mul_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hk' w954294
    linarith
  have w207706 : (m : ℝ) * G s₃ ≤ s * G s₃ := mul_le_mul_of_nonneg_right w670618 (Nat.cast_nonneg _)
  have w816711 : (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) ≤ s * s * (N + s) := by
    have w160814 : log (N : ℝ) ≤ N := Real.log_le_self (Nat.cast_nonneg _)
    have w252739 : log (finrank F E : ℝ) ≤ finrank F E := Real.log_le_self (Nat.cast_nonneg _)
    have hY : log (N : ℝ) + log (finrank F E) ≤ N + s := by linarith
    have w424745 : (m : ℝ) * finrank ℚ E ≤ s * s := mul_le_mul w670618 hdr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) = (m * finrank ℚ E) * (log N + log (finrank F E)) := by
          ring
      _ ≤ (m * finrank ℚ E) * (N + s) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ (s * s) * (N + s) := mul_le_mul_of_nonneg_right w424745 (by positivity)
  have w050874 : (s : ℝ) * G s₃ + s * s * (N + s) + s ≤ G' s := by exact_mod_cast hC
  have g1 := mul_le_mul_of_nonneg_left w137697 w155656.le
  have g2 : (m : ℝ) * ∑ᶠ v, c v ≤ m * (finrank F E * (w563039 S + log |(discr F : ℝ)|) +
      finrank ℚ E * (log N + log (finrank F E)) - log |(discr E : ℝ)|) :=
    mul_le_mul_of_nonneg_left (by linarith) w155656.le
  have w731638 := mul_le_mul_of_nonneg_left w077374 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ s₂ + 1))
  rw [hsum]
  linarith

end w439130.w705092.Cone
