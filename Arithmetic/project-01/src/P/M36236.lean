import Mathlib
import P.M10184

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K.w273655

open Metric Set Module

theorem w732845 {X : Type} {C C' : w151962 X} (hU : C'.U ⊆ C.U) (hG : C.G ⊆ C'.G) {d : ℕ} {f : X → ℝ}
    (h : w704041 C d f) : w704041 C' d f := by
  induction h with
  | const c => exact .const c
  | gen hg => exact .gen (hG hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | mono hle _ h1 => exact .mono hle h1
  | congr he _ h1 => exact .congr (fun x hx => he x (hU hx)) h1

theorem w119816 {X : Type} {C : w151962 X} (g : X → ℝ) {d : ℕ} {f : X → ℝ} (h : w704041 C d f) :
    w704041 (C.v807956 g) d f := w732845 (C := C) (C' := C.v807956 g) (fun _ hx => hx.1) (subset_insert _ _) h

theorem w325739 {X : Type} {C : w151962 X} {d : ℕ} {f g : X → ℝ} (hf : w704041 C d f) (hg : w704041 C d g)
    (c : ℝ) : w704041 C d (fun x => f x + c * g x) :=
  .add hf (.mono (by omega) (.mul (.const c) hg))

theorem w368140 {X : Type} {C : w151962 X} {d k : ℕ} {f : Fin k → X → ℝ} (h : ∀ i, w704041 C d (f i)) :
    w704041 C (k * d) (fun x => ∏ i, f i x) := by
  induction k with
  | zero => exact .congr (fun x _ => by simp) (.mono (Nat.zero_le _) (.const 1))
  | succ k ih =>
    exact .congr (fun x _ => by rw [Fin.prod_univ_succ])
      (.mono (by rw [Nat.succ_mul]; omega) (.mul (h 0) (ih fun i => h i.succ)))

theorem w251131 {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : w151962 X} {d e : ℕ}
    {F : X → V} (h : w858669 C d F) (hde : d ≤ e) : w858669 C e F := fun l => .mono hde (h l)

theorem w610567 {X V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {C : w151962 X} {d : ℕ} {F : X → V} {F' : X → V'} (h : w858669 C d F)
    (h' : w858669 C d F') : w858669 C d (fun x => (F x, F' x)) := by
  intro l
  refine .congr (fun x _ => ?_) (.add (h (l.comp (ContinuousLinearMap.inl ℝ V V')))
    (h' (l.comp (ContinuousLinearMap.inr ℝ V V'))))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem v207764 {ι : Type} (E : Finset ι) (a b : ι → ℝ) (h : ∀ y ∈ E, a y ≠ 0 ∨ b y ≠ 0) (δ : ℝ)
    (hδ : 0 < δ) : ∃ l, 0 < l ∧ l < δ ∧ ∀ y ∈ E, a y + l * b y ≠ 0 := by
  classical
  obtain ⟨l, hl, hn⟩ := (Ioo_infinite hδ).exists_notMem_finset (E.image fun y => -a y / b y)
  refine ⟨l, hl.1, hl.2, fun y hy h0 => ?_⟩
  by_cases hb : b y = 0
  · rcases h y hy with h1 | h1
    · apply h1; rw [hb] at h0; linarith
    · exact h1 hb
  · apply hn
    refine Finset.mem_image.2 ⟨y, hy, ?_⟩
    field_simp
    linarith

theorem w889665 (a a' K B η : ℝ) (f f' : ℝ → ℝ) (hη : 0 ≤ η)
    (h : ∀ t ∈ Ioo a a', HasDerivAt f (f' t) t ∧ f' t ≠ η ∧ |f t| ≤ K ∧ |t| ≤ B) :
    ∃ Φ Φ' : ℝ → ℝ, ∀ t ∈ Ioo a a', HasDerivAt Φ (Φ' t) t ∧ |f' t| ≤ Φ' t ∧ |Φ t| ≤ K + 2 * η * B := by
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a a')
    (fun t ht => (h t ht).1.hasDerivWithinAt) (fun t ht => (h t ht).2.1) with h1 | h1
  · refine ⟨fun t => 2 * η * t - f t, fun t => 2 * η - f' t, fun t ht => ⟨?_, ?_, ?_⟩⟩
    · exact (((hasDerivAt_id t).const_mul (2 * η)).sub (h t ht).1).congr_deriv (by simp)
    · have := h1 t ht
      rw [abs_le]; constructor <;> linarith
    · obtain ⟨-, -, h2, h3⟩ := h t ht
      have h4 : |2 * η * t| ≤ 2 * η * B := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * η)]
        exact mul_le_mul_of_nonneg_left h3 (by linarith)
      have := abs_sub (2 * η * t) (f t)
      linarith
  · refine ⟨f, f', fun t ht => ⟨(h t ht).1, ?_, ?_⟩⟩
    · have := h1 t ht
      rw [abs_of_nonneg (by linarith)]
    · obtain ⟨-, -, h2, h3⟩ := h t ht
      have : 0 ≤ 2 * η * B := mul_nonneg (by linarith) (le_trans (abs_nonneg _) h3)
      linarith

theorem w481949 (a a' K B η : ℝ) (k : ℕ) (m m' al w741901 : ℝ → ℂ) (q q' : ℝ → ℝ) (w : ℂ)
    (g g' : Fin k → ℝ → ℝ) (hη : 0 ≤ η) (hw : w ≠ 0) (w820528 : 2 * η * B * (k + 1) ≤ 1)
    (h : ∀ t ∈ Ioo a a', HasDerivAt m (m' t) t ∧ HasDerivAt al (w741901 t) t ∧ HasDerivAt q (q' t) t ∧
      m t ≠ 0 ∧ (al t).re ≠ 0 ∧ q t ≠ 0 ∧ |(m' t / m t).im| ≤ ∑ i, |g' i t| ∧
      (w741901 t / al t).im ≠ η ∧ |t| ≤ B ∧ ∀ i, HasDerivAt (g i) (g' i t) t ∧ g' i t ≠ η ∧ |g i t| ≤ K) :
    ∃ (w976281 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ), ∀ t ∈ Ioo a a',
      HasDerivAt (fun s => w * m s * al s / (q s : ℂ)) (w976281 t) t ∧ w * m t * al t / (q t : ℂ) ≠ 0 ∧
      HasDerivAt Φ (Φ' t) t ∧ |(w976281 t / (w * m t * al t / (q t : ℂ))).im| ≤ Φ' t ∧
      |Φ t| ≤ k * K + 3 := by
  choose Φ Φ' hΦ using fun i => w889665 a a' K B η (g i) (g' i) hη fun t ht =>
    ⟨((h t ht).2.2.2.2.2.2.2.2.2 i).1, ((h t ht).2.2.2.2.2.2.2.2.2 i).2.1,
      ((h t ht).2.2.2.2.2.2.2.2.2 i).2.2, (h t ht).2.2.2.2.2.2.2.2.1⟩
  obtain ⟨Ψ, w306442, hΨ⟩ := w889665 a a' 2 B η (fun s => Real.arctan ((al s).im / (al s).re))
    (fun s => (w741901 s / al s).im) hη fun t ht => by
      obtain ⟨-, h2, -, -, h5, -, -, w376869, w004267, -⟩ := h t ht
      refine ⟨?_, w376869, ?_, w004267⟩
      · have w795422 : HasDerivAt (fun s => (al s).re) (w741901 t).re t :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
        have w588651 : HasDerivAt (fun s => (al s).im) (w741901 t).im t :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2
        refine ((w588651.div w795422 h5).arctan).congr_deriv ?_
        have hn : (al t).re * (al t).re + (al t).im * (al t).im ≠ 0 := by
          have := mul_self_pos.2 h5
          have := mul_self_nonneg (al t).im
          linarith
        have hn' : (al t).re ^ 2 + (al t).im ^ 2 ≠ 0 := by rw [sq, sq]; exact hn
        simp only [Complex.div_im, Complex.normSq_apply, Pi.div_apply]
        field_simp
      · have h1 := Real.arctan_lt_pi_div_two ((al t).im / (al t).re)
        have h2 := Real.neg_pi_div_two_lt_arctan ((al t).im / (al t).re)
        have := Real.pi_le_four
        rw [abs_le]; constructor <;> linarith
  refine ⟨fun t => (m' t / m t + w741901 t / al t - ((q' t / q t : ℝ) : ℂ)) * (w * m t * al t / (q t : ℂ)),
    fun s => ∑ i, Φ i s + Ψ s, fun s => ∑ i, Φ' i s + w306442 s, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, -, -, -⟩ := h t ht
  have w789970 : al t ≠ 0 := fun e => h5 (by rw [e]; rfl)
  have hq : (q t : ℂ) ≠ 0 := by exact_mod_cast w911673
  have w713276 : w * m t * al t / (q t : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hw h4) w789970) hq
  refine ⟨?_, w713276, ?_, ?_, ?_⟩
  · refine (((h1.const_mul w).mul h2).div h3.ofReal_comp hq).congr_deriv ?_
    simp only [Pi.mul_apply]
    push_cast
    field_simp
  · exact (HasDerivAt.fun_sum fun i _ => (hΦ i t ht).1).add (hΨ t ht).1
  · rw [mul_div_assoc, div_self w713276, mul_one, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      sub_zero]
    exact le_trans (abs_add_le _ _) (add_le_add (le_trans h7
      (Finset.sum_le_sum fun i _ => (hΦ i t ht).2.1)) (hΨ t ht).2.1)
  · have e1 : |∑ i, Φ i t| ≤ k * (K + 2 * η * B) := by
      calc _ ≤ ∑ i, |Φ i t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, (K + 2 * η * B) := Finset.sum_le_sum fun i _ => (hΦ i t ht).2.2
        _ = _ := by simp [mul_add]
    have e2 := (hΨ t ht).2.2
    have w694113 := abs_add_le (∑ i, Φ i t) (Ψ t)
    show |∑ i, Φ i t + Ψ t| ≤ _
    nlinarith

section
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem v709014 (h4 : w989819) {U : Set X} {H : X → V} (hH : w189897 U H) {d : V} {τ τ' ε : ℝ} {σ σ' : ℝ → X}
    (hτ : 0 ≤ τ) (hτ' : 0 ≤ τ') (hσ : Lift U H 0 d 0 τ σ) (hσ' : Lift U H 0 d 0 τ' σ') (s : V → X)
    (hs : ContinuousOn s (ball (H (σ τ)) ε)) (hs0 : s (H (σ τ)) = σ τ)
    (hs1 : ∀ v ∈ ball (H (σ τ)) ε, s v ∈ U ∧ H (s v) = v) (hb : H (σ' τ') ∈ ball (H (σ τ)) ε)
    (he : σ' τ' = s (H (σ' τ'))) : σ 0 = σ' 0 := by
  have hu := (h4 X V U H hH).1
  have e1 : H (σ τ) = τ • d := by simpa using (hσ.2 τ ⟨hτ, le_rfl⟩).2
  have e2 : H (σ' τ') = τ' • d := by simpa using (hσ'.2 τ' ⟨hτ', le_rfl⟩).2
  rw [e1] at hs hs0 hs1 hb
  rw [e2] at hb he
  have hball : ∀ x : ℝ, |x - τ| ≤ |τ' - τ| → x • d ∈ ball (τ • d) ε := by
    intro x hx
    rw [mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs] at hb ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) hb
  have hcs : ∀ a b : ℝ, (∀ x ∈ Icc a b, |x - τ| ≤ |τ' - τ|) →
      ContinuousOn (fun x : ℝ => s (x • d)) (Icc a b) := fun a b hab =>
    hs.comp (by fun_prop) fun x hx => hball x (hab x hx)
  have fin : ∀ r, 0 ≤ r → r ≤ τ → r ≤ τ' → σ r = σ' r → σ 0 = σ' 0 := fun r h0 h1 h2 h3 =>
    hu 0 r σ σ' (hσ.1.mono (Icc_subset_Icc_right h1)) (hσ'.1.mono (Icc_subset_Icc_right h2))
      (fun t ht => ⟨(hσ.2 t ⟨ht.1, ht.2.trans h1⟩).1, (hσ'.2 t ⟨ht.1, ht.2.trans h2⟩).1, by
        rw [(hσ.2 t ⟨ht.1, ht.2.trans h1⟩).2, (hσ'.2 t ⟨ht.1, ht.2.trans h2⟩).2]⟩)
      ⟨r, ⟨h0, le_rfl⟩, h3⟩ 0 ⟨le_rfl, h0⟩
  rcases le_total τ τ' with hle | hle
  · have hab : ∀ x ∈ Icc τ τ', |x - τ| ≤ |τ' - τ| := fun x hx => by
      rw [abs_of_nonneg (sub_nonneg.2 hx.1), abs_of_nonneg (sub_nonneg.2 hle)]; linarith [hx.2]
    have := hu τ τ' (fun x => s (x • d)) σ' (hcs _ _ hab) (hσ'.1.mono (Icc_subset_Icc_left hτ))
      (fun t ht => ⟨(hs1 _ (hball t (hab t ht))).1, (hσ'.2 t ⟨hτ.trans ht.1, ht.2⟩).1, by
        rw [(hs1 _ (hball t (hab t ht))).2, (hσ'.2 t ⟨hτ.trans ht.1, ht.2⟩).2, zero_add]⟩)
      ⟨τ', ⟨hle, le_rfl⟩, he.symm⟩ τ ⟨le_rfl, hle⟩
    exact fin τ hτ le_rfl hle (by rw [← this]; exact hs0.symm)
  · have hab : ∀ x ∈ Icc τ' τ, |x - τ| ≤ |τ' - τ| := fun x hx => by
      rw [abs_of_nonpos (sub_nonpos.2 hx.2), abs_of_nonpos (sub_nonpos.2 hle)]; linarith [hx.1]
    have := hu τ' τ (fun x => s (x • d)) σ (hcs _ _ hab) (hσ.1.mono (Icc_subset_Icc_left hτ'))
      (fun t ht => ⟨(hs1 _ (hball t (hab t ht))).1, (hσ.2 t ⟨hτ'.trans ht.1, ht.2⟩).1, by
        rw [(hs1 _ (hball t (hab t ht))).2, (hσ.2 t ⟨hτ'.trans ht.1, ht.2⟩).2, zero_add]⟩)
      ⟨τ, ⟨hle, le_rfl⟩, hs0⟩ τ' ⟨le_rfl, hle⟩
    exact fin τ' hτ' hle le_rfl (by rw [← this]; exact he.symm)

theorem w372162 (h1 : v575289) {C : w151962 X} (hC : v374654 C) {d : ℕ} {F : X → V} (hF : w858669 C d F) {x : X}
    (hx : x ∈ C.U) : DifferentiableAt ℝ F x :=
  (((h1 X C).1 hC V d F hF).differentiableOn one_ne_zero).differentiableAt (hC.1.mem_nhds hx)

theorem w993397 (h1 : v575289) {C : w151962 X} {d : ℕ} {f : X → ℝ} (hf : w704041 C d f) : w858669 C d f :=
  ((h1 X C).2.2.2.2.1 d f).2 hf

theorem w305014 (h1 : v575289) {C : w151962 X} {α d : ℕ} {ξ : X → X →L[ℝ] X} (hC : w759782 C α ξ) {F : X → V}
    (hF : w858669 C d F) (e : X) : w858669 C (d + α) (fun x => fderiv ℝ F x (ξ x e)) := by
  intro l
  refine .congr (fun x hx => ?_) ((h1 X C).2.1 α ξ d _ hC (hF l) e)
  have := (l.hasFDerivAt.comp x (w372162 h1 hC.smooth hF hx).hasFDerivAt).fderiv
  show _ = fderiv ℝ (l ∘ F) x (ξ x e)
  rw [this]; rfl

theorem w013358 (h1 : v575289) {C : w151962 X} {α d e : ℕ} {ξ : X → X →L[ℝ] X} (hC : w759782 C α ξ) {F : X → V}
    (hF : w858669 C d F) {t : X → X} (ht : w858669 C e t) :
    w858669 C (d + α + e) (fun x => fderiv ℝ F x (ξ x (t x))) :=
  (h1 X C).2.2.2.2.2.1 V (d + α) e (fun x => (fderiv ℝ F x).comp (ξ x)) t
    (fun v => w305014 h1 hC hF v) ht

theorem w269305 (h1 : v575289) {C : w151962 X} {α : ℕ} {ξ : X → X →L[ℝ] X} (hC : w759782 C α ξ) (ζ : X → X)
    (E : Finset X) (hE : ∀ x ∈ E, x ∈ C.U ∧ ζ x ≠ 0) :
    ∃ u, w704041 C 1 u ∧ ∀ x ∈ E, fderiv ℝ u x (ζ x) ≠ 0 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, .mono (by omega) (.const 0), by simp⟩
  | insert x E _ ih =>
    obtain ⟨u, hu, hu'⟩ := ih fun y hy => hE y (Finset.mem_insert_of_mem hy)
    obtain ⟨hxU, hx0⟩ := hE x (Finset.mem_insert_self _ _)
    obtain ⟨g, hg, hg'⟩ := hC.sep x hxU _ hx0
    obtain ⟨l, -, -, hl⟩ := v207764 (insert x E) (fun y => fderiv ℝ u y (ζ y))
      (fun y => fderiv ℝ g y (ζ y)) (fun y hy => by
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Or.inr hg'
        · exact Or.inl (hu' y hy)) 1 one_pos
    refine ⟨fun y => u y + l * g y, w325739 hu (.gen hg) l, fun y hy => ?_⟩
    have d1 := (w372162 h1 hC.smooth (w993397 h1 hu) (hE y hy).1).hasFDerivAt
    have d2 := (w372162 h1 hC.smooth (w993397 h1 (.gen hg)) (hE y hy).1).hasFDerivAt
    have : fderiv ℝ (fun y => u y + l * g y) y = _ := (d1.add (d2.const_mul l)).fderiv
    rw [this]
    simpa using hl y hy

end

end w160848.K.w273655
