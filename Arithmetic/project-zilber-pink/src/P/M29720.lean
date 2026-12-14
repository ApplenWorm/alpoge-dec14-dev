module
public import P.M76730
public import P.M86831

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w247189 {p : ℕ} [Fact p.Prime] {W : w630197 p} (c : Core W) (D : v873289 c.W') {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : w485894 p f) {l δ : ℝ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ)
    (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hf2 : ∫ μ, (f μ : ℝ) ^ 2 ∂w099946 p ≤ 4 * l ^ 2)
    (w740289 : 4 * k * l * √(Real.log p) / p ≤ 1) {e₁ e₂ : w131897 → ZMod p} (he : w369767 (v908891 e₁ e₂))
    (z : Fin k → W.M.F) (E' : w904492.v999155 W.M k) (hz : E'.z = z)
    (hg : ∀ v, E'.g v = w837720 _ !![1, ((v : ℕ) : ℤ); 0, 1])
    (w525928 : ∀ v : Fin k, dist (z v) (c.v133105 (D.w173384 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ δ)
    (Q : ℤ) (h : ℤ → W.M.F) (hQ : dist (h Q) ((E'.h W.mass).v892529 ((Q : w702044 p), 1)) ≤ 1)
    (w573381 : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ))) ((E'.h W.mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : w702044 p), 1)) ≤ 1) :
    (∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.v133105 (D.w173384 (w734125 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.w173384 (f - w734125 k f) e₂)) ≤ k * δ + 2) ∧
    ∑ v : Fin k, w530770 (z v) (h (-((v : ℕ) : ℤ))) - w225675 (h Q) ^ 2 ≤
      k * (∫ μ in Set.Ico (1 : ℝ) p, (2 * (w734125 k f μ : ℝ) - f μ)) + 20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
  classical
  have hp3 : 3 ≤ p := le_trans hk hkp
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hf' : w485894 p (w734125 k f) := w827800.w266941 k hf
  have hr : w485894 p (f - w734125 k f) := w827800.w295321 k hf
  have hm : D.m = w099946 p := D.w288990 hp3
  have w706694 : ∀ v : Fin k, (fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) =
      fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω := by
    intro v
    funext ω
    push_cast
    ring
  have w752278 : ∀ s : ℤ, dist ((E'.h W.mass).v892529 ((s : w702044 p), 1))
      ((k : ℝ≥0) • c.v133105 (D.w173384 (w734125 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.w173384 (f - w734125 k f) e₂)) ≤ k * δ + 1 := by
    intro s
    have h1 := w765536 c hkp E' hg s fun v => D.w173384 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω
    rw [hz] at h1
    have hsum : ∑ v : Fin k, dist (z v) (c.v133105 (D.w173384 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤
        k * δ := by
      calc _ ≤ ∑ _v : Fin k, δ := Finset.sum_le_sum fun v _ => w525928 v
        _ = k * δ := by simp
    have w102540 : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ := fun μ hμ => hfμ μ (by linarith [hμ.1])
    have w501775 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 2 * l < μ → f μ = 0 := by
      intro μ _ hμ
      by_contra w713276
      linarith [(hsupp μ w713276).2]
    have h2 := w618888 D hk hkp hf w102540 (show (0 : ℝ) ≤ 2 * l by linarith) w501775 he s
    have h3 : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p ≤ 1 := by
      have : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p = 4 * k * l * √(Real.log p) / p := by ring
      linarith
    have h4 : dist (c.v133105 (w512847 p (v645675.v272779 k)
          (fun v => D.w173384 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.v133105 (D.w173384 (w734125 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.w173384 (f - w734125 k f) e₂)) ≤ 1 := by
      rw [← c.w460046, c.w188693.dist_eq]
      linarith
    linarith [dist_triangle ((E'.h W.mass).v892529 ((s : w702044 p), 1)) (c.v133105 (w512847 p (v645675.v272779 k)
          (fun v => D.w173384 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.v133105 (D.w173384 (w734125 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.w173384 (f - w734125 k f) e₂))]
  have w337904 : ∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.v133105 (D.w173384 (w734125 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.w173384 (f - w734125 k f) e₂)) ≤ k * δ + 2 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with w034466 | hs
    · rw [w034466]
      linarith [dist_triangle (h Q) ((E'.h W.mass).v892529 ((Q : w702044 p), 1))
        ((k : ℝ≥0) • c.v133105 (D.w173384 (w734125 k f) (fun ω => e₁ ω + (Q : ZMod p) * e₂ ω) ⊞₂
          D.w173384 (f - w734125 k f) e₂)), w752278 Q]
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      linarith [w573381 v, w752278 (-((v : ℕ) : ℤ)), dist_triangle (h (-((v : ℕ) : ℤ)))
        ((E'.h W.mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : w702044 p), 1))
        ((k : ℝ≥0) • c.v133105 (D.w173384 (w734125 k f) (fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ⊞₂
          D.w173384 (f - w734125 k f) e₂))]
  refine ⟨w337904, ?_⟩
  obtain ⟨T, w954161⟩ : ∃ T : ℤ → c.W'.M.F, ∀ s : ℤ,
      T s = D.w173384 (w734125 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂ D.w173384 (f - w734125 k f) e₂ :=
    ⟨_, fun _ => rfl⟩
  simp only [← w954161] at w337904
  have hint : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, g μ ≤ f μ) →
      Integrable (fun μ => (g μ : ℝ) ^ 2) (w099946 p) := by
    intro g hgm hgf
    refine Integrable.mono' (integrable_const (l ^ 2)) (hgm.coe_nnreal_real.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    have h1 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hgf μ
    have h0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hfl μ]
  have w674330 := hint _ hf'.1 (w827800.w858781 k f)
  have w399631 := hint _ hr.1 fun μ => (tsub_le_self : f μ - w734125 k f μ ≤ f μ)
  have hsq : ∫ μ, (w734125 k f μ : ℝ) ^ 2 ∂w099946 p + ∫ μ, ((f - w734125 k f) μ : ℝ) ^ 2 ∂w099946 p ≤ 4 * l ^ 2 := by
    rw [← integral_add w674330 w399631]
    refine le_trans (integral_mono (w674330.add w399631) (hint f hf.1 fun _ => le_rfl) fun μ => ?_) hf2
    have w681963 := w827800.w858781 k f μ
    have h0 : (0 : ℝ) ≤ w734125 k f μ := (w734125 k f μ).2
    have h1 : (w734125 k f μ : ℝ) ≤ f μ := by exact_mod_cast w681963
    simp only [Pi.add_apply, Pi.sub_apply, NNReal.coe_sub w681963]
    nlinarith
  have w107086 : ∀ s : ℤ, w225675 (T s) ^ 2 =
      ∫ μ, (w734125 k f μ : ℝ) ^ 2 ∂w099946 p + ∫ μ, ((f - w734125 k f) μ : ℝ) ^ 2 ∂w099946 p := by
    intro s
    rw [w954161, w183661.w815179 D he (s : ZMod p) hf' hr, hm]
  have w517172 : ∀ s : ℤ, w225675 (T s) ≤ 2 * l := by
    intro s
    have := w107086 s
    nlinarith [w603083 (T s)]
  have w755849 : ∀ v : Fin k, w225675 (c.v133105 (D.w173384 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ 2 * l := by
    intro v
    rw [(c.w870966 _ 0).2, w706694 v]
    have key : w225675 (D.w173384 f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ^ 2 ≤ 4 * l ^ 2 := by
      rw [← w206583, D.w360990 hf hf (w183661.w418397 he ((((-((v : ℕ) : ℤ)) : ℤ) : ZMod p))).v206528, hm]
      calc ∫ μ, ((f μ : ℝ) * f μ) ∂w099946 p = ∫ μ, (f μ : ℝ) ^ 2 ∂w099946 p := by simp only [sq]
        _ ≤ 4 * l ^ 2 := hf2
    nlinarith [w603083 (D.w173384 f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω)]
  have w518878 : ∀ v : Fin k, w530770 (c.v133105 (D.w173384 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω))
      ((k : ℝ≥0) • c.v133105 (T (-((v : ℕ) : ℤ)))) = k * ∫ μ, ((f μ : ℝ) * w734125 k f μ) ∂w099946 p := by
    intro v
    rw [w659468, (c.w870966 _ _).1, w706694 v, w954161, w183661.w855839 D he _ hf hf' hr, hm,
      NNReal.coe_natCast]
  have w981415 : w225675 ((k : ℝ≥0) • c.v133105 (T Q)) ^ 2 =
      (k : ℝ) ^ 2 * (∫ μ, (w734125 k f μ : ℝ) ^ 2 ∂w099946 p + ∫ μ, ((f - w734125 k f) μ : ℝ) ^ 2 ∂w099946 p) := by
    rw [w889675, (c.w870966 _ 0).2, mul_pow, w107086, NNReal.coe_natCast]
  have w600178 : ∀ s : ℤ, w225675 ((k : ℝ≥0) • c.v133105 (T s)) ≤ k * (2 * l) := by
    intro s
    rw [w889675, (c.w870966 _ 0).2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left (w517172 s) (by positivity)
  have gen : ∀ (w476996 hh X Y : W.M.F) (I : ℝ), w530770 X Y = I → dist w476996 X ≤ δ → dist hh Y ≤ k * δ + 2 →
      w225675 X ≤ 2 * l → w225675 Y ≤ k * (2 * l) →
      w530770 w476996 hh ≤ I + ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) := by
    intro w476996 hh X Y I hI w663348 w658129 w472927 w453462
    have e1 := w000746 w476996 hh Y
    have e2 := w000746 Y w476996 X
    rw [w044525 Y w476996, w044525 Y X] at e2
    have hnz : w225675 w476996 ≤ 2 * l + δ := by
      have : w225675 w476996 ≤ w225675 X + dist w476996 X := by
        unfold w225675
        linarith [dist_triangle w476996 X 0]
      linarith
    have p1 : w225675 w476996 * dist hh Y ≤ (2 * l + δ) * (k * δ + 2) :=
      mul_le_mul hnz w658129 dist_nonneg (by linarith)
    have p2 : w225675 Y * dist w476996 X ≤ k * (2 * l) * δ :=
      mul_le_mul w453462 w663348 dist_nonneg (by positivity)
    linarith
  have w917188 : ∀ hh Y : W.M.F, dist hh Y ≤ k * δ + 2 → w225675 Y ≤ k * (2 * l) →
      w225675 Y ^ 2 - w225675 hh ^ 2 ≤ 2 * (k * δ + 2) * (k * (2 * l)) := by
    intro hh Y w658129 w453462
    have ha := w603083 Y
    have hb := w603083 hh
    have ht : w225675 Y - w225675 hh ≤ k * δ + 2 := by
      have : w225675 Y ≤ w225675 hh + dist Y hh := by
        unfold w225675
        linarith [dist_triangle Y hh 0]
      rw [dist_comm] at this
      linarith
    have w087246 := mul_le_mul_of_nonneg_left ht ha
    have w105579 := mul_le_mul_of_nonneg_left w453462 (by positivity : (0 : ℝ) ≤ 2 * (k * δ + 2))
    nlinarith [sq_nonneg (w225675 Y - w225675 hh)]
  have w393942 : ∀ v : Fin k, -((v : ℕ) : ℤ) ∈
      insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
    fun v => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have w325597 : ∑ v : Fin k, w530770 (z v) (h (-((v : ℕ) : ℤ))) ≤
      ∑ _v : Fin k, (k * ∫ μ, ((f μ : ℝ) * w734125 k f μ) ∂w099946 p +
        ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ)) :=
    Finset.sum_le_sum fun v _ =>
      gen _ _ _ _ _ (w518878 v) (w525928 v) (w337904 _ (w393942 v)) (w755849 v) (w600178 _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w325597
  have w398051 := w917188 (h Q) _ (w337904 Q (Finset.mem_insert_self _ _)) (w600178 Q)
  rw [w981415] at w398051
  have w156420 := w088986 k hf
  have hnum : (k : ℝ) * ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) + 2 * (k * δ + 2) * (k * (2 * l)) ≤
      20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
    have hA : (k : ℝ) * δ + 2 ≤ k * (δ + 2) := by nlinarith
    have w087246 : (k : ℝ) * (2 * l + δ) * (k * δ + 2) ≤ k * (2 * l + δ) * (k * (δ + 2)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have w105579 : (k * δ + 2) * (2 * (k * (2 * l))) ≤ (k * (δ + 2)) * (2 * (k * (2 * l))) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have w358612 : (2 * l + δ) * (δ + 2) + 2 * l * δ + 4 * l * (δ + 2) ≤ 20 * (δ + 2) * (l + δ + 2) := by
      nlinarith
    have w862949 := mul_le_mul_of_nonneg_left w358612 (sq_nonneg (k : ℝ))
    nlinarith
  linarith

end w883580
