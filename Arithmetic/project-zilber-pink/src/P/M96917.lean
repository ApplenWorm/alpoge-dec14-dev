module

public import P.M20904
public import P.M80717

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w859841
universe u
open w903466 w560912

section One
variable {L : Type*} [w694147 L]

theorem w822480 (x : w560912 L) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ a, f a ∂x.v008408 = ∫ p, f p.1 ∂w663959 x x := by
  rw [← w560912.w687610 x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem w434915 : w143928 id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem w745800 (t : ℝ≥0) : w143928 fun a => t * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]
    gcongr
    linarith⟩

theorem w571686 (A : ℝ≥0) : w143928 fun a => max (-A) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

theorem w948025 {φ : ℝ → ℝ} (h : w143928 φ) (x y : w560912 L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂w663959 x y := by
  have hφ : Measurable φ := h.mono.measurable
  have e := w560912.w658064 φ id h w434915 x y
  simp only [w560912.v637671, id_eq] at e
  rw [w560912.w375710, e, integral_map (by fun_prop) (by fun_prop)]

theorem w261769 (x : w560912 L) (c d : ℝ) :
    dist (x.v933416 c) (x.v933416 d) ≤ |c - d| * √(v296260 L) := by
  refine w560912.w363269 (abs_nonneg _) ?_ ?_ <;> intro a <;>
    simp only [w560912.w328518] <;> apply x.anti <;>
    linarith [le_abs_self (c - d), neg_abs_le (c - d)]

theorem w038111 (x y : w560912 L) : w225675 (x ⊞₂ y) ^ 2 = w530770 (x ⊞₂ y) x + w530770 (x ⊞₂ y) y := by
  have h1 := v758105 x (x ⊞₂ y)
  have h2 := v758105 y (y ⊞₂ x)
  rw [w809199] at h1 h2
  rw [w661912] at h2
  linarith [w044525 (x ⊞₂ y) x, w044525 (x ⊞₂ y) y]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {N : Type u} [w694147 N]
  {U : w694147.v821677 𝒰 L N} {x y : ∀ i, w560912 (L i)} {z w : w560912 N}

namespace w317132

theorem w260319 (hx : w317132 U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).v008408) 𝒰 (𝓝 (∫ a, f a ∂z.v008408)) := by
  simp only [w822480 _ hf]
  exact hx.w064986 hx (f := fun p => f p.1) (hf.comp continuous_fst) (C := C) fun p => by
    nlinarith [hC p.1, (abs_nonneg _).trans (hC 0), sq_nonneg p.2]

theorem w826453 (hx : w317132 U x z) (hy : w317132 U y w) :
    Tendsto (fun i => w530770 (x i) (y i)) 𝒰 (𝓝 (w530770 z w)) := by
  simp only [w560912.w360990]
  exact hx.w064986 hy (f := fun p => p.1 * p.2) (by fun_prop) (C := 1) fun p => by
    rw [abs_mul]; nlinarith [abs_mul_abs_self p.1, abs_mul_abs_self p.2, sq_nonneg (|p.1| - |p.2|)]

theorem w795797 (hx : w317132 U x z) : Tendsto (fun i => w225675 (x i)) 𝒰 (𝓝 (w225675 z)) := by
  simpa only [w206583, Real.sqrt_sq (w603083 _)] using (hx.w826453 hx).sqrt

theorem w844922 (hx : w317132 U x z) (hy : w317132 U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [← v758105, Real.sqrt_sq dist_nonneg] using (((hx.w795797.pow 2).add
    (hy.w795797.pow 2)).sub ((hx.w826453 hy).const_mul 2)).sqrt

theorem w557434 (hx : w317132 U x z) : Tendsto (fun i => (x i).v463997) 𝒰 (𝓝 z.v463997) := by
  simp only [w560912.v463997]
  exact hx.w260319 (f := fun a => a) continuous_id (C := 1) fun a => by
    nlinarith [abs_mul_abs_self a, sq_nonneg (|a| - 1)]

theorem congr (hx : w317132 U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : w317132 U y z := by
  have hc : w044106 U x = w044106 U y :=
    funext fun b => U.w987675 (h.mono fun i hi => congrArg (·.step b) hi)
  exact ⟨hx.w615437.congr h, fun a => by rw [hx.step a, w106380, w106380, hc]⟩

theorem w883905 (hx : w307669 𝒰 x) (h : ∀ a, w044106 U x a = z.step a) : w317132 U x z :=
  ⟨hx, fun a => by rw [z.left a, w106380]; simp only [h]⟩

theorem w586441 (hx : w317132 U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) :
    w317132 U y z := by
  have hy : w307669 𝒰 y := w307669.v886026 fun ε hε =>
    ⟨x, hx.w615437, (h.eventually (ge_mem_nhds hε)).mono fun i hi => by rwa [dist_comm]⟩
  obtain ⟨v, w573381⟩ := w415851 U hy
  have e : dist z v = 0 := tendsto_nhds_unique (hx.w844922 w573381) h
  rwa [dist_eq_zero.1 e]

theorem v777704 (U : w694147.v821677 𝒰 L N) (S : ∀ i, L i) :
    w317132 U (fun i => v777704 (S i)) (v777704 (U.cls S)) := by
  refine w883905 (w307669.w990939 (R := 1) (.of_forall fun i => ?_)) fun a => ?_
  · refine w756584 ?_ ?_ <;> intro a <;> simp only [w560912.w683294, w560912.w340612] <;>
      split_ifs <;> simp <;> linarith
  simp only [w044106, w560912.w340612]
  split_ifs <;> first | exact U.w263658 | exact U.w971601 | rfl

theorem const (U : w694147.v821677 𝒰 L N) (c : ℝ) : w317132 U (fun _ => const c) (const c) := by
  refine w883905 (w307669.w990939 (R := |c|) (.of_forall fun i => ?_)) fun a => ?_
  · refine w756584 ?_ ?_ <;> intro a <;> simp only [w560912.w683294] <;> split_ifs <;>
      simp <;> linarith [neg_abs_le c, le_abs_self c]
  simp only [w044106, w560912.w683294]
  split_ifs <;> first | exact U.w263658 | exact U.w971601

theorem box (hx : w317132 U x z) (hy : w317132 U y w) : w317132 U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, w573381⟩ := w415851 U (hx.w615437.box hy.w615437)
  have e1 : w225675 v ^ 2 = w225675 (z ⊞₂ w) ^ 2 := tendsto_nhds_unique (w573381.w795797.pow 2) (by
    simpa only [w909958] using
      ((hx.w795797.pow 2).add (hy.w795797.pow 2)).add ((hx.w826453 hy).const_mul 2))
  have e2 : w530770 v z + w530770 v w = w225675 v ^ 2 :=
    tendsto_nhds_unique ((w573381.w826453 hx).add (w573381.w826453 hy))
      (Tendsto.congr (fun i => w038111 (x i) (y i)) (w573381.w795797.pow 2))
  have hn := (pow_left_inj₀ (w603083 v) (w603083 _) two_ne_zero).1 e1
  exact (w966426 hn.le (e1.symm.trans e2.symm).le) ▸ w573381

theorem comp (hx : w317132 U x z) {φ : ℝ → ℝ} (h : w143928 φ) (hc : Continuous φ) :
    w317132 U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, w573381⟩ := w415851 U (hx.w615437.comp h)
  obtain ⟨K, hK⟩ := h.w127987
  have hb : ∀ p : ℝ × ℝ, |(φ p.1 - p.2) ^ 2| ≤ (4 * K ^ 2 + 2) * (1 + p.1 ^ 2 + p.2 ^ 2) :=
      fun p => by
    have := sq_le_sq' (abs_le.1 (hK p.1)).1 (abs_le.1 (hK p.1)).2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), mul_nonneg (sq_nonneg K) (sq_nonneg (|p.1| - 1)),
      abs_mul_abs_self p.1, mul_nonneg (sq_nonneg K) (sq_nonneg p.2), sq_nonneg p.1]
  have lim := hx.w064986 w573381 (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) hb
  simp only [← w948025 h, dist_self] at lim
  have e : dist (z.comp φ h) v ^ 2 = 0 ^ 2 := tendsto_nhds_unique lim tendsto_const_nhds
  rwa [dist_eq_zero.1 ((pow_left_inj₀ dist_nonneg le_rfl two_ne_zero).1 e)]

theorem v311397 (hx : w317132 U x z) (A : ℝ≥0) : w317132 U (fun i => (x i).v311397 A) (z.v311397 A) := by
  simp only [w560912.w789865 A (w571686 A)]
  exact hx.comp (w571686 A) (by fun_prop)

theorem smul (hx : w317132 U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    w317132 U (fun i => t i • x i) (τ • z) := by
  have h1 : w317132 U (fun i => τ • x i) (τ • z) := by
    simp only [w560912.w141597 τ (w745800 τ)]
    exact hx.comp (w745800 τ) (by fun_prop)
  refine h1.w586441 ?_
  have e : ∀ i, dist (τ • x i) (t i • x i) = |(τ : ℝ) - t i| * w225675 (x i) :=
    fun i => w903466.w373261 _ _ _
  simp only [e]
  simpa using
    ((tendsto_const_nhds (x := (τ : ℝ))).sub (NNReal.tendsto_coe.2 ht)).abs.mul hx.w795797

theorem v933416 (hx : w317132 U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    w317132 U (fun i => (x i).v933416 (c i)) (z.v933416 γ) := by
  have h1 : w317132 U (fun i => (x i).v933416 γ) (z.v933416 γ) := by
    simpa only [w560912.w618397] using hx.box (w317132.const U γ)
  refine h1.w586441
    (squeeze_zero (fun i => dist_nonneg) (fun i => w261769 (x i) γ (c i)) ?_)
  simpa using ((tendsto_const_nhds (x := γ)).sub hc).abs.mul U.w702817.sqrt

private theorem v558824 {M : I → Type u} [∀ i, w694147 (M i)] {N' : Type u} [w694147 N']
    {U' : w694147.v821677 𝒰 M N'} {x' : ∀ i, w560912 (M i)} {u v : w560912 N'} (w573381 : w317132 U' x' v)
    (hm : Tendsto (fun i => (x' i).v463997) 𝒰 (𝓝 u.v463997)) (hle : ∀ a, u.step a ≤ v.step a) :
    w317132 U' x' u := by
  have w451795 := w440898 hle (tendsto_nhds_unique w573381.w557434 hm).le
  exact w560912.ext (funext fun a => eq_of_le_of_not_lt (hle a) fun hlt =>
    (w919496.strict hlt).ne (by rw [← w560912.w212221, ← w560912.w212221, w451795])) ▸ w573381

theorem v470658 {L' : I → Type u} [∀ i, w694147 (L' i)] {N' : Type u} [w694147 N']
    (U' : w694147.v821677 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (w573381 : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : w317132 U x z) :
    w317132 U' (fun i => v470658 (f i) (w573381 i) (ht i) (x i)) (v470658 F hV hT z) := by
  obtain ⟨v, w013595⟩ :=
    w415851 U' (hx.w615437.w575245 (Eventually.of_forall fun i => w560912.w311355 _ _ _ _))
  refine w013595.v558824 (by simpa only [w560912.w274516] using hx.w557434) fun a => ?_
  rw [w560912.w040377, w013595.step a, hx.step a, w106380]
  exact le_iInf₂ fun b hb => (F.monotone (w334596 U x hb)).trans_eq (hF _)

theorem v074346 {L₀ : Type*} [w694147 L₀] (f : ∀ i, L₀ →o L i) (w573381 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : w560912 L₀) :
    w317132 U (fun i => w560912.v470658 (f i) (w573381 i) (ht i) z) (w560912.v470658 F hV hT z) := by
  obtain ⟨v, w013595⟩ := w415851 U (w307669.w439627 (μ := z.v008408)
    (Eventually.of_forall fun i => w560912.w311355 (f i) (w573381 i) (ht i) z))
  refine w013595.v558824 (by simp only [w560912.w274516]; exact tendsto_const_nhds) fun a => ?_
  rw [w560912.w040377, w013595.step a, w106380]
  exact le_iInf₂ fun b hb => (F.monotone (z.anti (le_of_lt hb))).trans_eq (hF _)

end w317132
end w357961.w859841
