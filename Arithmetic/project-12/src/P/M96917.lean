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

theorem w822480 (x : w560912 L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.v008408 = ∫ p, f p.1 ∂w663959 x x := by
  rw [← w687610 x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem w434915 : w143928 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem w745800 (t : ℝ≥0) : w143928 fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem w571686 (A : ℝ≥0) : w143928 fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

theorem w948025 {φ : ℝ → ℝ} (h : w143928 φ) (x y : w560912 L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂w663959 x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← v637671 w434915 y]
  rw [w375710, w658064, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem w261769 (x : w560912 L) (c d : ℝ) : dist (x.v933416 c) (x.v933416 d) ≤ |c - d| * √(v296260 L) :=
  w363269 (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem w038111 (x y : w560912 L) : w225675 (x ⊞₂ y) ^ 2 = w530770 (x ⊞₂ y) x + w530770 (x ⊞₂ y) y := by
  have h₁ := w809199 x y
  have h₂ := w809199 y x
  rw [w661912 y x] at h₂
  rw [w530770, w530770, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, w694147 (L i)] {N : Type u} [w694147 N]
  {U : w694147.v821677 𝒰 L N} {x y : ∀ i, w560912 (L i)} {z w : w560912 N}

namespace w317132

theorem w260319 (hx : w317132 U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).v008408) 𝒰 (𝓝 (∫ a, f a ∂z.v008408)) := by
  have w819175 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [w822480 _ hf]
  exact hx.w064986 hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) w819175)

theorem w826453 (hx : w317132 U x z) (hy : w317132 U y w) : Tendsto (fun i => w530770 (x i) (y i)) 𝒰 (𝓝 (w530770 z w)) := by
  simp only [w360990]
  refine hx.w064986 hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem w795797 (hx : w317132 U x z) : Tendsto (fun i => w225675 (x i)) 𝒰 (𝓝 (w225675 z)) := by
  simpa only [w206583, Real.sqrt_sq (w603083 _)] using (hx.w826453 hx).sqrt

theorem w844922 (hx : w317132 U x z) (hy : w317132 U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [w206583, ← v758105, Real.sqrt_sq dist_nonneg] using
    (((hx.w826453 hx).add (hy.w826453 hy)).sub ((hx.w826453 hy).const_mul 2)).sqrt

theorem w557434 (hx : w317132 U x z) : Tendsto (fun i => (x i).v463997) 𝒰 (𝓝 z.v463997) :=
  hx.w260319 continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

theorem congr (hx : w317132 U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : w317132 U y z :=
  ⟨hx.w615437.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.w987675 (h.mono fun i hi => by rw [hi])⟩

theorem w883905 (hx : w307669 𝒰 x) (h : ∀ a, w044106 U x a = z.step a) : w317132 U x z :=
  ⟨hx, fun a => by simp only [w106380, h, ← z.left]⟩

theorem w586441 (hx : w317132 U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : w317132 U y z := by
  obtain ⟨w, hy⟩ := w415851 U (x := y) <| w307669.v886026 fun ε hε =>
    ⟨x, hx.w615437, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.w844922 hy) h)]

theorem v777704 (U : w694147.v821677 𝒰 L N) (S : ∀ i, L i) : w317132 U (fun i => v777704 (S i)) (v777704 (U.cls S)) := by
  refine w883905 (w307669.w990939 (R := 1) (.of_forall fun i => ⟨fun a ha => w810909 _ (by linarith),
    fun a ha => w768250 _ ha⟩)) fun a => ?_
  simp only [w044106, w340612]
  split_ifs
  exacts [U.w263658, rfl, U.w971601]

theorem const (U : w694147.v821677 𝒰 L N) (c : ℝ) : w317132 U (fun _ => const c) (const c) := by
  refine w883905 (w307669.w990939 (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => w747297 (ha.trans (neg_abs_le c)),
      fun a ha => w185575 ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [w044106, w683294]
  split_ifs
  exacts [U.w263658, U.w971601]

theorem box (hx : w317132 U x z) (hy : w317132 U y w) : w317132 U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, w573381⟩ := w415851 U (hx.w615437.box hy.w615437)
  have norm : w225675 v ^ 2 = w225675 (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (w573381.w795797.pow 2) ?_
    simp only [w909958]
    exact ((hx.w795797.pow 2).add (hy.w795797.pow 2)).add ((hx.w826453 hy).const_mul 2)
  have prod : w225675 v ^ 2 = w530770 v z + w530770 v w := by
    refine tendsto_nhds_unique (w573381.w795797.pow 2) ?_
    simp only [w038111]
    exact (w573381.w826453 hx).add (w573381.w826453 hy)
  rwa [← w966426 ((sq_le_sq₀ (w603083 _) (w603083 _)).1 norm.le) (norm.symm.trans prod).le]

theorem comp (hx : w317132 U x z) {φ : ℝ → ℝ} (h : w143928 φ) (hc : Continuous φ) :
    w317132 U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, w573381⟩ := w415851 U (hx.w615437.comp h)
  obtain ⟨C, hC⟩ := h.w127987
  have lim := hx.w064986 w573381 (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← w948025 h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem v311397 (hx : w317132 U x z) (A : ℝ≥0) : w317132 U (fun i => (x i).v311397 A) (z.v311397 A) := by
  simpa only [w789865 A (w571686 A)] using hx.comp (w571686 A) (by fun_prop)

theorem smul (hx : w317132 U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    w317132 U (fun i => t i • x i) (τ • z) := by
  have fixed : w317132 U (fun i => τ • x i) (τ • z) := by
    simpa only [w141597 τ (w745800 τ)] using hx.comp (w745800 τ) (by fun_prop)
  refine fixed.w586441 ?_
  simpa only [w903466.w373261, sub_self, abs_zero, zero_mul, w225675] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.w795797

theorem v933416 (hx : w317132 U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    w317132 U (fun i => (x i).v933416 (c i)) (z.v933416 γ) := by
  have fixed : w317132 U (fun i => (x i).v933416 γ) (z.v933416 γ) := by
    simpa only [w618397] using hx.box (const U γ)
  refine fixed.w586441 (squeeze_zero (fun _ => dist_nonneg) (fun i => w261769 _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.w702817.sqrt

theorem v470658 {L' : I → Type u} [∀ i, w694147 (L' i)] {N' : Type u} [w694147 N'] (U' : w694147.v821677 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (w573381 : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : w317132 U x z) : w317132 U' (fun i => v470658 (f i) (w573381 i) (ht i) (x i)) (v470658 F hV hT z) := by
  refine ⟨hx.w615437.w575245 (.of_forall fun i => w311355 _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => w044106 U x b :=
    Antitone.directed_ge fun _ _ h => w367013 U x h
  rw [w040377, hx.step, w106380, w106380, iInf_subtype', iInf_subtype',
    w694147.w195941 F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem v074346 {L₀ : Type*} [w694147 L₀] (f : ∀ i, L₀ →o L i) (w573381 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : w560912 L₀) :
    w317132 U (fun i => w560912.v470658 (f i) (w573381 i) (ht i) z) (w560912.v470658 F hV hT z) :=
  w883905 (w307669.w439627 (.of_forall fun _ => w311355 _ _ _ _)) fun _ => (hF _).symm

end w317132
end w357961.w859841
