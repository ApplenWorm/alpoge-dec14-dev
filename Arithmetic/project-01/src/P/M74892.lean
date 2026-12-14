import P.M47487
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open scoped ContDiff

namespace w675311.w776185
namespace w926895
variable {n : ℕ} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']

def v958648 (c : ℂ) (j : Fin n) : (E n →L[ℝ] F) →L[ℝ] F :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ F (Pi.single j 1) + c • ContinuousLinearMap.apply ℝ F (Pi.single j I))
theorem w486754 (c : ℂ) (j : Fin n) (L : E n →L[ℝ] F) : v958648 c j L = (1 / 2 : ℂ) • (L (Pi.single j 1) + c • L (Pi.single j I)) := rfl
def v592540 (c : ℂ) (j : Fin n) (f : E n → F) (y : E n) : F := v958648 c j (fderiv ℝ f y)

variable {c c' : ℂ} {j k : Fin n} {f : E n → F} {y : E n}

theorem w301269 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt (by simp)).hasFDerivAt
theorem w549511 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
  h.fderiv_right (m := ∞) le_rfl
theorem w378328 (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem w317009 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => φ z • f z) y := hφ.smul h
theorem w421450 (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (v592540 c j f) y :=
  (v958648 (F := F) c j).contDiff.contDiffAt.comp y (w549511 h)

theorem w030627 (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : v592540 c j (fun z => T (f z)) y = T (v592540 c j f y) := by
  have e : fderiv ℝ (fun z => T (f z)) y = (T.restrictScalars ℝ).comp (fderiv ℝ f y) :=
    ((T.restrictScalars ℝ).hasFDerivAt.comp y (w301269 h)).fderiv
  rw [v592540, e, v592540, w486754, w486754, map_smul, map_add, map_smul]
  rfl

theorem w977770 {J : Type} [Fintype J] {g : J → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    v592540 c j (fun z => ∑ s, g s z) y = ∑ s, v592540 c j (g s) y := by
  rw [v592540, (HasFDerivAt.fun_sum fun s _ => w301269 (h s)).fderiv, map_sum]
  rfl

theorem w292199 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    v592540 c j (fun z => φ z • f z) y = φ y • v592540 c j f y + v592540 c j φ y • f y := by
  rw [v592540, ((w301269 hφ).fun_smul (w301269 h)).fderiv]
  simp only [v592540, w486754, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

theorem w321445 [CompleteSpace F] (h : ContDiffAt ℝ ∞ f y) : v592540 c j (v592540 c' k f) y = v592540 c' k (v592540 c j f) y := by
  have e : ∀ c j, fderiv ℝ (v592540 c j f) y = (v958648 c j).comp (fderiv ℝ (fderiv ℝ f) y) := fun c j =>
    ((v958648 (F := F) c j).hasFDerivAt.comp y (w301269 (w549511 h))).fderiv
  have s := (h.isSymmSndFDerivAt (by simp)).eq
  rw [v592540, e, v592540, e]
  simp only [w486754, ContinuousLinearMap.comp_apply]
  rw [s (Pi.single k 1) (Pi.single j 1), s (Pi.single k 1) (Pi.single j I), s (Pi.single k I) (Pi.single j 1), s (Pi.single k I) (Pi.single j I)]
  module

theorem v891008 (L : E n →L[ℝ] F) (X : E n) : L X = ∑ j, X j • v958648 (-I) j L + ∑ j, starRingEnd ℂ (X j) • v958648 I j L := by
  have e : X = ∑ j, ((X j).re • (Pi.single j 1 : E n) + (X j).im • (Pi.single j I : E n)) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  conv_lhs => rw [e, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, w486754, w486754, ← algebraMap_smul ℂ (X j).re, ← algebraMap_smul ℂ (X j).im]
  match_scalars <;> apply Complex.ext <;> simp <;> ring

theorem w632132 (ξ : E n →L[ℝ] ℂ) : ξ = ∑ j, v958648 (-I) j ξ • w833574 j + ∑ j, v958648 I j ξ • w391106 (w833574 j) := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [v891008 ξ X]
  simp [w833574, w391106, mul_comm]

theorem w845290 (X : E n →L[ℝ] E n) (j : Fin n) : w833574 j ∘L v034485 X = ∑ k, v958648 I k (w833574 j ∘L X) • w391106 (w833574 k) := by
  have a1 : ∀ k : Fin n, I • (Pi.single k 1 : E n) = Pi.single k I := fun k => by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have a2 : ∀ k : Fin n, I • (Pi.single k I : E n) = -Pi.single k 1 := fun k => by rw [← Pi.single_smul', smul_eq_mul, I_mul_I, Pi.single_neg]
  have a3 : ∀ w, (w833574 j ∘L v034485 X) w = (1 / 2 : ℂ) * (X w j + I * X (I • w) j) := fun w => by simp [w833574, v034485, w473444]; ring
  have w560602 : ∀ w, (w833574 j ∘L X) w = X w j := fun _ => rfl
  have h1 : ∀ k, v958648 (-I) k (w833574 j ∘L v034485 X) = 0 := fun k => by
    rw [w486754, a3, a3, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (1 / 4 * X (Pi.single k 1) j) * I_mul_I
  have h2 : ∀ k, v958648 I k (w833574 j ∘L v034485 X) = v958648 I k (w833574 j ∘L X) := fun k => by
    rw [w486754, w486754, a3, a3, w560602, w560602, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (-1 / 4 * X (Pi.single k 1) j) * I_mul_I
  rw [w632132 (w833574 j ∘L v034485 X)]
  simp only [h1, h2, zero_smul, Finset.sum_const_zero, zero_add]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem w313531 {J : Type} [Fintype J] (u : J → J → F) (h : ∀ s t, u s t = -u t s) : ∑ s, ∑ t, u s t = 0 := by
  have e : ∑ s, ∑ t, u s t = -∑ s, ∑ t, u s t := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => h t s
  have e2 : (2 : ℂ) • ∑ s, ∑ t, u s t = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 e
  exact (smul_eq_zero.1 e2).resolve_left two_ne_zero

section gen
variable {J : Type} [Fintype J] (A : J → F →L[ℂ] F) (κ : J → ℂ) (ι : J → Fin n)
def v593690 (f : E n → F) (y : E n) : F := ∑ s, A s (v592540 (κ s) (ι s) f y)

theorem w937093 (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (v593690 A κ ι f) y := ContDiffAt.sum fun s _ => w378328 (A s) (w421450 h)
theorem w767561 (T : F →L[ℂ] F) (h : ContDiffAt ℝ ∞ f y) : v593690 A κ ι (fun z => T (f z)) y = ∑ s, A s (T (v592540 (κ s) (ι s) f y)) :=
  Finset.sum_congr rfl fun s _ => by rw [w030627 T h]
theorem w652498 {J' : Type} [Fintype J'] {g : J' → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    v593690 A κ ι (fun z => ∑ s, g s z) y = ∑ s, v593690 A κ ι (g s) y := by
  simp only [v593690, w977770 h, map_sum]
  exact Finset.sum_comm
theorem w366098 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    v593690 A κ ι (fun z => φ z • f z) y = φ y • v593690 A κ ι f y + ∑ s, v592540 (κ s) (ι s) φ y • A s (f y) := by
  simp only [v593690, w292199 hφ h, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem w665587 {g : E n → F} (h : f =ᶠ[𝓝 y] g) : v593690 A κ ι f y = v593690 A κ ι g y := by
  simp only [v593690, v592540, h.fderiv_eq]
theorem w727833 (T : F →L[ℂ] F) (w : ℂ) (hT : ∀ s, T * A s - A s * T = w • A s) (h : ContDiffAt ℝ ∞ f y) :
    T (v593690 A κ ι f y) - v593690 A κ ι (fun z => T (f z)) y = w • v593690 A κ ι f y := by
  rw [w767561 A κ ι T h, v593690, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (v592540 (κ s) (ι s) f y)) (hT s)
theorem w609698 (T : F →L[ℂ] F) (w : J → ℂ) (hT : ∀ s, A s * T + T * A s = w s • 1) (h : ContDiffAt ℝ ∞ f y) :
    T (v593690 A κ ι f y) + v593690 A κ ι (fun z => T (f z)) y = ∑ s, w s • v592540 (κ s) (ι s) f y := by
  rw [w767561 A κ ι T h, v593690, map_sum, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (v592540 (κ s) (ι s) f y)) (hT s)
theorem w653451 (T : F →L[ℂ] F) (hT : ∀ s, A s * T + T * A s = 0) (h : ContDiffAt ℝ ∞ f y) :
    v593690 A κ ι (fun z => T (f z)) y = -T (v593690 A κ ι f y) := by
  have := w609698 A κ ι T 0 (fun s => by rw [hT, Pi.zero_apply, zero_smul]) h
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at this
  exact eq_neg_of_add_eq_zero_right this
theorem w811828 [CompleteSpace F] (hA : ∀ s t, A s * A t + A t * A s = 0) (h : ContDiffAt ℝ ∞ f y) : v593690 A κ ι (v593690 A κ ι f) y = 0 := by
  have e := w652498 A κ ι (g := fun s z => A s (v592540 (κ s) (ι s) f z)) fun s => w378328 (A s) (w421450 h)
  refine e.trans ?_
  simp only [fun s => w767561 A κ ι (A s) (w421450 (c := κ s) (j := ι s) h)]
  refine w313531 _ fun s t => ?_
  rw [w321445 h]
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
theorem w946205 (hA : ∀ s t, A s * A t + A t * A s = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    v593690 A κ ι (fun z => ∑ t, v592540 (κ t) (ι t) φ z • A t (f z)) y = -∑ t, v592540 (κ t) (ι t) φ y • A t (v593690 A κ ι f y) := by
  rw [w652498 A κ ι fun t => w317009 (w421450 hφ) (w378328 (A t) h)]
  have e : ∀ t, v593690 A κ ι (fun z => v592540 (κ t) (ι t) φ z • A t (f z)) y =
      -(v592540 (κ t) (ι t) φ y • A t (v593690 A κ ι f y)) + ∑ s, v592540 (κ s) (ι s) (v592540 (κ t) (ι t) φ) y • A s (A t (f y)) := fun t => by
    rw [w366098 A κ ι (w421450 hφ) (w378328 (A t) h), w653451 A κ ι (A t) (fun s => hA s t) h, smul_neg]
  refine (Finset.sum_congr rfl fun t _ => e t).trans ?_
  rw [Finset.sum_add_distrib, w313531, add_zero, Finset.sum_neg_distrib]
  intro s t
  rw [w321445 hφ, ← smul_neg]
  congr 1
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
end gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)
def w596062 : Fin n ⊕ Fin n → E n →L[ℝ] ℂ := Sum.elim w833574 fun j => w391106 (w833574 j)
def w488808 : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ => -I) fun _ => I
theorem w912646 : G.w323049 = v593690 G.a (fun _ => -I) id := by
  funext f y
  exact Finset.sum_congr rfl fun j _ => by rw [v592540, w486754, w044465, neg_smul, sub_eq_add_neg]; rfl
theorem w869470 : G.w317159 = v593690 G.b (fun _ => I) id := rfl
theorem v472062 : G.w544493 = v593690 (fun s => G.e (w596062 s)) w488808 (Sum.elim id id) := by
  funext f y
  rw [w451715.w544493, w912646, w869470, v593690, v593690, v593690, Fintype.sum_sum_type]
  rfl
theorem w314360 (φ : E n → ℂ) (z : E n) (u : V) : G.e (fderiv ℝ φ z) u = ∑ t, v592540 (w488808 t) (Sum.elim id id t) φ z • G.e (w596062 t) u := by
  conv_lhs => rw [w632132 (fderiv ℝ φ z)]
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply]
  rfl
theorem w089948 {W : E n → E n} {z : E n} (h : DifferentiableAt ℝ W z) (u : V) :
    G.w076561 (fderiv ℝ W z) u = ∑ j, ∑ k, v592540 I k (fun z => W z j) z • G.b k (G.a' j u) := by
  rw [w451715.w076561, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : fderiv ℝ (fun z => W z j) z = w833574 j ∘L fderiv ℝ W z := ((w833574 j).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  rw [w845290, ← e]
  simp only [map_sum, map_smul, mul_apply_eq_comp, sum_apply, smul_apply]
  rfl
end w926895
open w926895

theorem w230458 : w175199 → w451153 → w143577 := by
  intro _ w107538 n V _ _ _ G f y h
  have := FiniteDimensional.complete ℂ V
  obtain ⟨d1, -, -, -, -, -, wt, -⟩ := w107538 n V G
  have w221971 : ∀ s t : Fin n ⊕ Fin n, G.e (w596062 s) * G.e (w596062 t) + G.e (w596062 t) * G.e (w596062 s) = 0 := fun s t => G.w221971 _ _
  have w128421 : ∀ s t, G.b s * G.b t + G.b t * G.b s = 0 := fun s t => G.w221971 _ _
  have w925231 : ∀ j k, G.b k * G.a' j + G.a' j * G.b k = 0 := fun j k => by
    refine (d1 (w391106 (w833574 k)) (Pi.single j 1)).1.trans ?_
    have : w391106 (w833574 k) (Pi.single j 1) - I * w391106 (w833574 k) (I • Pi.single j 1) = 0 := by
      simp [w391106, w833574, ← mul_assoc]
    rw [this, mul_zero, zero_smul]
  have n1 : G.N (G.w323049 f y) - G.w323049 (fun z => G.N (f z)) y = G.w323049 f y := by
    rw [w912646, w727833 _ _ _ G.N 1 (fun j => (wt j).1) h, one_smul]
  have w570428 : G.N (G.w317159 f y) - G.w317159 (fun z => G.N (f z)) y = -G.w317159 f y := by
    rw [w869470, w727833 _ _ _ G.N (-1) (fun j => (wt j).2.1) h, neg_one_smul]
  refine ⟨by rw [w912646]; exact w937093 _ _ _ h, w937093 G.b (fun _ => I) id h, by rw [v472062]; exact w811828 _ _ _ w221971 h, w811828 G.b (fun _ => I) id w128421 h,
    ?_, n1, w570428, ?_, fun X => ?_, fun φ hφ => ⟨?_, ?_⟩, fun φ hφ => w366098 G.b (fun _ => I) id hφ h, fun W hW => ?_⟩
  · rw [w451715.w544493, w451715.w544493, map_add, add_sub_add_comm, n1, w570428, sub_eq_add_neg]
  · rw [v472062, w727833 _ _ _ G.h 1 (fun s => ?_) h, one_smul]
    rcases s with j | j
    · exact (wt j).2.2.2.2.1
    · exact (wt j).2.2.2.2.2.1
  · rw [v472062, w609698 _ _ _ (G.i X) (fun s => w596062 s X) (fun s => G.w070244 _ _) h, v891008 (fderiv ℝ f y) X, Fintype.sum_sum_type]
    rfl
  · rw [v472062, w366098 _ _ _ hφ h, w314360]
  · simp only [w314360 G φ]
    rw [v472062]
    exact w946205 _ _ _ w221971 hφ h
  · have hj : ∀ j, ContDiffAt ℝ ∞ (fun z => W z j) y := fun j => (w833574 j).contDiff.contDiffAt.comp y hW
    have a0 : ∀ j, v593690 G.b (fun _ => I) id (fun z => G.a' j (f z)) y = -G.a' j (v593690 G.b (fun _ => I) id f y) := fun j =>
      w653451 _ _ _ _ (w925231 j) h
    have w136914 : ∀ w u, G.w136914 w u = ∑ j, w j • G.a' j u := fun w u => by
      rw [(d1 0 w).2.2.2, sum_apply]; rfl
    rw [w869470, w089948 G (w301269 hW).differentiableAt, w089948 G (w301269 hW).differentiableAt]
    constructor
    · simp only [w136914]
      rw [w652498 _ _ _ fun j => w317009 (hj j) (w378328 (G.a' j) h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := w366098 G.b (fun _ => I) id (hj j) (w378328 (G.a' j) h)
      rw [a0, smul_neg] at e
      exact (congrArg (· + _) e).trans (neg_add_cancel_comm _ _)
    · have ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ W z :=
        ((hW.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
      rw [w665587 _ _ _ (ev.mono fun z hz => w089948 G hz (f z)),
        w652498 _ _ _ fun j => ContDiffAt.sum fun k _ => w317009 (w421450 (hj j)) (w378328 (G.b k) (w378328 (G.a' j) h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (w946205 G.b (fun _ => I) id w128421 (hj j) (w378328 (G.a' j) h)).trans ?_
      simp only [a0, map_neg, smul_neg, Finset.sum_neg_distrib, neg_neg]
      rfl

end w675311.w776185
