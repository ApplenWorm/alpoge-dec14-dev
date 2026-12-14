import P.M90680
import P.M22425
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace w675311.w776185.w638856
open w413276
variable {n r : ℕ} {Z Y : w990568 (r * n)} {X : w990568 n} (π : Y.M ≃ₜ (Fin r → X.M)) (ψ : Fin r → Z.M → X.M)

def up (z : Z.M) : Y.M := π.symm fun i => ψ i z
theorem w807418 (z : Z.M) (i : Fin r) : π (up π ψ z) i = ψ i z := congrFun (π.apply_symm_apply _) i
theorem v714144 (c : w289150 (r * n) Z.M) (c' : Fin r → w289150 n X.M) :
    v807956 (up π ψ) c (mk π c') = fun y => v569708 fun i => w910573 (ψ i) c (c' i) y :=
  funext fun y => congrArg v569708 (funext fun i => congrArg (c' i) (w807418 π ψ (c.symm y) i))
theorem v509008 {c' : Fin r → w289150 n X.M} {z : Z.M} (h : ∀ i, ψ i z ∈ (c' i).source) : up π ψ z ∈ (mk π c').source :=
  (w976568 π c').v509008.2 fun i => by rw [w807418]; exact h i
theorem v362421 {f : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, w608761 (f i) y) : w608761 (fun y => v569708 fun i => f i y) y :=
  (eventually_all.2 h).mono fun z q => (w778375 ℂ).differentiableAt.comp z (differentiableAt_pi.2 q)

variable {π ψ}
theorem rel (C : v285448) (hp : w039256 X Y π) {F : Z.M → ℂ} (o : v607959 (up π ψ) F) {μ : Z.M → E (r * n) →L[ℝ] E (r * n)}
    {ν : X.M → E n →L[ℝ] E n} {ν' : Y.M → E (r * n) →L[ℝ] E (r * n)}
    (h : ∀ (c : Fin r → w289150 n X.M) c' (W : Fin r → E n → E n) y, w625473 π c c' → (∀ i, v113175 ν (c i) (W i) (π y i)) →
      v113175 ν' c' (fun z => v569708 fun i => W i (v804236 z i)) y) (R : w455481 ψ μ ν) : w371575 (up π ψ) μ ν' := by
  obtain ⟨k, w, hw⟩ := R
  refine ⟨fun y => ?_, fun z => v569708 fun i => w i z, fun z => ?_⟩
  · choose c W q using fun i => k (π y i)
    exact ⟨_, _, h c _ W y (w976568 π c) q⟩
  obtain ⟨c, W, l, q⟩ := hw z
  choose c' W' l' q using q
  have w079641 := h c' _ W' (up π ψ z) (w976568 π c') fun i => by rw [w807418]; exact l' i
  have p : Pair (up π ψ) c (mk π c') z := ⟨l.1, w079641.1, l.2.1, w079641.2.1⟩
  refine ⟨c, _, W, _, l, w079641, ((v972529.w486100 l.2.1 ?_).eventually_nhds.and (v362421 q)).mono fun y e => e.2.congr_of_eventuallyEq e.1⟩
  filter_upwards [v972529.w264126 o.1 p] with x a
  have d := ((v972529.w301269 C o a).restrictScalars ℝ).hasFDerivAt
  have e1 : ∀ i, w910573 (ψ i) c (c' i) = w066048 ℝ i ∘ v807956 (up π ψ) c (mk π c') := fun i => by
    rw [v714144]; exact funext fun y => (w002699 (fun i => w910573 (ψ i) c (c' i) y) i).symm
  have e2 : ∀ i, fderiv ℝ (w910573 (ψ i) c (c' i)) (c x) (W (c x)) = v804236 (fderiv ℝ (v807956 (up π ψ) c (mk π c')) (c x) (W (c x))) i := fun i => by
    rw [e1, ((w066048 ℝ i).hasFDerivAt.comp _ d).fderiv]; rfl
  have w694113 : ∀ i, w910573 (ψ i) c (c' i) (c x) = c' i (π (up π ψ x) i) := fun i => by
    rw [w807418]; exact congrArg (fun x => c' i (ψ i x)) (c.left_inv a.2.2.1)
  have w528749 : ∀ y, w516496 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := fun y => ⟨(hp.w528749 y).1, (hp.w528749 y).2⟩
  simp only [e2, w694113]
  rw [v972529.w882759 a.2.2.1, (w742965 w528749 (w976568 π c') (fun i => (l' i).1) a.2.2.2).2, w001122]
  simp only [w002699, (w976568 π c').at a.2.2.2]
  conv_lhs => rw [← w725632 (fderiv ℝ (v807956 (up π ψ) c (mk π c')) (c x) (W (c x)))]
  rfl
end w675311.w776185.w638856

namespace w675311.w776185
open w638856 w341306.w776185 in
theorem w260804 : v285448 → w750898 → w095059 → w353424 → w370167 → w468015 → w512361 := fun C _ w855738 pl w215611 w797567 n r m G => by
  obtain ⟨C₀, c1, hC⟩ := w797567 (r * n) (Fin m → ℂ) G
  refine ⟨C₀ * ((r * n : ℕ) : ℝ), by positivity, fun Z X K ψ Ω k b j μ ν a w628036 fb h => ?_⟩
  rcases j with _ | j
  · simp
  obtain ⟨Y, π, hp⟩ := w855738 n r X
  obtain ⟨p1, p2⟩ := pl n r X Y π hp
  choose ν' n1 w570428 using p2
  obtain ⟨F, o, rfl⟩ := w215611 (r * n) Z Y (up π ψ) Ω (π.symm.continuous.comp (continuous_pi w628036.1)) fun z => by
    obtain ⟨c, c', f, a1, a2, a3, w560602, w531508⟩ := w628036.2 z
    refine ⟨c, w413276.mk π c', f, ⟨a1, ((p1 c').2 _ (w413276.w976568 π c') fun i => (w560602 i).1).1, a2, v509008 π ψ fun i => (w560602 i).2.1⟩, ?_⟩
    rw [v714144]
    exact ⟨v362421 fun i => (w560602 i).2.2, a3, w531508⟩
  have q := hC Z Y K _ F k b (List.ofFn fun i => (μ i, ν' (ν i))) a o fb (List.forall_mem_ofFn_iff.2 fun i =>
    ⟨w638856.rel C hp o (n1 _) (h i).1, (h i).2.1, w570428 _ a (h i).2.2⟩)
  rw [List.map_ofFn, List.length_ofFn] at q
  refine q.trans (mul_le_mul_of_nonneg_right ?_ (by unfold w142498; positivity))
  rw [mul_assoc, mul_pow C₀, mul_pow (C₀ ^ _), ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2]
  refine mul_le_mul_of_nonneg_right (le_self_pow₀ c1 (by omega)) ?_
  rw [pow_mul]
  exact sq_nonneg _
end w675311.w776185
