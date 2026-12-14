module

public import P.M08252
import P.M16536
import P.M08623

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v767560
variable {X : Type*} [MetricSpace X] [v767560 X]

theorem w232291 (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (w281695 x y t) (w281695 x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  w372068.w232291 x y x' y' ht
theorem w098123 (x x' y y' : X) :
    dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  w372068.w098123 x x' y y'
theorem w649846 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (w281695 x y t) = w281695 (f x) (f y) t :=
  w372068.w649846 hf h ht
theorem w525881 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist x (w281695 x y t) = t * dist x y :=
  w372068.w525881 x y ht
theorem w038080 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (w281695 x y t) y = (1 - t) * dist x y :=
  w372068.w038080 x y ht
theorem w626702 {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = w281695 x y t :=
  w372068.w626702 ht h₁ h₂
theorem w039291 (x y : X) : mid x y = mid y x :=
  w372068.w039291 x y
theorem w283495 (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  w372068.w283495 x y z
theorem w056797 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => w281695 (x i) (y i) (t i)) l (𝓝 (w281695 a b τ)) :=
  w372068.w056797 hx hy ht h hτ
theorem w282220 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  w372068.w282220 a b c d
theorem w715077 {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (w281695 x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (w281695 z x s) (w281695 z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  w372068.w715077 hτ h hs ht
theorem w318740 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : Isometry f)
    (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (w281695 x y t) = w281695 (f x) (f y) t :=
  w649846 hf.lipschitzWith (hf.dist_eq x y) ht
theorem w773943 {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • w281695 x y t = w281695 (g • x) (g • y) t :=
  w318740 (isometry_smul X g) x y ht
theorem w258758.v911682 {K : Set X} (h : w258758 K) : w258758 (closure K) :=
  w372068.w287078 h
theorem w258758.v189769 {ι : Sort*} {K : ι → Set X} (h : ∀ i, w258758 (K i)) :
    w258758 (⋂ i, K i) := fun x hx y hy t ht =>
  Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem w258758.v003453 {K K' : Set X} (h : w258758 K) (h' : w258758 K') : w258758 (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem w248633.v003294 [Nonempty X] : w248633 (Set.univ : Set X) :=
  ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, Set.univ_nonempty⟩
theorem w248633.v003453 {K K' : Set X} (h : w248633 K) (h' : w248633 K') (ne : (K ∩ K').Nonempty) :
    w248633 (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.v003453 h'.convex, ne⟩
theorem w248633.v189769 {ι : Sort*} {K : ι → Set X} (h : ∀ i, w248633 (K i)) (ne : (⋂ i, K i).Nonempty) :
    w248633 (⋂ i, K i) :=
  ⟨isClosed_iInter fun i => (h i).closed, w258758.v189769 fun i => (h i).convex, ne⟩
theorem w894486 {Y : Type*} [MetricSpace Y] [v767560 Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : w258758 {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_ofPred_eq, w318740 hf x y ht, w318740 hg x y ht, hx.out, hy.out]
theorem w633440 {Y : Type*} [MetricSpace Y] [v767560 Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : w248633 (Set.range f) :=
  w372068.w633440 hf
theorem w248633.v257266 {K : Set X} (h : w248633 K) : v767560 K :=
  w372068.w716778 h
theorem w248633.w257364 {K : Set X} (h : w248633 K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.v257266; w281695 x y t : K) : X) = w281695 (x : X) y t :=
  have := h.v257266; w318740 isometry_subtype_coe x y ht
omit [v767560 X] in
theorem w878157 [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : v767560 X :=
  w372068.w878157 hD h
instance (priority := 100) w473689 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : v767560 E :=
  w372068.w473689
end v767560

end w357961
