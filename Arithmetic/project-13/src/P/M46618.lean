import P.M10357

section

noncomputable section
namespace w439130.V.v756704
open w357961 w357961.w560388.w846893 NumberField Module w351061
open w439130.w966260.Core (v827334)

def w787351 {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (v943885 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (w080701.w702044 p), w094771 I c →
    ∃ Q : v129527 (w080701.w702044 p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ w271546 p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ w271546 p _ _ 1 k ∧ κ.w042895 𝓜 l D p n c Q R

end w439130.V.v756704

end

end

section

noncomputable section
namespace w439130.V.v756704
open w357961 w357961.w560388.w846893 NumberField Module w351061 Height

theorem w114444 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f => Function.mulSupport fun w : FinitePlace F => w (x f))
    fun f => FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw => Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem w833399 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x y : φ → F)
    (hx : ∀ f, x f ≠ 0)
    (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    w136331 (fun f => x f ^ m * y f ^ k) a b = m * w136331 x a b + k * w136331 y a b := by
  have key : ∀ r t : ℝ, r ≠ 0 → t ≠ 0 → Real.log (r ^ m * t ^ k) =
      m * Real.log r + k * Real.log t :=
    fun r t hr w846707 => by rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ w846707), Real.log_pow,
                               Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
        (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs : ∀ (z : φ → F) (c : ℝ), (∀ f, z f ≠ 0) →
      (Function.support fun w : FinitePlace F => c * Real.log (w (z (b w)))).Finite := fun z c hz =>
    (w114444 z hz b).subset fun w hw => by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) + k * ∑ᶠ w : FinitePlace F,
          Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
        (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [w136331]
  rw [e1, e2]
  ring

theorem w985851 (sizes : w124178) {F Φ : Type} [Field F] [NumberField F]
    [Fintype Φ]
    (v : Φ → F) (w573381 : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (v (b w))) ≤
      ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := sizes F Φ v a b
  have w159769 : ∀ r : ℝ, Real.log r ≤ Real.posLog r :=
      fun r => show Real.log r ≤ max 0 (Real.log r) from le_max_right _ _
  refine le_trans (add_le_add ?_ ?_) hle
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (w159769 _) (Nat.cast_nonneg _)
  · exact finsum_le_finsum (w114444 v w573381 b) hfin fun w => w159769 _

end w439130.V.v756704

end

end
