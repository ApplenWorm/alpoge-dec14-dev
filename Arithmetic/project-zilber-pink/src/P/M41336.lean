module
public import P.M12300
import P.M58294
import P.M26432

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w388037
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

section w527648
variable (p : ℕ) [Fact p.Prime]

theorem w306083 (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem w077985 : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

def w501155 (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • w381057 (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem w848454 (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • w501155 p f z = w381057 (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (w306083 p f) _

theorem w419663 (f : ℕ) (z : M.F) : w327685 ((p : ℝ≥0) ^ f • w501155 p f z) (p ^ f * f) :=
  w848454 p f z ▸ w179018 _ _

theorem w324433 (f : ℕ) (z : M.F) : dist (w501155 p f z) z ≤ √M.v296260 / p ^ f + dist z (z.v311397 f) := by
  have hc := w306083 p f
  refine (dist_triangle_right _ _ (z.v311397 f)).trans (add_le_add ?_ le_rfl)
  rw [w501155, w381057, Nat.cast_mul, Nat.cast_pow, w560912.w936414 hc]
  nth_rw 2 [← inv_smul_smul₀ hc (z.v311397 f)]
  grw [w903466.v039638, dist_comm, w560912.w756577]
  simp [w322504.w948958, div_eq_inv_mul]

theorem w293448 (z : M.F) : Tendsto (fun f => w501155 p f z) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (w324433 p · z) ?_
  simpa using ((tendsto_const_nhds (x := √M.v296260)).div_atTop (w077985 p)).add
    (w560912.w829514 z)

theorem w931825 {𝒟 : Set (v885827 M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (w501155 p f z).step a ∈ 𝒟 := by
  rw [w501155, w560912.w927538 (inv_ne_zero (w306083 p f)), w381057, w560912.w722726, w560912.w664324]
  split_ifs <;> simp_all [w560912.w927538 (w306083 p f)]
end w527648

section Node
omit [Field K]
def v272779 (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem w651890 (N : Finset (OnePoint K)) (v : Fin N.card) : v272779 N v ∈ N := (N.equivFin.symm v).2

theorem w505798 {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, v272779 N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [v272779]⟩

theorem w607899 {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (v272779 N v) = ∑ w ∈ N, F w :=
  (Equiv.sum_comp N.equivFin.symm fun w : N => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem w404921 {a b : OnePoint K} (h : a ≠ b) :
    w004295 a 0 0 * w004295 b 0 1 ≠ w004295 a 0 1 * w004295 b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp_all [w004295, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure w302273 (f : ℕ) (y : OnePoint K → w559729 M) (D : v999155 M N.card) : Prop where
  g : D.g = fun v => w004295 (v485831 p f (v272779 N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (v272779 N v)
  fib : ∀ s, D.v565840.v892529 (v749107 (v485831 p f s)) = (p : ℝ≥0) ^ f • w926984 p N y s

theorem w844463 (f : ℕ) {y : OnePoint K → w559729 M} (hy : ∀ v ∈ N, ∃ R, w327685 ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, w302273 p N f y D := by
  classical
  choose! R hR using hy
  let D : v999155 M N.card :=
    { g := fun v => w004295 (v485831 p f (v272779 N v))
      det := fun v => by simp [w554659]
      w560302 := fun v w hvw => w404921 fun h => hvw <| N.equivFin.symm.injective <|
        Subtype.val_injective (Function.LeftInverse.injective ((w143928.v254319 K p).w463702 f) h)
      z := fun v => (p : ℝ≥0) ^ f • y (v272779 N v)
      R := fun v => R (v272779 N v)
      int := fun v => hR _ (w651890 N v) }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← w385714]
  refine (w986345 (p := p) (N := N.image (v485831 p f))
    (z := fun v => (p : ℝ≥0) ^ f • y ((w143928.v254319 K p).up f v)) (s := v485831 p f s) D
    (fun v => v485831 p f (v272779 N v)) (fun w => ?_) (fun v => ?_) (fun v => ?_)).symm
  · aesop (add safe forward w505798, safe w651890)
  · exact (w068609 _ _).2 rfl
  · rw [w143928.w463702]

theorem w172938 (f : ℕ) (z : OnePoint K → w559729 M) : ∃ D, w302273 p N f (fun v => w501155 p f (z v)) D :=
  w844463 p N f fun v _ => ⟨_, w419663 p f (z v)⟩

theorem w102451 {y : ℕ → OnePoint K → w559729 M} {z : OnePoint K → w559729 M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => w926984 p N (y f) s) atTop (𝓝 (w926984 p N z s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => w228926 p N (y f) z s) ?_
  simpa using tendsto_finsetSum N fun v w573381 => (tendsto_iff_dist_tendsto_zero.1 (h v w573381))

theorem w673148 (z : OnePoint K → w559729 M) (s : OnePoint K) :
    Tendsto (fun f => w926984 p N (fun v => w501155 p f (z v)) s) atTop (𝓝 (w926984 p N z s)) :=
  w102451 p N (fun v _ => w293448 p (z v)) s

theorem w922036 {𝒟 : Set (v885827 M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : w919496.v510590 𝒟 ⊆ 𝒟)
    (fib : ∀ D : v999155 M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.v565840.v892529 q).step a ∈ 𝒟)
    {z : OnePoint K → w559729 M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (w926984 p N z s).step a ∈ 𝒟 := by
  refine (w560912.w521216 closed).mem_of_tendsto (w673148 p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := w172938 p N f z
  have hc := w306083 p f
  rw [← inv_smul_smul₀ hc (w926984 p N _ s), ← hD.fib, w560912.w927538 (inv_ne_zero hc)]
  refine fib D (fun v c => ?_) _ (w420380 _) _
  rw [hD.z, w560912.w927538 hc]
  exact w931825 p top bot (hz _ (w651890 N v)) f _
end w357961.w080701.w388037
