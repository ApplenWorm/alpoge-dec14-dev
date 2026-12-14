module

public import P.M14327
public import P.M08834
public import P.M64211

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w606336
open w758492 v767560
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
  {s : I → ℝ}
variable [∀ i, v767560 (X i)]

omit [∀ i, v767560 (X i)] in
theorem w191396 (x y : w857404 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰
      (𝓝 (dist (mk x) (mk y) ^ 2)) :=
  ((w844922 x y).pow 2).congr fun i => by rw [mul_pow, sq_abs]

theorem w838677 (x y : w857404 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : w857404 𝒰 X o s, ∀ i, z.val i = w281695 (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => w281695 (x.val i) (y.val i) t,
    w307674 x (D := dist (mk x) (mk y) + 1) ((w114725 x y).mono fun i hi => ?_)⟩,
    fun _ => rfl⟩
  rw [dist_comm, w525881 _ _ ht]
  calc |s i| * (t * dist (x.val i) (y.val i)) ≤ |s i| * dist (x.val i) (y.val i) := by
        gcongr; exact mul_le_of_le_one_left dist_nonneg ht.2
    _ ≤ _ := hi

theorem w055564 (x y z : w857404 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = w281695 (x.val i) (y.val i) t) (p : w758492 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 -
        t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ : ∃ w : w857404 𝒰 X o s, w758492.mk w = p := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (w191396 w z)
    ((((w191396 w x).const_mul (1 - t)).add ((w191396 w y).const_mul t)).sub
      ((w191396 x y).const_mul (t * (1 - t)))) fun i => ?_
  have w621878 := w773463 (x.val i) (y.val i) (w.val i) ht
  rw [← h i] at w621878
  have := mul_le_mul_of_nonneg_left w621878 (sq_nonneg (s i))
  linarith

theorem w557393 : v767560 (w758492 𝒰 X o s) := by
  refine { toCompleteSpace := w395673, w323410 := fun x y => ?_ }
  obtain ⟨x, rfl⟩ : ∃ x' : w857404 𝒰 X o s, w758492.mk x' = x := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ : ∃ y' : w857404 𝒰 X o s, w758492.mk y' = y := SeparationQuotient.surjective_mk y
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  obtain ⟨z, hz⟩ := w838677 x y ht
  refine ⟨mk z, fun p => ?_⟩
  have := w055564 x y z ht hz p
  linarith

end w357961.w606336
