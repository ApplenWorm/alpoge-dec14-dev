module

public import P.M52314
public import P.M19577

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w766543
open v556251
variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

private theorem w731731 (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])

theorem w241341 (t : ℝ) (hS : S ∈ T.L ι) : T.w857491 t S = (T.shift (-t) ι ⟨S, hS⟩).1 :=
  T.w056433 t ⟨S, hS⟩
theorem w366062 (t : ℝ) (hS : S ∈ T.L ι) : T.w857491 t S ∈ T.L ι :=
  w241341 t hS ▸ (T.shift (-t) ι ⟨S, hS⟩).2
theorem w039986 (s t : ℝ) (hS : S ∈ T.L ι) : T.w857491 (s + t) S = T.w857491 s (T.w857491 t S) := by
  rw [w241341 _ hS, w241341 s (w366062 t hS), neg_add, T.shift_add]
  congr 2; exact Subtype.ext (w241341 t hS).symm
theorem w084305 (hS : S ∈ T.L ι) : T.w857491 0 S = S := by
  rw [w241341 0 hS, neg_zero]; exact congrArg Subtype.val (w731731 ⟨S, hS⟩)
theorem w282671 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') :
    T.w857491 t S ≤ T.w857491 t S' := by
  rw [w241341 t hS, w241341 t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)
theorem w677479 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.rel (T.w857491 t S) (T.w857491 t S') = T.rel S S' := by
  rw [w241341 t hS, w241341 t hS']; exact T.w067730 _ _ _ _
theorem w595153 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.w857491 t (S.map g ⊔ B) = (T.w857491 t S).map g ⊔ T.w857491 t B := by
  rw [w241341 t (T.w429455 g S hS B hB), w241341 t hS, w241341 t hB]
  exact T.w939556 (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem w043934 (φ : ℝ) : T.w857491 φ (T.o.pow ι) ∈ T.L ι :=
  w366062 φ (T.w217317 ι)
theorem w025931 (t φ : ℝ) : T.w857491 t (T.w857491 (φ - t) (T.o.pow ι)) = T.w857491 φ (T.o.pow ι) := by
  rw [← w039986 _ _ (T.w217317 ι), add_sub_cancel]
theorem w489676 {φ φ' : ℝ} (h : φ ≤ φ') : T.w857491 φ' (T.o.pow ι) ≤ T.w857491 φ (T.o.pow ι) := by
  rw [← w025931 φ φ']
  exact w282671 φ (w043934 _) (T.w217317 ι) (T.w181628 _ (sub_nonneg.2 h) _ (T.w455080 ι (T.w217317 ι)))
theorem w889283 (φ : ℝ) (g : Matrix κ ι ℤ) :
    (T.w857491 φ (T.o.pow ι)).map g ≤ T.w857491 φ (T.o.pow κ) := by
  simpa [sup_eq_right.2 (v747052.Sub.w458927 g T.o)] using
    (w595153 φ g (T.w217317 ι) (T.w217317 κ)).ge

theorem w365692 (φ : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ S ∈ T.L ι :=
  T.w830435 φ S hS
theorem w460724 (φ : ℝ) (S : T.Sub ι) : S ≤ T.w247121 φ S :=
  le_sup_left
theorem w548318 (φ : ℝ) (S : T.Sub ι) : T.w857491 φ (T.o.pow ι) ≤ T.w247121 φ S :=
  le_sup_right
theorem w064558 (φ : ℝ) (h : S ≤ S') : T.w247121 φ S ≤ T.w247121 φ S' :=
  sup_le_sup_right h _
theorem w523943 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.w247121 φ' S ≤ T.w247121 φ S :=
  sup_le_sup_left (w489676 h) S
theorem w308557 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.w247121 φ (T.w247121 φ' S) = T.w247121 φ S := by
  simp only [v556251.w247121, sup_assoc, sup_eq_right.2 (w489676 h)]
theorem w190981 (t φ : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ (T.w857491 t S) = T.w857491 t (T.w247121 (φ - t) S) :=
  T.w774946 t φ S hS
theorem w351920 (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.w247121 φ (S.map g) = (T.w247121 φ S).map g ⊔ T.w857491 φ (T.o.pow κ) := by
  simp only [v556251.w247121, v747052.Sub.v732127, sup_assoc, sup_eq_right.2 (w889283 φ g)]
theorem w565875 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.w247121 n S) (T.w247121 n S') := by
  rw [T.w317171 S hS S' hS']
  exact iSup_congr fun n => by
    rw [v556251.w247121, v556251.w247121, ← T.w899563 (S ⊔ _), sup_sup_sup_comm, sup_idem]
theorem w785846 (S S' : T.Sub ι) :
    Monotone fun φ : ℝ => T.rel (T.w247121 φ S) (T.w247121 φ S') := fun φ φ' h => by
  dsimp only; rw [← w308557 h S, ← w308557 h S']; exact T.w650781 _ _ _
theorem w733473 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.w247121 n S') : S ≤ S' :=
  T.strict <| (w565875 hS hS').trans <|
    ENNReal.iSup_eq_zero.2 fun n => T.w644840 (sup_le (h n) (w548318 _ _))
theorem w005440 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.w247121 φ S = T.w247121 φ S') :
    S = S' :=
  le_antisymm (w733473 hS hS' fun n => h n ▸ w460724 _ _)
    (w733473 hS' hS fun n => h n ▸ w460724 _ _)
end w357961.w766543
