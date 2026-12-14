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

theorem w241341 (t : ℝ) (hS : S ∈ T.L ι) : T.w857491 t S = (T.shift (-t) ι ⟨S, hS⟩).1 := T.w056433 t ⟨S, hS⟩

theorem w366062 (t : ℝ) (hS : S ∈ T.L ι) : T.w857491 t S ∈ T.L ι := by
  rw [w241341 t hS]
  exact Subtype.prop _

theorem w039986 (s t : ℝ) (hS : S ∈ T.L ι) : T.w857491 (s + t) S = T.w857491 s (T.w857491 t S) := by
  rw [w241341 _ hS, w241341 t hS, T.w056433, neg_add, T.shift_add]

theorem w084305 (hS : S ∈ T.L ι) : T.w857491 0 S = S := by
  have h : T.shift 0 ι ⟨S, hS⟩ = ⟨S, hS⟩ := (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
  rw [w241341 _ hS, neg_zero, h]

theorem w282671 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') : T.w857491 t S ≤ T.w857491 t S' := by
  rw [w241341 t hS, w241341 t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)

theorem w677479 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel (T.w857491 t S) (T.w857491 t S') = T.rel S S' := by
  rw [w241341 t hS, w241341 t hS', T.w067730]

theorem w595153 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.w857491 t (S.map g ⊔ B) = (T.w857491 t S).map g ⊔ T.w857491 t B := by
  rw [w241341 t (T.w429455 g S hS B hB), w241341 t hS, w241341 t hB]
  exact T.w939556 (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem w043934 (φ : ℝ) : T.w857491 φ (T.o.pow ι) ∈ T.L ι := w366062 φ (T.w217317 ι)

theorem w025931 (t φ : ℝ) : T.w857491 t (T.w857491 (φ - t) (T.o.pow ι)) = T.w857491 φ (T.o.pow ι) := by
  rw [← w039986 _ _ (T.w217317 ι), add_sub_cancel]

theorem w489676 {φ φ' : ℝ} (h : φ ≤ φ') : T.w857491 φ' (T.o.pow ι) ≤ T.w857491 φ (T.o.pow ι) := by
  rw [← w025931 (φ' - φ) φ', sub_sub_cancel]
  exact T.w181628 _ (sub_nonneg.2 h) _ (T.w455080 ι (w043934 φ))

theorem w889283 (φ : ℝ) (g : Matrix κ ι ℤ) : (T.w857491 φ (T.o.pow ι)).map g ≤ T.w857491 φ (T.o.pow κ) := by
  have h := w595153 φ g (T.w217317 ι) (T.w217317 κ)
  rw [sup_eq_right.2 (v747052.Sub.w458927 g T.o)] at h
  exact le_sup_left.trans h.ge

theorem w365692 (φ : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ S ∈ T.L ι := T.w830435 φ S hS

theorem w460724 (φ : ℝ) (S : T.Sub ι) : S ≤ T.w247121 φ S := le_sup_left

theorem w548318 (φ : ℝ) (S : T.Sub ι) : T.w857491 φ (T.o.pow ι) ≤ T.w247121 φ S := le_sup_right

theorem w064558 (φ : ℝ) (h : S ≤ S') : T.w247121 φ S ≤ T.w247121 φ S' := sup_le_sup_right h _

theorem w523943 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.w247121 φ' S ≤ T.w247121 φ S := sup_le_sup_left (w489676 h) _

theorem w308557 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.w247121 φ (T.w247121 φ' S) = T.w247121 φ S := by
  rw [w247121, w247121, w247121, sup_assoc, sup_eq_right.2 (w489676 h)]

theorem w190981 (t φ : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ (T.w857491 t S) = T.w857491 t (T.w247121 (φ - t) S) := T.w774946 t φ S hS

theorem w351920 (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.w247121 φ (S.map g) = (T.w247121 φ S).map g ⊔ T.w857491 φ (T.o.pow κ) := by
  rw [w247121, w247121, v747052.Sub.v732127, sup_assoc, sup_eq_right.2 (w889283 φ g)]

theorem w565875 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.w247121 n S) (T.w247121 n S') := by
  rw [T.w317171 S hS S' hS']
  refine iSup_congr fun n => ?_
  rw [← T.tow924590.w899563 (T.w247121 n S), w247121, w247121, ← sup_sup_distrib_right]

theorem w785846 (S S' : T.Sub ι) : Monotone fun φ : ℝ => T.rel (T.w247121 φ S) (T.w247121 φ S') := fun φ φ' h => by
  have := T.tow924590.w650781 (T.w247121 φ' S) (T.w247121 φ' S') (T.w857491 φ (T.o.pow ι))
  change T.rel (T.w247121 φ (T.w247121 φ' S)) (T.w247121 φ (T.w247121 φ' S')) ≤ _ at this
  rwa [w308557 h, w308557 h] at this

theorem w733473 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.w247121 n S') : S ≤ S' := by
  refine T.strict ?_
  rw [w565875 hS hS', ENNReal.iSup_eq_zero]
  exact fun n => T.w644840 (sup_le (h n) (w548318 _ _))

theorem w005440 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.w247121 φ S = T.w247121 φ S') : S = S' :=
  le_antisymm (w733473 hS hS' fun n => (w460724 _ S).trans (h n).le)
    (w733473 hS' hS fun n => (w460724 _ S').trans (h n).ge)

end w357961.w766543
