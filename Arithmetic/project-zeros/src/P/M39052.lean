module
public import P.M88228

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961.w738040.v463352
open v747052 v747052.Sub w145762
universe u
variable {R : Type} [CommRing R] {N N' : w738040.{u} R} (e : N.v463352 N') {ι κ : Type} [Fintype ι] [Fintype κ]

def w003027 (A : N.tov747052.Sub ι) (A' : N'.tov747052.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem w028487 (φ : ℝ) : e.w003027 (N.w206993 φ ι) (N'.w206993 φ ι) :=
  ⟨w685977 φ, congrArg Subtype.val ((e.shift (-φ) ι _).trans (congrArg _ (e.o ι)))⟩

theorem w239380 : e.w003027 (N.o.pow ι) (N'.o.pow ι) := ⟨N.w217317 ι, congrArg Subtype.val (e.o ι)⟩

namespace w003027
variable {e} {A B : N.tov747052.Sub ι} {A' B' : N'.tov747052.Sub ι} {C : N.tov747052.Sub κ} {C' : N'.tov747052.Sub κ}

theorem v509008 (h : e.w003027 A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι _).2
theorem v633342 (h : e.w003027 A A') (h' : e.w003027 A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.w003027 A A') (hB : e.w003027 B B') : N'.rel A' B' = N.rel A B := by
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ := And.intro hA hB
  exact e.rel ι _ _
theorem w907786 (hA : e.w003027 A A') : N'.w907786 A' = N.w907786 A := by
  simp only [w738040.w907786, hA.rel (w239380 e), (w239380 e).rel hA]
theorem mono (hA : e.w003027 A A') (hB : e.w003027 B B') (h : A ≤ B) : A' ≤ B' := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact (e.e ι).monotone (show (⟨A, ha⟩ : N.L ι) ≤ ⟨B, hb⟩ from h)
theorem v479243 (hA : e.w003027 A A') (hB : e.w003027 B B') : e.w003027 (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact ⟨(N.L ι).sup_mem ha hb, congrArg Subtype.val ((e.e ι).map_sup ⟨A, ha⟩ ⟨B, hb⟩)⟩
theorem w088030 (t : Matrix κ ι R) (hA : e.w003027 A A') (hC : e.w003027 C C') :
    e.w003027 (A ⊓ C.v663963 t) (A' ⊓ C'.v663963 t) := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.w088030 t ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem w530411 (hA : e.w003027 A A') (hC : e.w003027 C C') : e.w003027 (A.w530411 C) (A'.w530411 C') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.w530411 ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem map {t : Matrix κ ι R} (ht : w446596 t) (hA : e.w003027 A A') : e.w003027 (A.map t) (A'.map t) := by
  classical
  obtain ⟨⟨ha, rfl⟩, ⟨s, hs⟩⟩ := And.intro hA (w524835.1 ht)
  exact ⟨_, e.map t ⟨A, ha⟩ ((N.map_mem' t s hs).1 A ha) ht⟩

theorem v732127 (t : Matrix κ ι R) (hA : e.w003027 A A') (hC : e.w003027 C C') :
    e.w003027 (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  have key : ∀ {M : v747052.{u} R} (X : M.Sub ι) (Y : M.Sub κ),
      (X.w530411 Y).map (Matrix.fromCols t 1) = X.map t ⊔ Y := fun X Y => by
    rw [w416296, v747052.Sub.v732127, v747052.Sub.v708928, v747052.Sub.v708928, Matrix.fromCols_mul_fromRows,
      Matrix.fromCols_mul_fromRows]
    simp
  simpa only [key] using map (w611291 t) (w530411 hA hC)

theorem w898605 (v : Matrix ι κ R) {U : κ → N.tov747052.Sub Unit} {U' : κ → N'.tov747052.Sub Unit}
    (hU : ∀ i, e.w003027 (U i) (U' i)) (hA : e.w003027 A A') : e.w003027 (v814383 v U ⊔ A) (v814383 v U' ⊔ A') := by
  classical
  have step : ∀ s : Finset κ, ∀ {B : N.tov747052.Sub ι} {B' : N'.tov747052.Sub ι}, e.w003027 B B' →
      e.w003027 (s.sup (fun i => v345744 (fun j => v j i) (U i)) ⊔ B)
        (s.sup (fun i => v345744 (fun j => v j i) (U' i)) ⊔ B') := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro B B' h; simpa using h
    | insert i s _ ih =>
      intro B B' h
      simp only [Finset.sup_insert, sup_assoc]
      exact v732127 _ (hU i) (ih h)
  exact step Finset.univ hA

theorem shift (s : ℝ) (hA : e.w003027 A A') :
    e.w003027 (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.v509008⟩).1 := by
  obtain ⟨ha, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι ⟨A, ha⟩)⟩

theorem eval {T : Type} {U : T → N.tov747052.Sub Unit} {U' : T → N'.tov747052.Sub Unit}
    (hU : ∀ a, e.w003027 (U a) (U' a)) (x : w801853 R T ι) : e.w003027 (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | w530411 x x' ih ih' => exact ih.w530411 ih'
  | map t ht x ih => exact ih.map ht
  | w636857 t x x' ih ih' => exact ih.w088030 t ih'
end w003027

theorem gen {T : Type} {U : T → N.tov747052.Sub Unit} {U' : T → N'.tov747052.Sub Unit}
    (hU : ∀ a, e.w003027 (U a) (U' a)) (h : N.v893965 U) : N'.v893965 U' := by
  refine ⟨fun a => (hU a).v509008, fun ι _ S hS ε hε => ?_⟩
  let A := (e.e ι).symm ⟨S, hS⟩
  have hA : e.w003027 A.1 S := ⟨A.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S, hS⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι A.1 A.2 ε hε
  exact ⟨x, by rwa [hA.rel (w003027.eval hU x), (w003027.eval hU x).rel hA]⟩

end w357961.w738040.v463352
