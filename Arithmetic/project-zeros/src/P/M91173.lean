module
public import P.M85083

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem w333890 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type} [DecidableEq κ]
    (p : κ → Submodule R W) (g : κ → W) (h : ∀ i, g i ∈ p i) (s : Finset κ) : ∑ i ∈ s, g i ∈ s.sup p := by
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sup_insert]
  exact Submodule.add_mem_sup (h i) ih

def w045465 (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) : Matrix κ Unit R :=
  Matrix.of fun k _ => if k = i then 1 else 0

theorem w695277 {R : Type} [CommRing R] {M : v747052.{0} R} {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : M.Sub κ) :
    A ≤ Finset.univ.sup fun i : κ => (A.map (w996693 R fun _ : Unit => i)).map (w045465 R i) := by
  rw [v747052.Sub.v186788, v747052.Sub.w797022]
  intro x hx
  have hx' : x = ∑ i, v089970 M.W (w045465 R i) (v089970 M.W (w996693 R fun _ : Unit => i) x) := by
    funext k
    simp [v089970, w045465, w491894, Finset.sum_apply, ite_smul, w996693]
  rw [hx']
  refine w333890 _ _ (fun i => ?_) _
  simp only [v747052.Sub.v279948]
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)

namespace w823327
variable {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} (w382319 : w823327 T ω f)

theorem w272203 {κ : Type} [Fintype κ] {ι : Type} [DecidableEq ι] (s : Finset ι)
    (A : ι → w382319.Q.tov747052.Sub κ) : w382319.J κ (s.sup A) = s.sup fun i => w382319.J κ (A i) := by
  refine Finset.induction_on s (by simp [w382319.w002269]) ?_
  intro i s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, w382319.w013170, ih]

def w619113 (B : w490216 T ω f) : w382319.Q.tov747052.Sub Unit := w382319.w958161 (B.u Unit)

theorem w138101 (B : w490216 T ω f) : w382319.J Unit (w382319.w619113 B) = B.u Unit :=
  w382319.w112363 (B.w050415 Unit)

theorem w568007 (B : w490216 T ω f) (κ : Type) [Fintype κ] :
    w382319.J κ ((w382319.w619113 B).pow κ) = B.u κ := by
  classical
  apply le_antisymm
  · calc w382319.J κ ((w382319.w619113 B).pow κ) ≤ w382319.J κ (Finset.univ.sup fun i : κ =>
          (((w382319.w619113 B).pow κ).map (w996693 ℤ fun _ : Unit => i)).map (w045465 ℤ i)) :=
          (w382319.J κ).monotone (w695277 _)
      _ ≤ B.u κ := by
        rw [w382319.w272203]
        refine Finset.sup_le fun i _ => ?_
        rw [w382319.w551462]
        have h1 : w382319.J Unit (((w382319.w619113 B).pow κ).map (w996693 ℤ fun _ : Unit => i)) ≤ B.u Unit := by
          rw [← w382319.w138101 B]
          refine (w382319.J Unit).monotone ?_
          rw [v747052.Sub.w122697, v747052.Sub.v795506]
          exact Finset.inf_le (Finset.mem_univ i)
        exact (v747052.Sub.v146988 _ h1 : w796711 T ω _ _ ≤ w796711 T ω _ _).trans (B.op _)
  · have hX := w382319.w112363 (B.w050415 κ)
    rw [← hX]
    refine (w382319.J κ).monotone ?_
    rw [v747052.Sub.v795506]
    refine Finset.le_inf fun i _ => ?_
    rw [← v747052.Sub.w122697, ← (w382319.J Unit).le_iff_le, w382319.w551462, hX, w382319.w138101]
    exact B.op _

end w823327

end w883580.Field
