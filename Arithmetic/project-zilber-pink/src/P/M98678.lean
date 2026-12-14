module
public import P.M94478
public import P.M81629
public import P.M77897

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w904492
open w903466
variable {K : Type} [Field K] {M : w322504.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem w373110 (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ v747052.w542747 A B (v163401 A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 :=
  ((w242266 A B h).choose_spec Unit S x).trans (by rw [w778425, w778425])
theorem w666671 (S : M.Sub Unit) : v163401 A B h Unit (S ⊓ A) = v163401 A B h Unit S :=
  w961244.v503235 (v747052.Sub.ext fun x => ((w373110 A B h _ x).trans
    (by rw [inf_assoc, inf_idem])).trans (w373110 A B h S x).symm)
theorem w572368 : v163401 A B h Unit ⊤ = ⊤ := by rw [w007417]; exact w322504.w706484 h Unit
theorem w743861 : v163401 A B h Unit ⊥ = ⊥ := by rw [w007417]; exact w322504.w441530 h Unit
theorem w373331 (x : M.F) (a : ℝ) : (w346158 A B h x).step a = v163401 A B h Unit (x.step a) := w023178.w120855 _ a
theorem w429877 {x : M.F} {R : ℝ} (hx : x.v804745 R) : (w346158 A B h x).v804745 R :=
  ⟨fun a ha => by rw [w373331, hx.low a ha, w572368],
    fun a ha => by rw [w373331, hx.high a ha, w743861]⟩
end Res

section Chain
variable (C : M.w392143)

theorem w205093 (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ v747052.w542747 _ _ (C.w911254 Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 :=
  ((C.w473766 Unit).choose_spec.2.2 S x).trans (by simp only [v747052.Sub.w972527])
def v738735 (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem w958367 {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    v089970 M.W (v738735 K j) y q = if q.2 = j then y () else 0 := by
  by_cases hq : q.2 = j <;> simp [w830422, v738735, hq]
theorem w809705 : ∃ ρ : ∀ j : Fin C.n, v785806 (v728589 (C.c j.castSucc) ⊥ bot_le) C.w779923, ∀ S H,
    C.w911254 Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (v163401 (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (v738735 K j) ≤ v747052.Sub.v361912 fun j => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩; refine v747052.Sub.v089462.2 fun j' => ?_
    by_cases hj : j' = j
    · subst hj; simpa [w958367] using hy
    · simp only [w958367, hj, ↓reduceIte]; exact Submodule.zero_mem _
  have hB : ∀ j : Fin C.n, (⊥ : M.Sub Unit).map (v738735 K j) ≤ v747052.Sub.v361912 fun j => C.c j.succ := by
    rintro j _ ⟨y, hy, rfl⟩; obtain rfl : y = 0 := (Submodule.mem_bot K).1 hy
    rw [map_zero]; exact Submodule.zero_mem _
  choose ρ hρ using fun j => w252271 bot_le C.w249132 (v738735 K j) (hA j) (hB j)
  refine ⟨ρ, fun S H => ⟨fun w126156 j => le_trans (w253545.1 fun x hx => ?_) w126156, fun hH => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := (hρ j _ x).1 hx
    have hy' := sup_bot_eq (S ⊓ _) ▸ (w373110 _ _ _ S y).1 hy
    refine (w205093 C S x).2 fun j' => ?_
    have hd := v747052.Sub.v089462.1 hxy j'
    by_cases hj : j' = j
    · subst hj
      have e : (fun i => x (i, (), j')) = (fun i => y (i, ())) + fun i =>
          ((fun k => x ((), k)) - v089970 M.W (v738735 K j') fun k => y ((), k)) (i, j') := by
        funext i; simp [w958367]
      exact e ▸ Submodule.add_mem_sup hy' hd
    · exact Submodule.mem_sup_right (by simpa [w958367, hj] using hd)
  · refine w253545.1 fun x hx => ?_
    choose a ha b hb e using fun j => Submodule.mem_sup.1 ((w205093 C S x).1 hx j)
    have w189907 : ∀ j, (fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0) ∈
        v747052.w542747 _ _ H.1 := by
      intro j; refine w253545.2 (hH j) ((hρ j _ _).2 ⟨fun p => a j p.1,
        (w373110 _ _ _ S _).2 (Submodule.mem_sup_left (ha j)), v747052.Sub.v089462.2 fun j' => ?_⟩)
      by_cases hj : j' = j
      · subst hj
        convert hb j' using 1
        funext i; simp only [w958367, Pi.sub_apply, ↓reduceIte]
        rw [← congrFun (e j') i, Pi.add_apply]; abel
      · simp only [w958367, hj, ↓reduceIte, Pi.sub_apply, sub_zero]; exact Submodule.zero_mem _
    have hsum : x = ∑ j, fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0 := by
      funext q; simp [Finset.sum_apply]
    exact hsum ▸ Submodule.sum_mem _ fun j _ => w189907 j
end Chain

end w357961.w904492
