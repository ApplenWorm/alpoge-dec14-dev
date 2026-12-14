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
    x ∈ v747052.w542747 A B (v163401 A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 := by
  have := (w242266 A B h).choose_spec Unit S x
  rwa [w778425, w778425] at this
theorem w666671 (S : M.Sub Unit) : v163401 A B h Unit (S ⊓ A) = v163401 A B h Unit S := by
  refine le_antisymm ((v163401 A B h Unit).mono inf_le_left) (w253545.1 fun x hx => ?_)
  rwa [w373110, inf_assoc, inf_idem, ← w373110 A B h]
theorem w572368 : v163401 A B h Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := w318696 A B h Unit ⊤
  exact top_unique (hS ▸ (v163401 A B h Unit).mono le_top)
theorem w743861 : v163401 A B h Unit ⊥ = ⊥ :=
  w694147.w974805 (by rw [w322504.w230914, w785871, bot_inf_eq, bot_inf_eq, sub_self])
theorem w373331 (x : M.F) (a : ℝ) : (w346158 A B h x).step a = v163401 A B h Unit (x.step a) := rfl
theorem w429877 {x : M.F} {R : ℝ} (hx : x.v804745 R) : (w346158 A B h x).v804745 R :=
  ⟨fun a ha => by rw [w373331, hx.low a ha, w572368], fun a ha => by rw [w373331, hx.high a ha, w743861]⟩

end Res

section Chain
variable (C : M.w392143)

theorem w205093 (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ v747052.w542747 _ _ (C.w911254 Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 := by
  refine ((C.w473766 Unit).choose_spec.2.2 S x).trans ?_
  simp only [v747052.Sub.w972527]

def v738735 (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem w958367 {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    v089970 M.W (v738735 K j) y q = if q.2 = j then y () else 0 := by
  simp [w830422, v738735, ite_smul]

theorem w809705 : ∃ ρ : ∀ j : Fin C.n, v785806 (v728589 (C.c j.castSucc) ⊥ bot_le) C.w779923, ∀ S H,
    C.w911254 Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (v163401 (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (v738735 K j) ≤ v747052.Sub.v361912 fun j : Fin C.n => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩
    refine v747052.Sub.v089462.2 fun k => ?_
    simp only [w958367]
    split_ifs with hk
    exacts [hk ▸ hy, Submodule.zero_mem _]
  choose ρ hρ using fun j => w252271 bot_le C.w249132 (v738735 K j) (hA j) (by simp)
  refine ⟨ρ, fun S H => ⟨fun h j => le_trans (w253545.1 fun x hx => ?_) h,
    fun h => w253545.1 fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (hρ j _ x).1 hx
    rw [w373110, sup_bot_eq] at hy
    refine (w205093 C S x).2 fun k => Submodule.mem_sup.2
      ⟨fun _ => v089970 M.W (v738735 K j) (fun u => y ((), u)) ((), k), ?_, _, v747052.Sub.v089462.1 hx k, ?_⟩
    · simp only [w958367]
      split_ifs with hk
      exacts [hk ▸ hy, Submodule.zero_mem _]
    · funext i
      simp
  · choose a ha b hb e using fun j => Submodule.mem_sup.1 ((w205093 C S x).1 hx j)
    have sum : x = ∑ j, fun q => v089970 M.W (v738735 K j) (a j + b j) q.2 := by
      funext q
      simp [w958367, e]
    rw [sum]
    refine Submodule.sum_mem _ fun j _ => w253545.2 (h j) ((hρ j _ _).2
      ⟨fun q => a j q.1, (w373110 _ ⊥ bot_le S _).2 (Submodule.mem_sup_left (ha j)), ?_⟩)
    refine v747052.Sub.v089462.2 fun k => ?_
    simp only [Pi.sub_apply, w958367]
    split_ifs with hk
    · simpa [hk] using hb j
    · rw [sub_self]
      exact Submodule.zero_mem _
end Chain

end w357961.w904492
