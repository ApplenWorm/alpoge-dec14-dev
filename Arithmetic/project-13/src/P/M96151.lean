module

public import P.M51352
public import P.M49428

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace w357961.w289466
universe u
open v747052 v747052.Sub

section w961244
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w289515 : M.rel (⊤ : M.tov747052.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.tov747052.Sub Unit) ⊥ := by
  rw [← w524404, w594939, w263093]

theorem w451549 : M.rel (⊤ : M.tov747052.Sub ι) ⊥ ≠ ∞ := by
  rw [w289515]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem w306537 (A B : M.tov747052.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top w451549 (v287395 _ le_top bot_le)

theorem w348017 (A B : ℕ → M.tov747052.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top w451549 (iSup_le fun _ => v287395 _ le_top bot_le)

abbrev v725453 (A : M.tov747052.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem w417550 (A B : M.tov747052.Sub ι) : v725453 A = (M.rel A B).toReal + v725453 (A ⊓ B) := by
  rw [v725453, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.w961613,
    ENNReal.toReal_add (w306537 _ _) (w306537 _ _)]

theorem w135498 {A B : M.tov747052.Sub ι} (h : B ≤ A) : v725453 A = (M.rel A B).toReal + v725453 B := by
  rw [w417550 A B, inf_eq_right.2 h]

theorem w957536 (A B : M.tov747052.Sub ι) : v725453 (A ⊔ B) + v725453 (A ⊓ B) = v725453 A + v725453 B := by
  rw [w135498 (le_sup_right : B ≤ A ⊔ B), w899563, w417550 A B, add_right_comm]

theorem w022092 : StrictMono (v725453 : M.tov747052.Sub ι → ℝ) := fun A B h => by
  rw [w135498 h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (w306537 _ _)

theorem w208930 (A : ℕ → M.tov747052.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => v725453 (A n)) atTop (𝓝 (v725453 B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (w348017 _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (v725453 B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (w135498 (M.strict (hB n)))

theorem w399575 (A : ℕ → M.tov747052.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => v725453 (A n)) atTop (𝓝 (v725453 B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (w348017 _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (v725453 B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (w135498 (M.strict (hB n))).symm

@[reducible] def w717968 : w919496 (M.tov747052.Sub ι) where
  val := v725453
  w391512 := w957536
  strict := w022092
  up A h _ := w208930 A h
  down A h _ := w399575 A h

theorem v482028 (s : Set (M.tov747052.Sub ι)) : ∃ B, IsLUB s B :=
  letI := w717968 (M := M) (ι := ι)
  w919496.w865955 s

theorem w701853 (s : Set (M.tov747052.Sub ι)) : ∃ B, IsGLB s B :=
  letI := w717968 (M := M) (ι := ι)
  w919496.w132016 s

theorem w393061 {A K : M.tov747052.Sub ι} {A' : M.tov747052.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    v725453 A = v725453 A' + v725453 (A ⊓ K) := by rw [w417550 A K, ← h]
end w961244

theorem w191203 {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.v345744 (fun k => t k i) (U i)).1 =
      ((Sub.v361912 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := w972515.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, v089462.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [w830422, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : v089970 M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [w830422, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (w972515.2 ⟨_, v089462.1 hx i, rfl⟩)

section w165642
variable {L L' : Type*} [w694147 L] [w694147 L'] (f : BoundedLatticeHom L L') (w573381 : ∀ a, val (f a) = val a)
include w573381

theorem w294888 {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (w919496.w088851 (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := w694147.w157497 (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← w573381 (s.sup _), map_finset_sup] at hs
  rw [w573381]
  exact hs.le.trans (add_le_add (w919496.w472769 (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem w250871 {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine w919496.w088851 (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := w694147.w962479 (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← w573381 (s.inf _), map_finset_inf] at hs
  rw [w573381]
  exact (w919496.w472769 (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end w165642

end w357961.w289466
