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

theorem w289515 :
    M.rel (⊤ : M.tov747052.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.tov747052.Sub Unit) ⊥ := by
  simpa using w524404 M.tow924590 ι (⊤ : M.tov747052.Sub Unit) ⊥

theorem w451549 : M.rel (⊤ : M.tov747052.Sub ι) ⊥ ≠ ∞ :=
  w289515 (M := M) (ι := ι) ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem w306537 (A B : M.tov747052.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top w451549 (v287395 M.tow924590 le_top bot_le)

theorem w348017 (A B : ℕ → M.tov747052.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top w451549 (iSup_le fun _ => v287395 M.tow924590 le_top bot_le)

abbrev v725453 (A : M.tov747052.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem w417550 (A B : M.tov747052.Sub ι) : v725453 A = (M.rel A B).toReal + v725453 (A ⊓ B) := by
  unfold v725453
  rw [M.rel_add (B := A ⊓ B) bot_le inf_le_left, M.w961613,
    ENNReal.toReal_add (w306537 _ _) (w306537 _ _)]

theorem w135498 {A B : M.tov747052.Sub ι} (h : B ≤ A) : v725453 A = (M.rel A B).toReal + v725453 B := by
  rw [w417550 A B, inf_eq_right.2 h]

theorem w957536 (A B : M.tov747052.Sub ι) : v725453 (A ⊔ B) + v725453 (A ⊓ B) = v725453 A + v725453 B := by
  rw [w135498 (le_sup_right : B ≤ A ⊔ B), w899563 M.tow924590 A B, w417550 A B]
  ring

theorem w022092 : StrictMono (v725453 : M.tov747052.Sub ι → ℝ) := fun A B hAB => by
  rw [w135498 hAB.le]
  linarith [ENNReal.toReal_pos (fun h => hAB.not_ge (M.strict h)) (w306537 B A)]

theorem w208930 (A : ℕ → M.tov747052.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => v725453 (A n)) atTop (𝓝 (v725453 B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.up A h (w348017 A fun _ => A 0)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => eq_sub_of_add_eq' (w135498 (M.strict (hB n))).symm]
  simpa using tendsto_const_nhds.sub ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT)

theorem w399575 (A : ℕ → M.tov747052.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => v725453 (A n)) atTop (𝓝 (v725453 B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.down A h (w348017 (fun _ => A 0) A)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => w135498 (M.strict (hB n))]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT).add tendsto_const_nhds

@[reducible] def w717968 : w919496 (M.tov747052.Sub ι) where
  val := v725453
  w391512 := w957536
  strict := w022092
  up A h _ := w208930 A h
  down A h _ := w399575 A h

theorem v482028 (s : Set (M.tov747052.Sub ι)) : ∃ B, IsLUB s B :=
  @w919496.w865955 _ _ (w717968 (M := M) (ι := ι)) _ s

theorem w701853 (s : Set (M.tov747052.Sub ι)) : ∃ B, IsGLB s B :=
  @w919496.w132016 _ _ (w717968 (M := M) (ι := ι)) _ s

theorem w393061 {A K : M.tov747052.Sub ι} {A' : M.tov747052.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    v725453 A = v725453 A' + v725453 (A ⊓ K) := by
  simpa only [v725453, h] using w417550 A K
end w961244

theorem w191203 {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (U : ι → M.Sub Unit) : ⨆ i, (Sub.v345744 (fun k => t k i) (U i)).1 =
      ((Sub.v361912 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i x hx => ?_) fun y hy => ?_
  · obtain ⟨w, hw, rfl⟩ := Sub.w972515.1 hx
    refine Sub.v501117.2 ⟨fun p => if p.2 = i then w else 0, Sub.v089462.2 fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp_all [← Pi.zero_def]
    · ext k
      simp [w830422, Fintype.sum_prod_type]
  · obtain ⟨x, hx, rfl⟩ := Sub.v501117.1 hy
    convert Submodule.sum_mem _ (t := .univ) fun i _ =>
      Submodule.mem_iSup_of_mem i (Sub.w972515.2 ⟨x ((), i), Sub.v089462.1 hx i, rfl⟩) using 1
    ext k
    simp [w830422, Fintype.sum_prod_type]

section w165642
variable {L L' : Type*} [w694147 L] [w694147 L'] (f : BoundedLatticeHom L L')
  (w573381 : ∀ a, val (f a) = val a)
include w573381

theorem w294888 {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨆ j, a j) = ⨆ j, f (a j) by
    rw [← iSup_plift_down a, ← iSup_plift_down fun j => f (a j)]; 
    
    exact this _
  intro J a
  refine (w919496.w088851 (OrderHomClass.mono f).le_map_iSup ?_).symm
  rw [w573381]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := w694147.w157497 a hε
  have := w919496.w472769 ((map_finset_sup f s a).trans_le
    (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j))
  linarith [w573381 (s.sup a)]

theorem w250871 {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨅ j, a j) = ⨅ j, f (a j) by
    rw [← iInf_plift_down a, ← iInf_plift_down fun j => f (a j)]; exact this _
  intro J a
  refine w919496.w088851 (OrderHomClass.mono f).map_iInf_le ?_
  rw [w573381]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := w694147.w962479 a hε
  have := w919496.w472769 ((Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j).trans_eq
    (map_finset_inf f s a).symm)
  linarith [w573381 (s.inf a)]
end w165642

end w357961.w289466
