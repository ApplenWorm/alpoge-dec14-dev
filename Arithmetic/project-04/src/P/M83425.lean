module

public import P.M16955
public import P.M17319
public import P.M64368
import P.M13836
import P.M50209

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052
open w903466 w357961.w080701
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → w131897 → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem w028212 {β : σ} {T : Finset σ} (h : β ∉ T) : w344779 (insert β T) = Pi.single β 1 + w344779 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [w344779, e, h]
  · simp [w344779, e]

namespace w704127
variable (d : w704127 ζ κ j E)

private theorem w219078 (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    w616670 ζ j E z (w344779 (insert β T)) 0 = (d.v663616 β (z β)).up ⊞₂ w616670 ζ j E z (w344779 T) 0 := by
  rw [← d.w622778, ← d.w657668, w028212 h, add_zero]

include d in
private theorem w957771 {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    w616670 ζ j E z (w344779 T) 0 = w616670 ζ j E z' (w344779 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.v062926 z fun _ => le_rfl).trans (d.v062926 z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [d.w219078 z hβ, d.w219078 z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem v959090 (β β' : σ) (h : β ≠ β') (w w') :
    (d.v663616 β w).w746031 (d.v663616 β' w').up ∧ (d.v663616 β w).w746031 (d.v663616 β' w').w807418 := d.w928108 h w w'

variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, w891323 (d.v663616 β) D c)

private def w466361 (ξ : w560388.w846893.w300491 p σ (w646443 p)) : (v879065 W.M)ˣ :=
  w763363 d.v959090 (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem w688456 (ξ : w560388.w846893.w300491 p σ (w646443 p)) : (w466361 u ξ).1 = w836132 fun β => ((u β).U (ξ β)).1 := rfl
private theorem w538864 (ξ : w560388.w846893.w300491 p σ (w646443 p)) : (w466361 u ξ)⁻¹.1 = w836132 fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem w283598 : w466361 u 0 = 1 := Units.ext (by simp only [w688456, Pi.zero_apply, w891323.U_zero]; exact w242503)

private theorem w192481 {f : σ → WittVector p (w646443 p) → v879065 W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → v879065 W.M}
    (hf : ∀ β ξ, Over (d.v663616 β) (f β ξ)) (w779923 : ∀ β, v897839 (d.v663616 β 0) D (f β) (co β)) :
    d.w281695.w264495 D fun ξ => w836132 fun β => f β (ξ β) := fun k k' => by
  have cell := d.w281695.w001824 d.w697426.w562258 d.w697426.w131698 D
  have pr : ∀ (k : σ → ℤ) β, Over (d.v663616 β) ((d.v663616 β 0).v780494 p D (k β)) := fun _ _ => .v688623 0 _
  obtain ⟨x, wt, val⟩ := w374477 (fun β => (w779923 β).w312987 (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, w016867 d.v959090 (pr k') fun β => hf β _,
      w016867 d.v959090 (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem w515281 {S : W.M.Sub Unit} (h : ∀ β w, (d.v663616 β w).w911999 S) (ξ : w560388.w846893.w300491 p σ (w646443 p)) :
    Stab (w466361 u ξ).1 S := w742442 (fun β => (u β).w809559 _ (h β)) _

private theorem w141693 (ξ : w560388.w846893.w300491 p σ (w646443 p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (w466361 u ξ).1 (d.w281695.e (w340883 ⁻¹' F)) :=
  d.w281695.w509695 (w110173 hF) (w515281 u (fun β w => d.w544667 β w hF) ξ)
    (w515281 u (fun β w => d.w544667 β w hF.compl) ξ)

private theorem w555855 (ξ : w560388.w846893.w300491 p σ (w646443 p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).v945542 (w466361 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.w697426.w361322, ← d.w544277 0]
  exact w481802 (w515281 u (fun β' w => d.w043260 β' w 0 rfl a) ξ) (w221558 _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem w557474 (ξ ε : w560388.w846893.w300491 p σ (w646443 p)) (β : σ) :
    w633124 ((w466361 u ε)⁻¹ * (w466361 u ξ)⁻¹ * w466361 u (ξ + ε)).1 (d.v663616 β 0).up (d.v663616 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : w560388.w846893.w300491 p σ (w646443 p)) β, Over (d.v663616 β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => ((u β).over _).v308409
  rw [Units.val_mul, Units.val_mul, w538864, w538864, w688456, w016867 d.v959090 (inv ε) (inv ξ),
    w016867 d.v959090 (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine w940374 (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (w117696.1 ((u β').w692588 (ξ β') (ε β'))).1
  · have w403448 := fun a w => (d.w928108 h w 0).1 a
    refine (w633124.w480367 fun a => ?_).mono (by positivity)
    exact (((u β').w881769 _ (w403448 a)).mul ((u β').w881769 _ (w403448 a))).mul ((u β').w809559 _ (w403448 a))

private theorem w511361 {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : w633124 ((u β).U (z' β)).1 (w616670 ζ j E z (w344779 T) 0) (w616670 ζ j E z' (w344779 T) 0) (c / (p : ℝ) ^ D) := by
  have w433116 : ∀ T : Finset σ, β ∉ T → w633124 ((u β).U (z' β)).1 (w616670 ζ j E z (w344779 T) 0) (w616670 ζ j E z' (w344779 T) 0) 0 :=
    fun T hT => by
    rw [d.w957771 (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .w480367 fun a => (u β).w809559 _ fun w => d.w043260 β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, d.w219078 z (T.notMem_erase β), d.w219078 z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (w117696.1 ((u β).pt (z' β))).1.box (w433116 _ (T.notMem_erase β))
  · exact (w433116 T hβ).mono (by positivity)

private theorem w596414 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    w633124 (l.map fun β => ((u β).U (z β)).1).prod (w616670 ζ j E 0 (w344779 T) 0)
      (w616670 ζ j E (fun β => if β ∈ l then z β else 0) (w344779 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using w633124.w480367 fun a => Stab.v122109 ((w616670 ζ j E 0 (w344779 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := w511361 u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem w649090 (z : σ → ℤ) (T : Finset σ) : w633124 (w466361 u (w560388.w846893.w664217 p (w646443 p) z)).1 (w616670 ζ j E 0 (w344779 T) 0)
    (w616670 ζ j E z (w344779 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := w596414 u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end w704127

theorem w704127.w717544 (d : w704127 ζ κ j E) (hp : p ≠ 2) : ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (w592318 d.w281695 D c) := by
  choose c hc using fun β => w811536 hp (d.b.X β) (d.b.w553964 β)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨Fintype.card σ * ⌈C⌉₊, (eventually_all.2 hc).mono fun D hD => ?_⟩
  let u : ∀ β, w891323 (d.v663616 β) D ⌈C⌉₊ := fun β => (hD β).some.mono ((hC ⟨β, rfl⟩).trans (Nat.le_ceil C))
  have const : ((Fintype.card σ * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * (⌈C⌉₊ / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := w466361 u
            zero := w283598 u
            poly := w192481 (fun β => (u β).over) fun β => (u β).w582376
            w608375 := w192481 (fun β ξ => ((u β).over ξ).v308409) fun β => (u β).w267827
            w214993 := fun ξ _ => w141693 u ξ
            w308294 := w555855 u
            w692588 := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ w649090 u (Nat.cast_nonneg _) z T a }⟩
  rw [const]
  exact (congrArg _ (d.w697426.w562258 β a)).trans_le
    ((w557474 u (Nat.cast_nonneg _) ξ ε β a).trans_eq (d.w697426.w562258 β _).symm)

end w357961.w560388.w779380
