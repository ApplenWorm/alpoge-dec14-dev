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
private theorem w028212 {β : σ} {T : Finset σ} (h : β ∉ T) :
    w344779 (insert β T) = Pi.single β 1 + w344779 T := by
  funext x
  by_cases e : x = β <;> simp [w344779, e, h]
namespace w704127
variable (d : w704127 ζ κ j E)

private theorem w219078 (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    w616670 ζ j E z (w344779 (insert β T)) 0 = (d.v663616 β (z β)).up ⊞₂ w616670 ζ j E z (w344779 T) 0 := by
  rw [w028212 h, ← d.w622778 z β, ← d.w657668, add_zero]
include d in
private theorem w957771 {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    w616670 ζ j E z (w344779 T) 0 = w616670 ζ j E z' (w344779 T) 0 := by
  induction T using Finset.induction_on with
  | empty =>
    rw [d.v062926 z, d.v062926 z'] <;> intro <;> simp [w344779]
  | @insert β T hβ ih =>
    rw [d.w219078 z hβ, d.w219078 z' hβ, h β (Finset.mem_insert_self β T),
      ih fun γ hγ => h γ (Finset.mem_insert_of_mem hγ)]
private theorem v959090 (β β' : σ) (h : β ≠ β') (w w') :
    (d.v663616 β w).w746031 (d.v663616 β' w').up ∧ (d.v663616 β w).w746031 (d.v663616 β' w').w807418 :=
  d.w928108 h w w'
variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, w891323 (d.v663616 β) D c)

private def w466361 (ξ : w560388.w846893.w300491 p σ (w646443 p)) : (v879065 W.M)ˣ :=
  w763363 d.v959090 (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem w688456 (ξ : w560388.w846893.w300491 p σ (w646443 p)) :
    (w466361 u ξ).1 = w836132 fun β => ((u β).U (ξ β)).1 := rfl
private theorem w538864 (ξ : w560388.w846893.w300491 p σ (w646443 p)) :
    (w466361 u ξ)⁻¹.1 = w836132 fun β => ((u β).U (ξ β))⁻¹.1 := rfl
private theorem w283598 : w466361 u 0 = 1 :=
  Units.ext (by simp [w688456, w891323.U_zero, w242503])
private theorem w192481 {f : σ → WittVector p (w646443 p) → v879065 W.M}
    {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → v879065 W.M}
    (hf : ∀ β ξ, Over (d.v663616 β) (f β ξ)) (w779923 : ∀ β, v897839 (d.v663616 β 0) D (f β) (co β)) :
    d.w281695.w264495 D fun ξ => w836132 fun β => f β (ξ β) := by
  intro k k'
  obtain ⟨co, hw, hF⟩ := w374477
    (fun β => (w779923 β).w312987 (k' β) (k β)) Finset.univ.toList
  refine ⟨co, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [hw I hI β, Finset.sum_map_toList]
    simp [Finset.univ_sum_single]
  have w628036 : ∀ β (i : ℤ), Over (d.v663616 β) ((d.v663616 β 0).v780494 p D i) := fun _ _ => Over.v688623 0 _
  have el := d.w281695.w001824 d.w697426.w562258 d.w697426.w131698 D
  rw [el, el,
    w016867 d.v959090 (fun β => w628036 β (k' β)) (fun β => hf β (ξ β)),
    w016867 d.v959090 (fun β => (w628036 β (k' β)).mul (hf β (ξ β))) (fun β => w628036 β (k β))]
  exact hF ξ
private theorem w515281 {S : W.M.Sub Unit} (h : ∀ β w, (d.v663616 β w).w911999 S)
    (ξ : w560388.w846893.w300491 p σ (w646443 p)) : Stab (w466361 u ξ).1 S :=
  w742442 (fun β => (u β).w809559 (ξ β) (h β)) _
private theorem w141693 (ξ : w560388.w846893.w300491 p σ (w646443 p)) {F : Set (σ → ℝ)}
    (hF : MeasurableSet F) : Commute (w466361 u ξ).1 (d.w281695.e (w340883 ⁻¹' F)) :=
  d.w281695.w509695 (w110173 hF) (w515281 u (fun β w => d.w544667 β w hF) ξ)
    (w515281 u (fun β w => d.w544667 β w hF.compl) ξ)
private theorem w555855 (ξ : w560388.w846893.w300491 p σ (w646443 p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).v945542 (w466361 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  have k : ∀ β' w, (d.v663616 β' w).w746031 (d.v598741 β).up := fun β' w =>
    d.w544277 0 β ▸ d.w043260 β' w 0 (s := 0) rfl
  rw [d.w697426.w361322]
  exact congrArg (·.step a) (w963078 (u := w466361 u ξ) (x := (d.v598741 β).up) fun a' =>
    w515281 u (fun β' w => k β' w a') ξ)
variable (hc : 0 ≤ c)
include hc

private theorem w557474 (ξ ε : w560388.w846893.w300491 p σ (w646443 p)) (β : σ) :
    w633124 ((w466361 u ε)⁻¹ * (w466361 u ξ)⁻¹ * w466361 u (ξ + ε)).1 (d.v663616 β 0).up (d.v663616 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have w628036 := fun β ξ => (u β).over ξ
  rw [Units.val_mul, Units.val_mul, w538864, w538864, w688456,
    w016867 d.v959090 (fun β => (w628036 β _).v308409) (fun β => (w628036 β _).v308409),
    w016867 d.v959090 (fun β => ((w628036 β _).v308409).mul (w628036 β _).v308409) (fun β => w628036 β _)]
  refine (w940374 (c := c / (p : ℝ) ^ D) (fun β' => ?_) Finset.univ.toList).mono (by simp)
  by_cases hb : β' = β
  · subst hb
    exact (w117696.1 ((u β').w692588 (ξ β') (ε β'))).1
  refine (w633124.w480367 fun a => ?_).mono (div_nonneg hc (by positivity))
  have s := ((u β').w006465 _ fun z => (d.v959090 β' β hb z 0).1 a).1
  exact ((s _).2.mul (s _).2).mul (s _).1
private theorem w511361 {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0)
    (off : ∀ β', β' ≠ β → z' β' = z β') (T : Finset σ) :
    w633124 ((u β).U (z' β)).1 (w616670 ζ j E z (w344779 T) 0) (w616670 ζ j E z' (w344779 T) 0)
      (c / (p : ℝ) ^ D) := by
  have fix := fun T (hT : β ∉ T) => w633124.w480367 fun a =>
    (u β).w809559 (z' β) fun w => d.w043260 β w z (s := w344779 T) (t := 0) (if_neg hT) a
  by_cases hT : β ∈ T
  · rw [← Finset.insert_erase hT, d.w219078 z (Finset.notMem_erase β T),
      d.w219078 z' (Finset.notMem_erase β T),
      w957771 d (T := T.erase β) fun γ hγ => off γ (Finset.ne_of_mem_erase hγ), h₀, Int.cast_zero]
    exact ((w117696.1 ((u β).pt (z' β))).1.box (fix _ (Finset.notMem_erase β T))).mono
      (add_zero _).le
  rw [← w957771 d fun γ hγ => (off γ fun e => hT (e ▸ hγ)).symm]
  exact (fix T hT).mono (div_nonneg hc (by positivity))
private theorem w596414 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    w633124 (l.map fun β => ((u β).U (z β)).1).prod (w616670 ζ j E 0 (w344779 T) 0)
      (w616670 ζ j E (fun β => if β ∈ l then z β else 0) (w344779 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil =>
    rw [show (fun β : σ => if β ∈ ([] : List σ) then z β else 0) = 0 by funext; simp]
    simpa using w633124.w480367 fun a => Stab.v122109 ((w616670 ζ j E 0 (w344779 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have := (w511361 u hc (z := fun γ => if γ ∈ l then z γ else 0)
      (z' := fun γ => if γ ∈ β :: l then z γ else 0) (if_neg hβ)
      (fun γ hγ => by simp [hγ]) T).mul (ih hl)
    simpa [add_one_mul, add_comm] using this
private theorem w649090 (z : σ → ℤ) (T : Finset σ) :
    w633124 (w466361 u (w560388.w846893.w664217 p (w646443 p) z)).1 (w616670 ζ j E 0 (w344779 T) 0)
      (w616670 ζ j E z (w344779 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have := w596414 u hc z T (Finset.nodup_toList Finset.univ)
  simp at this
  exact this
end w704127

theorem w704127.w717544 (d : w704127 ζ κ j E) (hp : p ≠ 2) :
    ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (w592318 d.w281695 D c) := by
  choose c hc using fun β => w811536 hp (d.b.X β) (d.b.w553964 β)
  obtain ⟨C, hC⟩ := Finite.exists_le fun β => ⌈c β⌉₊
  refine ⟨Fintype.card σ * C, ?_⟩
  filter_upwards [Filter.eventually_all.2 hc] with D hD
  let u β : w891323 (d.v663616 β) D C := (hD β).some.mono ((Nat.le_ceil _).trans (Nat.cast_le.2 (hC β)))
  exact ⟨{
    U := w704127.w466361 u
    zero := w704127.w283598 u
    poly := w704127.w192481 (fun β => (u β).over)
      fun β => (u β).w582376
    w608375 := w704127.w192481 (fun β ξ => ((u β).over ξ).v308409) fun β => (u β).w267827
    w214993 := fun ξ _ hF => w704127.w141693 u ξ hF
    w308294 := w704127.w555855 u
    w692588 := fun ξ ε β a => by
      rw [show d.w281695.C = d.C from rfl, d.w697426.w562258, d.w697426.w562258]
      exact (w704127.w557474 u C.cast_nonneg ξ ε β).mono (by rw [Nat.cast_mul, mul_div_assoc]) a
    pt := fun z T a => (w704127.w649090 u C.cast_nonneg z T).mono
      (by rw [Nat.cast_mul, mul_div_assoc]) a }⟩
end w357961.w560388.w779380
