module

public import P.M16955
public import P.M29448
public import P.M41727

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052
open w903466 w357961.w080701
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}

private def w735230 (n : ℕ) : w036615 n → w560388.w846893.v973332 (w560388.w846893.w949607 n)
  | none => w560388.w846893.w370381 n
  | some q => w560388.w846893.w543558 q

private theorem w624061 (β : w036615 n) : (w735230 n β).1 = (β.v153197, β.v879376) := by cases β <;> rfl

private theorem w220221 (n : ℕ) : Function.Bijective (w735230 n) := by
  constructor
  · intro β β' h
    have h' : (β.v153197, β.v879376) = (β'.v153197, β'.v879376) := by rw [← w624061, ← w624061, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [w560388.w846893.w949607] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [w560388.w846893.w949607, hl] using hj⟩), rfl⟩

theorem w938821 (n : ℕ) : ∃ e : w560388.w846893.v973332 (w560388.w846893.w949607 n) ≃ w036615 n, ∀ β, (e β).v153197 = β.1.1 ∧ (e β).v879376 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (w220221 n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (w220221 n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, w624061]
  exact ⟨rfl, rfl⟩
def v048702 (n : ℕ) : w560388.w846893.v973332 (w560388.w846893.w949607 n) ≃ w036615 n := (w938821 n).choose
theorem w039007 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) : (v048702 n β).v153197 = β.1.1 := ((w938821 n).choose_spec β).1
theorem w634893 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) : (v048702 n β).v879376 = β.1.2 := ((w938821 n).choose_spec β).2
def w040559 (E : w536022 n → w131897 → ZMod (p ^ n)) : w560388.w846893.v973332 (w560388.w846893.w949607 n) × Bool → w131897 → ZMod (p ^ n) :=
  fun q => E (v048702 n q.1, q.2)
private def w230571 (n : ℕ) : w560388.w846893.v973332 (w560388.w846893.w949607 n) × Bool ≃ w536022 n := (v048702 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem w320273 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → w131897 → ZMod (p ^ n)} (h : w369767 fun ω α => E α ω) : w369767 fun ω α => E (i α) ω :=
  h.comp (w546029 (i.symm.arrowCongr (Equiv.refl _)))
theorem w820936 {E : w536022 n → w131897 → ZMod (p ^ n)} (h : w369767 fun ω α => E α ω) : w369767 fun ω α => w040559 E α ω :=
  w320273 (w230571 n) h
theorem w039972 (hn : 0 < n) (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) : w957165 _ β < n := by
  refine β.2.trans_le ?_
  unfold w560388.w846893.w949607
  split_ifs
  exacts [hn, le_rfl]
theorem w926859 (hn : 0 < n) (l : Fin 7) : ∃ β : w560388.w846893.v973332 (w560388.w846893.w949607 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold w560388.w846893.w949607
  split_ifs
  exacts [one_pos, hn]
theorem w236209 (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (v834982 (w560388.w846893.w949607 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := w926859 hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem w831099 (T : Finset (Fin 7)) : o097893 n T = (v834982 (w560388.w846893.w949607 n) T).card :=
  (Finset.card_equiv (v048702 n) fun β => by simp [v834982, w039007]).symm

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [w694147 L] (C : w420018 Ω L) {F : B → Set Ω}

private theorem w706693 (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.w600719
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.w391559 _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

private theorem w858378 (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.w476128
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.w816944 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

private theorem w551690 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, w706693 C hF]
  simp

private theorem w081182 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, w858378 C hF]
  simp
end Finite

section w738162
variable (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) (ω : v080436 (w560388.w846893.v973332 (w560388.w846893.w949607 n)))

private theorem w882749 : (Pi.single (v048702 n β) 1 : w036615 n → ℝ≥0) ∘ v048702 n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]

private theorem w510021 : v957874 (Pi.single β 1) (Pi.single β 1) ω = w340883 ω β := by
  simp [v957874, w340883, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

private theorem w070249 : v957874 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [v957874, Pi.single_apply, apply_ite NNReal.toReal]

private theorem w994687 : v957874 0 1 ω = ∑ β, (ω β).2 := by
  simp [v957874]
end w738162

variable {E : w536022 n → w131897 → ZMod (p ^ n)} (d : w704127 ζ κ (w957165 (w560388.w846893.w949607 n)) (w040559 E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem w577645 (y : w300491 (ZMod (p ^ n))) (E : w536022 n → w131897 → ZMod (p ^ n)) :
    v099498 y E ∘ w230571 n = w436391 (fun β => ((y β.1.1).val : ℤ)) (w040559 E) := by
  funext ⟨β, b⟩
  cases b
  · simp [w230571, v099498, w436391, w040559, w039007]
  · rfl
include d in
theorem w136967 (x : v995607 (w300491 (ZMod (p ^ n))) n) : w616971 ζ E σ x =
    d.w281695.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ v048702 n) (x.t ∘ v048702 n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have w405995 : w369767 fun ω α => v099498 x.y E α ω := by
    have h := w320273 (w230571 n).symm (d.w303764 fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← w577645, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (v099498 x.y E) (w230571 n).toEmbedding (wt x.s x.t) w405995
    fun q hq => absurd ((w230571 n).surjective q.1) hq
  have weights : (fun q : (w560388.w846893.v973332 (w560388.w846893.w949607 n) × Bool) × Fin n => wt x.s x.t (w230571 n q.1, q.2)) =
      w304597 n (w957165 _) (x.s ∘ v048702 n) (x.t ∘ v048702 n) := by
    funext q
    simp [wt, w304597, w230571, w634893]
  rw [Equiv.coe_toEmbedding, w577645, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem w701610 (s t : w036615 n → ℝ≥0) (c : ℝ) :
    w616971 ζ E σ ⟨0, s, t, c⟩ = d.w281695.C.cell {ω | c * σ ≤ v957874 (s ∘ v048702 n) (t ∘ v048702 n) ω} := by
  rw [w136967 d, ← d.w281695.w536150]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem w678253 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) (α : ℝ) :
    w616971 ζ E σ (w816080.w907786 n (v048702 n β) α) = d.w281695.C.cell {ω | α * σ ≤ w340883 ω β} := by
  simp only [w816080.w907786, w701610 d, w882749, w510021]
private theorem w510181 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) :
    w616971 ζ E σ ⟨0, 0, Pi.single (v048702 n β) 1, 0⟩ = d.w281695.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [w701610 d, w882749, Pi.zero_comp, w070249, zero_mul]
private theorem w099110 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) (a : ℝ) : MeasurableSet {ω : v080436 _ | a ≤ w340883 ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp w110173)
private theorem w551529 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) : MeasurableSet {ω : v080436 _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)

variable {σ} {s : w816080} {P : w478944} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem w224430 : (s.M n).eval (w616971 ζ E σ) = d.w281695.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := w551690 d.w281695.C (S := S) fun β => (w099110 (n := n) β P.A).inter (w551529 β)
  simp only [d.w281695.C.w391559 _ _ (w099110 _ _) (w551529 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [w816080.M, w689164.w940768, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    w689164.w148012, w689164.w328088, le_inf_iff, (v048702 n).forall_congr_right.symm, w678253 d, w510181 d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (v048702 n).apply_symm_apply none, w678253 d]
  exact (h _).1
include hA hN hΔ
theorem w156008 : (s.v129527 n).eval (w616971 ζ E σ) = d.w281695.v129527 P := by
  have w741909 : MeasurableSet {ω : v080436 (w560388.w846893.v973332 (w560388.w846893.w949607 n)) | ∃ β, P.A + P.Δ ≤ w340883 ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => w099110 β _
  have w305633 : MeasurableSet {ω : v080436 (w560388.w846893.v973332 (w560388.w846893.w949607 n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : w616971 ζ E σ (s.v036057 n 1 1) = d.w281695.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [w816080.v036057, w701610 d, ← w994687, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [w816080.v129527, w689164.w148012, w224430 d hA, w207321.v129527, w478944.w179815, d.w281695.C.w391559 _ _ P.w352401 (w741909.union w305633),
    d.w281695.C.w816944 _ _ w741909 w305633]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (w081182 d.w281695.C fun β => w099110 (n := n) β (P.A + P.Δ)).symm)
  simp only [w689164.w945229, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, w689164.w328088,
    (v048702 n).forall_congr_right.symm, w678253 d, cut, scale]
theorem w707343 (z : w300491 (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (w616971 ζ E σ) =
    d.w281695.M P ⊓ d.w281695.Y (fun β => ((z β.1.1).val : ℤ)) (w344779 (v834982 _ T)) 0
      ((v834982 (w560388.w846893.w949607 n) T).card * P.A - θ * P.N) ⊔ d.w281695.v129527 P := by
  have weight : (fun β : w036615 n => if β.v153197 ∈ T then (1 : ℝ≥0) else 0) ∘ v048702 n = w344779 (v834982 _ T) := by
    funext β
    simp [w344779, v834982, w039007]
  have scale : (o097893 n T * s.A - θ * s.N) * σ = (v834982 (w560388.w846893.w949607 n) T).card * P.A - θ * P.N := by
    rw [w831099, hA, hN]; ring
  simp only [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088, w224430 d hA, w156008 d hA hN hΔ, w136967 d, w816080.w305471,
    weight, scale, Pi.zero_comp]
theorem w229157 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (w616971 ζ E σ) =
    d.w281695.M P ⊓ d.w281695.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.w281695.v129527 P := by
  have weight : (fun β : w036615 n => ω β.v153197) ∘ v048702 n = fun β => ω β.1.1 := funext fun β => congrArg ω (w039007 β)
  simp only [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088, w224430 d hA, w156008 d hA hN hΔ, w816080.v036057, w701610 d,
    d.w281695.w536150, weight, Pi.zero_comp, hN, mul_assoc]

end w357961.w560388.w779380
