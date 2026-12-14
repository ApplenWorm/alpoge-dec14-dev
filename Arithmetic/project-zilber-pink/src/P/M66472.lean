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
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w075803.w745122 W n}
  {κ : ℝ}

private def w735230 (n : ℕ) :
    w036615 n → w560388.w846893.v973332 (w560388.w846893.w949607 n)
  | none => w560388.w846893.w370381 n
  | some q => w560388.w846893.w543558 q

private theorem w624061 (β : w036615 n) : (w735230 n β).1 = (β.v153197, β.v879376) := by
  cases β <;> rfl
private theorem w220221 (n : ℕ) : Function.Bijective (w735230 n) := by
  refine ⟨fun a b h => ?_, fun ⟨⟨l, k⟩, hk⟩ => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [w624061, w624061] at h'
    rcases a with _ | ⟨a, i⟩ <;> rcases b with _ | ⟨b, k⟩ <;>
      simp_all [w036615.v153197, w036615.v879376, Fin.ext_iff, Prod.ext_iff] <;> omega
  by_cases hl : l = 6
  · subst hl
    obtain rfl : k = 0 := by simpa [w560388.w846893.w949607] using hk
    exact ⟨none, rfl⟩
  exact ⟨some (⟨l, Fin.lt_last_iff_ne_last.2 hl⟩,
    ⟨k, by simpa [w560388.w846893.w949607, hl] using hk⟩),
    Subtype.ext (by rw [w624061]; rfl)⟩
theorem w938821 (n : ℕ) :
    ∃ e : w560388.w846893.v973332 (w560388.w846893.w949607 n) ≃ w036615 n,
    ∀ β, (e β).v153197 = β.1.1 ∧ (e β).v879376 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (w220221 n)).symm, fun β => ?_⟩
  have h := w624061 ((Equiv.ofBijective _ (w220221 n)).symm β)
  rw [Equiv.ofBijective_apply_symm_apply _ (w220221 n)] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
def v048702 (n : ℕ) : w560388.w846893.v973332 (w560388.w846893.w949607 n) ≃ w036615 n :=
  (w938821 n).choose
theorem w039007 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) :
    (v048702 n β).v153197 = β.1.1 :=
  ((w938821 n).choose_spec β).1
theorem w634893 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) :
    (v048702 n β).v879376 = β.1.2 :=
  ((w938821 n).choose_spec β).2
def w040559 (E : w536022 n → w131897 → ZMod (p ^ n)) :
    w560388.w846893.v973332 (w560388.w846893.w949607 n) × Bool → w131897 → ZMod (p ^ n) :=
  fun q => E (v048702 n q.1, q.2)
private def w230571 (n : ℕ) :
    w560388.w846893.v973332 (w560388.w846893.w949607 n) × Bool ≃ w536022 n :=
  (v048702 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem w320273 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (i : τ ≃ σ) {E : σ → w131897 → ZMod (p ^ n)} (h : w369767 fun ω α => E α ω) :
    w369767 fun ω α => E (i α) ω :=
  h.comp (w546029 (i.symm.arrowCongr (Equiv.refl _)))
theorem w820936 {E : w536022 n → w131897 → ZMod (p ^ n)} (h : w369767 fun ω α => E α ω) :
    w369767 fun ω α => w040559 E α ω :=
  w320273 (w230571 n) h
theorem w039972 (hn : 0 < n) (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) :
    w957165 _ β < n := by
  show β.1.2 < n
  have h := β.2
  unfold w560388.w846893.w949607 at h
  split_ifs at h <;> omega
theorem w926859 (hn : 0 < n) (l : Fin 7) :
    ∃ β : w560388.w846893.v973332 (w560388.w846893.w949607 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  show 0 < w560388.w846893.w949607 n l
  unfold w560388.w846893.w949607
  split_ifs <;> omega
theorem w236209 (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) :
    (v834982 (w560388.w846893.w949607 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := w926859 hn l
  exact ⟨β, by simp [v834982, hl]⟩
private theorem w831099 (T : Finset (Fin 7)) :
    o097893 n T = (v834982 (w560388.w846893.w949607 n) T).card := by
  unfold o097893 v834982
  refine Finset.card_equiv (v048702 n).symm fun β => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← w039007 ((v048702 n).symm β), Equiv.apply_symm_apply]
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [w694147 L] (C : w420018 Ω L) {F : B → Set Ω}

variable [Fintype B]

private theorem w409119 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : S ≤ C.cell {ω | ∀ β, q β ω} ↔ ∀ β, S ≤ C.cell {ω | q β ω} := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_forall, ← he.iInter_comp, C.w067334 fun k => hq (e k), le_iInf_iff, he.forall]
private theorem w635919 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : C.cell {ω | ∃ β, q β ω} ≤ S ↔ ∀ β, C.cell {ω | q β ω} ≤ S := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_exists, ← he.iUnion_comp, C.w644102 fun k => hq (e k), iSup_le_iff, he.forall]
end Finite

section w738162
variable (β : w560388.w846893.v973332 (w560388.w846893.w949607 n))
  (ω : v080436 (w560388.w846893.v973332 (w560388.w846893.w949607 n)))

private theorem w882749 :
    (Pi.single (v048702 n β) 1 : w036615 n → ℝ≥0) ∘ v048702 n = Pi.single β 1 := by
  funext γ
  simp [Pi.single_apply, (v048702 n).injective.eq_iff]
private theorem w510021 : v957874 (Pi.single β 1) (Pi.single β 1) ω = w340883 ω β := by
  rw [v957874, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [w340883]
private theorem w070249 : v957874 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [v957874, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
private theorem w994687 : v957874 0 1 ω = ∑ β, (ω β).2 := by
  simp [v957874]
end w738162

variable {E : w536022 n → w131897 → ZMod (p ^ n)}
  (d : w704127 ζ κ (w957165 (w560388.w846893.w949607 n)) (w040559 E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem w577645 (y : w300491 (ZMod (p ^ n))) (E : w536022 n → w131897 → ZMod (p ^ n)) :
    v099498 y E ∘ w230571 n = w436391 (fun β => ((y β.1.1).val : ℤ)) (w040559 E) := by
  funext ⟨β, b⟩
  cases b <;> simp [v099498, w436391, w040559, w230571, w039007]
include d in
theorem w136967 (x : v995607 (w300491 (ZMod (p ^ n))) n) : w616971 ζ E σ x =
    d.w281695.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ v048702 n) (x.t ∘ v048702 n) (x.β * σ) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  refine congrArg (fun y : W.M.F => y.step (x.β * σ)) (Eq.trans ?_ (zeta.sub _
    (w230571 n).symm.toEmbedding _ (d.w303764 _) fun q hq => (hq ⟨w230571 n q.1, by simp⟩).elim).symm)
  congr 1
  · rw [Equiv.coe_toEmbedding, ← w577645 x.y E, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]
  · funext ⟨⟨β, b⟩, k⟩
    simp [wt, w304597, w230571, w957165, ← w634893]
private theorem w701610 (s t : w036615 n → ℝ≥0) (c : ℝ) :
    w616971 ζ E σ ⟨0, s, t, c⟩ = d.w281695.C.cell {ω | c * σ ≤ v957874 (s ∘ v048702 n) (t ∘ v048702 n) ω} := by
  rw [w136967 d, ← d.w281695.w536150]
  congr 1
  funext β
  simp
private theorem w678253 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n))
    (α : ℝ) :
    w616971 ζ E σ (w816080.w907786 n (v048702 n β) α) = d.w281695.C.cell {ω | α * σ ≤ w340883 ω β} := by
  rw [w816080.w907786, w701610 d, w882749]
  simp only [w510021]
private theorem w510181 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) :
    w616971 ζ E σ ⟨0, 0, Pi.single (v048702 n β) 1, 0⟩ = d.w281695.C.cell {ω | 0 ≤ (ω β).2} := by
  rw [w701610 d, w882749]
  simp only [Pi.zero_comp, zero_mul, w070249]
private theorem w099110 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n))
    (a : ℝ) :
    MeasurableSet {ω : v080436 _ | a ≤ w340883 ω β} :=
  measurableSet_le measurable_const (by unfold w340883; fun_prop)
private theorem w551529 (β : w560388.w846893.v973332 (w560388.w846893.w949607 n)) :
    MeasurableSet {ω : v080436 _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
variable {σ} {s : w816080} {P : w478944} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem w224430 : (s.M n).eval (w616971 ζ E σ) = d.w281695.M P := by
  have key : ∀ β, w616971 ζ E σ (w816080.w907786 n (v048702 n β) s.A) ⊓ w616971 ζ E σ
      ⟨0, 0, Pi.single (v048702 n β) 1, 0⟩ =
      d.w281695.C.cell {ω | P.A ≤ w340883 ω β ∧ 0 ≤ (ω β).2} := fun β => by
    rw [w678253 d, w510181 d, ← d.w281695.C.w391559 _ _ (w099110 β _) (w551529 β), hA]
    rfl
  have := (v048702 n).nonempty
  refine eq_of_forall_le_iff fun S => ?_
  unfold w207321.M w478944.w178482
  rw [w409119 _ ?_]
  · simp only [w816080.M, w689164.w940768, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
      true_implies, w689164.w148012, w689164.w328088, ← key]
    refine ⟨fun h β => h.2 _, fun h => ⟨?_, fun b => ?_⟩⟩
    · simpa only [Equiv.apply_symm_apply] using (le_inf_iff.1 (h ((v048702 n).symm none))).1
    · simpa only [Equiv.apply_symm_apply] using h ((v048702 n).symm b)
  exact fun β => (w099110 β _).inter (w551529 β)
include hA hN hΔ
theorem w156008 : (s.v129527 n).eval (w616971 ζ E σ) = d.w281695.v129527 P := by
  have := (v048702 n).nonempty
  have w469651 : w616971 ζ E σ (s.v036057 n 1 1) = d.w281695.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    rw [w816080.v036057, w701610 d, hN, one_mul]
    congr 1; ext ω; simp [v957874]
  have hvol : ∀ β, w616971 ζ E σ (w816080.w907786 n (v048702 n β) (s.A + s.ε * s.N)) =
      d.w281695.C.cell {ω | P.A + P.Δ ≤ w340883 ω β} := fun β => by
    rw [w678253 d, hΔ, hA, hN, show (s.A + s.ε * s.N) * σ = s.A * σ + s.ε * (s.N * σ) by ring]
  rw [w816080.v129527, w689164.w148012, w224430 d hA, w207321.v129527, w478944.w179815,
    d.w281695.C.w391559 _ _ P.w352401 (.union ?_ ?_), d.w281695.C.w816944 _ _ ?_ ?_]
  · refine congrArg₂ (· ⊓ ·) rfl (eq_of_forall_ge_iff fun S => ?_)
    rw [w689164.w945229, sup_le_iff, w635919 _ fun β => w099110 β (P.A + P.Δ)]
    simp only [w689164.w328088, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies,
      w469651, ← hvol]
    refine and_comm.trans (and_congr_left' ⟨fun h β => h _, fun h b => ?_⟩)
    simpa only [Equiv.apply_symm_apply] using h ((v048702 n).symm b)
  all_goals first
    | exact measurableSet_le measurable_const (by fun_prop)
    | (rw [Set.ofPred_exists]; exact .iUnion fun β => w099110 β _)
theorem w707343 (z : w300491 (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) :
    (s.S n (.t z T θ)).eval (w616971 ζ E σ) =
    d.w281695.M P ⊓ d.w281695.Y (fun β => ((z β.1.1).val : ℤ)) (w344779 (v834982 _ T)) 0
      ((v834982 (w560388.w846893.w949607 n) T).card * P.A - θ * P.N) ⊔ d.w281695.v129527 P := by
  rw [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088, w224430 d hA, w156008 d hA hN hΔ,
    w816080.w305471, w136967 d]
  refine congrArg (d.w281695.M P ⊓ · ⊔ d.w281695.v129527 P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [w344779, v834982, w039007])
    | (dsimp only; rw [w831099, hA, hN]; ring)
theorem w229157 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (w616971 ζ E σ) =
    d.w281695.M P ⊓ d.w281695.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.w281695.v129527 P := by
  rw [w816080.S, w689164.w325544, w689164.w148012, w689164.w328088, w224430 d hA, w156008 d hA hN hΔ,
    w816080.v036057, w136967 d]
  refine congrArg (d.w281695.M P ⊓ · ⊔ d.w281695.v129527 P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [w039007])
    | (dsimp only; rw [hN]; ring)
end w357961.w560388.w779380
