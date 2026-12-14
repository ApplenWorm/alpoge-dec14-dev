module
public import P.M24065
public import P.M31066
public import P.M01626

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field
open w357961 w357961.w080701 w903466

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace v265048

def w184158 {q q' : σ → ℕ} (Z : w131897 → (α : σ) → w778835 D (q α)) (X' : w131897 → (α : σ) → w778835 D (q' α)) :
    (β : σ ⊕ σ) → w131897 → w778835 D (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem w807333 {Γ Δ : Type} {A : w131897 → Γ} {B : w131897 → Δ} (h : Setoid.ker A = Setoid.ker B) :
    w704569 B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem w737734 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

private theorem w776729 (A B : w131897 → Prop) : v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem w526078 {ι : Type} [Fintype ι] (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i, A i o) ≤ ∑ i, v780494 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold v780494
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem w509334 (b : Module.Basis D ℤ O) {n : ℕ} (x : w778835 D n) (j : D) :
    b.repr (w136914 b x) j = ((x j).val : ℤ) := by
  unfold w136914
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem w162274 (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n] (x : w778835 D n) :
    w154501 b (w136914 b x) ≤ n := by
  unfold w154501
  refine Finset.sup_le fun j _ => ?_
  rw [w509334, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem w410697 (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : w131897 → (α : σ) → w778835 D (q α)) (X' : w131897 → (α : σ) → w778835 D (q' α)) (I I' : Finset v642603),
      Disjoint I I' ∧ w369767 (v908891 Z X') ∧ w704569 Z (w886509 I) ∧ w704569 (w886509 I) Z ∧ w704569 X' (w886509 I') ∧
        w704569 (w886509 I') X' := by
  obtain ⟨Z, I, -, w336062, w104329⟩ := w945056 ((α : σ) → w778835 D (q α)) ∅
  obtain ⟨X', I', hd, w815779, w876650⟩ := w945056 ((α : σ) → w778835 D (q' α)) I
  have w078149 : Setoid.ker Z = Setoid.ker (w886509 I) := by rw [w787874]; exact w063112.w420725.1 w104329
  have kX : Setoid.ker X' = Setoid.ker (w886509 I') := by rw [w787874]; exact w063112.w420725.1 w876650
  exact ⟨Z, X', I, I', hd, w250976.2 ⟨w336062, w815779, w188743 (w063112.w963161 w104329)
    (w063112.w963161 w876650) hd⟩, w807333 w078149.symm, w807333 w078149,
    w807333 kX.symm, w807333 kX⟩

theorem w620812 {Z : w131897 → (α : σ) → w778835 D (q α)} {X' : w131897 → (α : σ) → w778835 D (q' α)}
    (h : w369767 (v908891 Z X')) : w369767 fun o β => w184158 Z X' β o := by
  convert w063112.w523873 h (Equiv.sumPiEquivProdPi fun β => w778835 D (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem w617326 (b : Module.Basis D ℤ O) {Z : w131897 → (α : σ) → w778835 D (q α)}
    {X' : w131897 → (α : σ) → w778835 D (q' α)} (h : w369767 (v908891 Z X')) :
    w369767 fun o α => w251105 b (Z o α) (w136914 b (X' o α)) := by
  obtain ⟨w512847, -, hI⟩ := w250976.1 h
  convert (Indep.w381272 w512847 hI fun x : (α : σ) → w778835 D (q' α) =>
    Equiv.addRight fun α => w909024 b (q α) (w136914 b (x α))).1 using 1
  funext o α
  rfl

private def w483726 (m : ℕ) (Θ : σ ⊕ σ → Type) :
    ((β : σ ⊕ σ) → ZMod m × Θ β) ≃
      ((σ → ZMod m) × ((α : σ) → Θ (Sum.inl α))) × ((σ → ZMod m) × ((α : σ) → Θ (Sum.inr α))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem w313174 (b : Module.Basis D ℤ O) {m : ℕ} [NeZero m] (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {Z : w131897 → (α : σ) → w778835 D (q α)} {X' : w131897 → (α : σ) → w778835 D (q' α)}
    (hU : w369767 (v908891 Z X')) (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ w223361 : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (w223361 α)) (_ : ∀ α, DecidableEq (w223361 α)) (_ : ∀ α, Nonempty (w223361 α))
      (dec : (α : σ) → ZMod m × Θ α → w778835 D (q α)) (w952105 : (α : σ) → ZMod m × w223361 α → w778835 D (q' α))
      (F F' : w131897 → σ → ZMod m) (Q : w131897 → (α : σ) → Θ α) (Q' : w131897 → (α : σ) → w223361 α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (w952105 α)) ∧
        (∀ α e θ, ρ (w136914 b (dec α (e, θ))) = e) ∧ (∀ α e θ, ρ (w136914 b (w952105 α (e, θ))) = e) ∧
        w369767 (v908891 (v908891 F Q) (v908891 F' Q')) ∧
        (∀ α, v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) ∧
        ∀ α, v780494 (fun o => X' o α ≠ w952105 α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α := by
  have w513829 := w620812 hU
  obtain ⟨I, hI⟩ := w513829.1
  have hind : Indep (fun o β => w184158 Z X' β o) (fun _ : w131897 => ()) :=
    w188743 (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨w380117, _, _, _, E, Q, dec, hinj, w554030, w089491, -, hb⟩ := w577091 b ρ hρ (q := Sum.elim q q')
    (X := fun β => w184158 Z X' β) w513829 (Z := fun _ : w131897 => ()) ⟨∅, fun _ _ _ => rfl⟩ hind
    (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun α => w380117 (Sum.inl α), fun α => w380117 (Sum.inr α), fun α => inferInstance, fun α => inferInstance,
    fun α => inferInstance, fun α => inferInstance, fun α => inferInstance, fun α => inferInstance,
    fun α => dec (Sum.inl α), fun α => dec (Sum.inr α), fun o α => E (Sum.inl α) o, fun o α => E (Sum.inr α) o,
    fun o α => Q (Sum.inl α) o, fun o α => Q (Sum.inr α) o, fun α => hinj _, fun α => hinj _,
    fun α => w554030 _, fun α => w554030 _, w063112.w523873 w089491 (w483726 m w380117),
    fun α => hb (Sum.inl α), fun α => hb (Sum.inr α)⟩

private theorem w153356 (b : Module.Basis D ℤ O) {m : ℕ} (ρ : O →+* ZMod m) {n : σ → ℕ} {Θ : σ → Type}
    {dec : (α : σ) → ZMod m × Θ α → w778835 D (n α)} (w554030 : ∀ α e θ, ρ (w136914 b (dec α (e, θ))) = e)
    {Z : w131897 → (α : σ) → w778835 D (n α)} {F : w131897 → σ → ZMod m} {Q : w131897 → (α : σ) → Θ α}
    (w512847 : ∀ α, v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / n α) (α : σ) :
    v780494 (fun o => F o α ≠ ρ (w136914 b (Z o α))) ≤ (m : ℝ) / n α := by
  refine (w737734 ?_).trans (w512847 α)
  intro o ho he
  apply ho
  rw [he, w554030]

section w070497

variable {m : ℕ} [NeZero m] {Θ w223361 : σ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
  [∀ α, Fintype (w223361 α)] [∀ α, DecidableEq (w223361 α)]

theorem w155396 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → w778835 D (q α)}
    {w952105 : (α : σ) → ZMod m × w223361 α → w778835 D (q' α)} (w554030 : ∀ α e θ, ρ (w136914 b (dec α (e, θ))) = e)
    (w813456 : ∀ α e θ, ρ (w136914 b (w952105 α (e, θ))) = e) {Z : w131897 → (α : σ) → w778835 D (q α)}
    {X' : w131897 → (α : σ) → w778835 D (q' α)} {F F' : w131897 → σ → ZMod m} {Q : w131897 → (α : σ) → Θ α}
    {Q' : w131897 → (α : σ) → w223361 α} (hU : w369767 (v908891 (v908891 F Q) (v908891 F' Q')))
    (w512847 : ∀ α, v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, v780494 (fun o => X' o α ≠ w952105 α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    w006034 ρ t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β)
      (fun β o => w136914 b (w184158 Z X' β o)) := by
  obtain ⟨w133356, w329375, hI⟩ := w250976.1 hU
  have hP : w369767 (v908891 F F') := w250976.2 ⟨w063112.w812984 w133356, w063112.w812984 w329375,
    hI.mono (w063112.w918754 F Q) (w063112.w918754 F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert w063112.w523873 hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · exact (w153356 b ρ w554030 w512847 α).trans (ht α)
    · exact (w153356 b ρ w813456 hX α).trans (ht' α)

theorem w370379 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    {dec : (α : σ) → ZMod m × Θ α → w778835 D (q α)} (w554030 : ∀ α e θ, ρ (w136914 b (dec α (e, θ))) = e)
    {Z : w131897 → (α : σ) → w778835 D (q α)} {F : w131897 → σ → ZMod m} {Q : w131897 → (α : σ) → Θ α}
    (w512847 : ∀ α, v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (α : σ) :
    v780494 (fun o => F o α ≠ ρ (w136914 b (Z o α))) ≤ (m : ℝ) / q α :=
  w153356 b ρ w554030 w512847 α

theorem w609365 {K : Type} [Field K] (W : w058570 K) {Z : w131897 → (α : σ) → w778835 D (q α)}
    (w336062 : w369767 Z) {dec : (α : σ) → ZMod m × Θ α → w778835 D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : w131897 → σ → ZMod m} {Q : w131897 → (α : σ) → Θ α} (w133356 : w369767 (v908891 F Q))
    (w512847 : ∀ α, v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (w851296 W Z) (w851296 W (v908891 F Q)) ≤
      2 * w001460 (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → w778835 D (q α)))) := by
  set G : w131897 → (α : σ) → w778835 D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have w441061 : Setoid.ker (v908891 F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have w707145 : w851296 W (v908891 F Q) = w851296 W G := by unfold w851296; rw [w441061]
  rw [w707145]
  have w406982 : Loc G := w133356.1.comp fun x : (σ → ZMod m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : w131897 → (α : σ) → w778835 D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → w778835 D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine w301022 W w336062.1 w406982 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (w737734 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((w526078 _).trans (Finset.sum_le_sum fun α _ => w512847 α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => hc α)

theorem w323518 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → w778835 D (q α)}
    {w952105 : (α : σ) → ZMod m × w223361 α → w778835 D (q' α)} (w554030 : ∀ α e θ, ρ (w136914 b (dec α (e, θ))) = e)
    (w813456 : ∀ α e θ, ρ (w136914 b (w952105 α (e, θ))) = e) {Z : w131897 → (α : σ) → w778835 D (q α)}
    {X' : w131897 → (α : σ) → w778835 D (q' α)} (w437781 : w369767 (v908891 Z X')) {F F' : w131897 → σ → ZMod m}
    {Q : w131897 → (α : σ) → Θ α} {Q' : w131897 → (α : σ) → w223361 α} (hU : w369767 (v908891 (v908891 F Q) (v908891 F' Q')))
    (w512847 : ∀ α, v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, v780494 (fun o => X' o α ≠ w952105 α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α) :
    (w369767 fun o α => F o α + F' o α) ∧
      ∀ α, v780494 (fun o => F o α + F' o α ≠ ρ (w136914 b (w251105 b (Z o α) (w136914 b (X' o α))))) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (Fintype.card D : ℝ) * q' α / q α := by
  obtain ⟨w133356, w329375, hI⟩ := w250976.1 hU
  have w384548 : Indep F' F :=
    (hI.mono (w063112.w918754 F Q) (w063112.w918754 F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.w381272 (w063112.w812984 w329375) w384548 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨w019127, -, w050167⟩ := w250976.1 w437781
  have w660618 : w369767 fun o => Z o α := ((w834876 (E := fun α o => Z o α)).1 w019127).1 α
  have w418712 : Indep (fun o => Z o α) (fun o => w136914 b (X' o α)) :=
    w050167.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := w155340 b w660618 w418712 (B := q' α) fun o => w162274 b (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = w952105 α (F' o α, Q' o α) →
      w136914 b (w251105 b (Z o α) (w136914 b (X' o α))) = w136914 b (Z o α) + w136914 b (X' o α) →
      F o α + F' o α = ρ (w136914 b (w251105 b (Z o α) (w136914 b (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, map_add, h1, h2, w554030, w813456]
  calc v780494 (fun o => F o α + F' o α ≠ ρ (w136914 b (w251105 b (Z o α) (w136914 b (X' o α)))))
      ≤ v780494 (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ w952105 α (F' o α, Q' o α)) ∨
          w136914 b (w251105 b (Z o α) (w136914 b (X' o α))) ≠ w136914 b (Z o α) + w136914 b (X' o α)) :=
        w737734 fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := w776729 _ _
    _ ≤ _ := add_le_add (w776729 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (w512847 α) (hX α)) hw

end w070497

theorem w096924 {Z : w131897 → (α : σ) → w778835 D (q α)} (w512847 : w369767 Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, (Fintype.card D : ℝ) * Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → w778835 D (q α))) ≤ S ^ 2 := by
  have w463900 : Real.log (Fintype.card ((α : σ) → w778835 D (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero]
    calc ∑ α, Real.log ((Fintype.card (w778835 D (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by
            rw [show Fintype.card (w778835 D (q α)) = q α ^ Fintype.card D by
              simp [w778835, Fintype.card_fun, ZMod.card], Nat.cast_pow, Real.log_pow]
            exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨w512847.H ▸ w463900, w463900⟩

end v265048
end w883580.Field
