module

public import P.M70871
public import P.M77328
public import P.M31066
public import P.M44968
public import P.M19182

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w083733.w260297

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

theorem w283086 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

theorem w735269 (A B : w131897 → Prop) : v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem w370327 {ι : Type} [Fintype ι] (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i, A i o) ≤ ∑ i, v780494 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold v780494
  rw [e]
  exact measureReal_biUnion_finset_le _ _

theorem w504250 {O D T : Type} [CommRing O] [Fintype D] [Fintype T] {m : ℕ} (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (x y : D → ZMod m) :
    w099053 b ρ (x + y) = w099053 b ρ x + w099053 b ρ y := by
  funext τ
  simp only [w099053, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem w116740 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {n : ℕ}
    (x : w778835 D n) (j : D) : b.repr (w883580.Field.w136914 b x) j = ((x j).val : ℤ) := by
  unfold w883580.Field.w136914
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem w090722 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {n : ℕ} [NeZero n] (x : w778835 D n) : w154501 b (w883580.Field.w136914 b x) ≤ n := by
  unfold w154501
  refine Finset.sup_le fun j _ => ?_
  rw [w116740, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w687699 (w : w178017 L) (P : Nat.Primes) (hP : P ∈ w.w467740) (n : ℕ) :
    (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  fun τ' => (w.w834790 P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')

theorem w353728 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} {σ : Type} {q : σ → ℕ}
    {Θ : σ → Type} {dec : (α : σ) → w778835 w.D ((P : ℕ) ^ n) × Θ α → w778835 w.D (q α)}
    (w554030 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : w131897 → (α : σ) → w778835 w.D (q α)} {F : w131897 → σ → w778835 w.D ((P : ℕ) ^ n)} {Q : w131897 → (α : σ) → Θ α}
    (α : σ) (τ' : L ≃ₐ[ℚ] L) :
    v780494 (fun o => w099053 (w.v072991 1) (w687699 w P hP n) (F o α) τ' ≠ w.w293067 P n (τ' • w883580.Field.w136914 (w.v072991 1) (Z o α))) ≤
      v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) := by
  refine w283086 fun o ho heq => ho ?_
  rw [heq, w712252 w hP n _ (F o α) (w554030 α (F o α) (Q o α)) τ']
  rfl

open Classical in
theorem w537398 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ w223361 : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (w223361 α)] {dec : (α : σ) → w778835 w.D ((P : ℕ) ^ n) × Θ α → w778835 w.D (q α)}
    {w952105 : (α : σ) → w778835 w.D ((P : ℕ) ^ n) × w223361 α → w778835 w.D (q' α)}
    (w554030 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (w813456 : ∀ α e θ j, (((w952105 α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : w131897 → (α : σ) → w778835 w.D (q α)} {X' : w131897 → (α : σ) → w778835 w.D (q' α)}
    {F F' : w131897 → σ → w778835 w.D ((P : ℕ) ^ n)} {Q : w131897 → (α : σ) → Θ α} {Q' : w131897 → (α : σ) → w223361 α}
    (hU : w369767 (v908891 (v908891 F Q) (v908891 F' Q'))) {t : ℝ}
    (w512847 : ∀ α, v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ t)
    (hX : ∀ α, v780494 (fun o => X' o α ≠ w952105 α (F' o α, Q' o α)) ≤ t) :
    w.w098394 P n t (fun i o => w099053 (w.v072991 1) (w687699 w P hP n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2)
      (w620349 w fun γ o => v265048.w184158 Z X' γ o) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨w133356, w329375, hI⟩ := w250976.1 hU
  have hP2 : w369767 (v908891 F F') := w250976.2 ⟨w063112.w812984 w133356, w063112.w812984 w329375,
    hI.mono (w063112.w918754 F Q) (w063112.w918754 F' Q')⟩
  let w316332 : w778835 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (w.w448164 hP n)
  let e : (σ → w778835 w.D ((P : ℕ) ^ n)) × (σ → w778835 w.D ((P : ℕ) ^ n)) ≃
      ((σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    (Equiv.sumArrowEquivProdArrow σ σ _).symm.trans
      ((Equiv.arrowCongr (Equiv.refl _) w316332).trans (Equiv.curry _ _ _).symm)
  refine ⟨?_, ?_⟩
  · convert w063112.w523873 hP2 e using 1
    funext o i
    rcases i with ⟨γ | γ, τ'⟩ <;> rfl
  · rintro ⟨γ | γ, τ'⟩
    · exact (w353728 w hP w554030 (Q := Q) γ τ').trans (w512847 γ)
    · exact (w353728 w hP w813456 (Q := Q') γ τ').trans (hX γ)

open Classical in
theorem w889874 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} {σ : Type} [Fintype σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Θ w223361 : σ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, Fintype (w223361 α)] {dec : (α : σ) → w778835 w.D ((P : ℕ) ^ n) × Θ α → w778835 w.D (q α)}
    {w952105 : (α : σ) → w778835 w.D ((P : ℕ) ^ n) × w223361 α → w778835 w.D (q' α)}
    (w554030 : ∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (w813456 : ∀ α e θ j, (((w952105 α (e, θ) j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    {Z : w131897 → (α : σ) → w778835 w.D (q α)} {X' : w131897 → (α : σ) → w778835 w.D (q' α)} (w437781 : w369767 (v908891 Z X'))
    {F F' : w131897 → σ → w778835 w.D ((P : ℕ) ^ n)} {Q : w131897 → (α : σ) → Θ α} {Q' : w131897 → (α : σ) → w223361 α}
    (hU : w369767 (v908891 (v908891 F Q) (v908891 F' Q'))) {s s' : σ → ℝ}
    (w512847 : ∀ α, v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α)
    (hX : ∀ α, v780494 (fun o => X' o α ≠ w952105 α (F' o α, Q' o α)) ≤ s' α) :
    (w369767 fun o (i : σ × (L ≃ₐ[ℚ] L)) => w099053 (w.v072991 1) (w687699 w P hP n) (F o i.1) i.2 +
        w099053 (w.v072991 1) (w687699 w P hP n) (F' o i.1) i.2) ∧
      ∀ α τ', v780494 (fun o => w099053 (w.v072991 1) (w687699 w P hP n) (F o α) τ' +
          w099053 (w.v072991 1) (w687699 w P hP n) (F' o α) τ' ≠
            w.w293067 P n (τ' • w883580.Field.w136914 (w.v072991 1) (w251105 (w.v072991 1) (Z o α) (w883580.Field.w136914 (w.v072991 1) (X' o α))))) ≤
        s α + s' α + (Fintype.card w.D : ℝ) * q' α / q α := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  obtain ⟨w133356, w329375, hI⟩ := w250976.1 hU
  have w384548 : Indep F' F :=
    (hI.mono (w063112.w918754 F Q) (w063112.w918754 F' Q')).symm
  have hsum : w369767 fun o α => F o α + F' o α := by
    convert (Indep.w381272 (w063112.w812984 w329375) w384548 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  refine ⟨?_, fun α τ' => ?_⟩
  · let w316332 : w778835 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.w448164 hP n)
    let e : (σ → w778835 w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) w316332).trans (Equiv.curry _ _ _).symm
    convert w063112.w523873 hsum e using 1
    funext o i
    exact (congrFun (w504250 (w.v072991 1) (w687699 w P hP n) (F o i.1) (F' o i.1)) i.2).symm
  obtain ⟨w019127, -, w050167⟩ := w250976.1 w437781
  have w660618 : w369767 fun o => Z o α := ((w834876 (E := fun α o => Z o α)).1 w019127).1 α
  have w418712 : Indep (fun o => Z o α) (fun o => w883580.Field.w136914 (w.v072991 1) (X' o α)) :=
    w050167.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := w155340 (w.v072991 1) w660618 w418712 (B := q' α) fun o => w090722 (w.v072991 1) (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = w952105 α (F' o α, Q' o α) →
      w883580.Field.w136914 (w.v072991 1) (w251105 (w.v072991 1) (Z o α) (w883580.Field.w136914 (w.v072991 1) (X' o α))) =
        w883580.Field.w136914 (w.v072991 1) (Z o α) + w883580.Field.w136914 (w.v072991 1) (X' o α) →
      w099053 (w.v072991 1) (w687699 w P hP n) (F o α) τ' + w099053 (w.v072991 1) (w687699 w P hP n) (F' o α) τ' =
        w.w293067 P n (τ' • w883580.Field.w136914 (w.v072991 1) (w251105 (w.v072991 1) (Z o α) (w883580.Field.w136914 (w.v072991 1) (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, smul_add, map_add, h1, h2, w712252 w hP n _ (F o α) (w554030 α _ _) τ',
      w712252 w hP n _ (F' o α) (w813456 α _ _) τ']
    rfl
  calc _ ≤ v780494 (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ w952105 α (F' o α, Q' o α)) ∨
          w883580.Field.w136914 (w.v072991 1) (w251105 (w.v072991 1) (Z o α) (w883580.Field.w136914 (w.v072991 1) (X' o α))) ≠
            w883580.Field.w136914 (w.v072991 1) (Z o α) + w883580.Field.w136914 (w.v072991 1) (X' o α)) :=
        w283086 fun o ho => by
          by_contra hc
          push_neg at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := w735269 _ _
    _ ≤ _ := add_le_add (w735269 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (w512847 α) (hX α)) hw

theorem w029789 {K : Type} [Field K] (W : w058570 K) {O D T : Type} [CommRing O] [Fintype D]
    [DecidableEq D] [Fintype T] {m : ℕ} [NeZero m] (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m)
    (hR : Function.Injective (w099053 b ρ)) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {Θ : σ → Type} [∀ α, Fintype (Θ α)] {Z : w131897 → (α : σ) → w778835 D (q α)} (w336062 : w369767 Z)
    {dec : (α : σ) → w778835 D m × Θ α → w778835 D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : w131897 → σ → w778835 D m} {Q : w131897 → (α : σ) → Θ α} (w133356 : w369767 (v908891 F Q)) {s : σ → ℝ}
    (w512847 : ∀ α, v780494 (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ s α) (h₁ : ∑ α, s α ≤ 1) :
    dist (w851296 W Z) (w851296 W (v908891 (fun o (i : σ × T) => w099053 b ρ (F o i.1) i.2) Q)) ≤
      2 * w001460 (∑ α, s α) (Real.log (Fintype.card ((α : σ) → w778835 D (q α)))) := by
  have w833458 : w851296 W (v908891 (fun o (i : σ × T) => w099053 b ρ (F o i.1) i.2) Q) = w851296 W (v908891 F Q) := by
    refine w715882 (fun a c e => ?_) (fun a c e => ?_)
    · have e1 : F a = F c := congrArg Prod.fst e
      have e2 : Q a = Q c := congrArg Prod.snd e
      show (fun i : σ × T => w099053 b ρ (F a i.1) i.2, Q a) = (fun i : σ × T => w099053 b ρ (F c i.1) i.2, Q c)
      rw [e1, e2]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext (funext fun α => hR (funext fun τ => ?_)) e2
      exact congrFun e1 (α, τ)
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
  rw [w833458, w707145]
  have w406982 : Loc G := w133356.1.comp fun x : (σ → w778835 D m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : w131897 → (α : σ) → w778835 D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → w778835 D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, s α := Finset.sum_nonneg fun α _ => (measureReal_nonneg).trans (w512847 α)
  refine w301022 W w336062.1 w406982 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (w283086 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((w370327 _).trans (Finset.sum_le_sum fun α _ => w512847 α))
  by_contra hc
  push_neg at hc
  exact ho (funext fun α => hc α)

end w920300.v493898.w083733.w260297
