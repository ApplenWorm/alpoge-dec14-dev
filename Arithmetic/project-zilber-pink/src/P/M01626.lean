module
public import P.M51577
public import P.M25000
public import P.M44968
public import P.M64431

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace v265048

def w222983 {q q' : σ → ℕ} (Z : w131897 → (α : σ) → ZMod (q α)) (X' : w131897 → (α : σ) → ZMod (q' α)) :
    (β : σ ⊕ σ) → w131897 → ZMod (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem w049486 {Γ Δ : Type} {A : w131897 → Γ} {B : w131897 → Δ} (h : Setoid.ker A = Setoid.ker B) :
    w704569 B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem w344807 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

private theorem w278166 (A B : w131897 → Prop) : v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem w521121 {ι : Type} [Fintype ι] (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i, A i o) ≤ ∑ i, v780494 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold v780494
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem w026689 {n m : ℕ} [NeZero m] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : f = ((z.val : ℕ) : ZMod m) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [h']
  push_cast
  simp

private theorem w111974 {n m : ℕ} [NeZero n] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : z = ((f.val + m * k : ℕ) : ZMod n) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [← h', ZMod.natCast_zmod_val]

private theorem w369705 {n m : ℕ} [NeZero m] (f : ZMod m) (k : Fin (n / m)) : f.val + m * (k : ℕ) < n := by
  have h1 := ZMod.val_lt f
  have h2 : (k : ℕ) + 1 ≤ n / m := k.isLt
  calc f.val + m * (k : ℕ) < m * ((k : ℕ) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

private theorem w537706 {n m : ℕ} [NeZero m] {f f' : ZMod m} {k k' : Fin (n / m)}
    (h : ((f.val + m * (k : ℕ) : ℕ) : ZMod n) = ((f'.val + m * (k' : ℕ) : ℕ) : ZMod n)) : f = f' ∧ k = k' := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (w369705 f k),
    Nat.mod_eq_of_lt (w369705 f' k')] at h
  have hm : 0 < m := Nat.pos_of_neZero m
  have e1 : f.val = f'.val := by
    have := congrArg (· % m) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt f), Nat.mod_eq_of_lt (ZMod.val_lt f')] using this
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  rw [e1] at h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)

private def w050890 (q q' : σ → ℕ) (m : ℕ) :
    ((β : σ ⊕ σ) → ZMod m × Fin (Sum.elim q q' β / m)) ≃
      ((σ → ZMod m) × ((α : σ) → Fin (q α / m))) × ((σ → ZMod m) × ((α : σ) → Fin (q' α / m))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem w731748 (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : w131897 → (α : σ) → ZMod (q α)) (X' : w131897 → (α : σ) → ZMod (q' α)) (I I' : Finset v642603),
      Disjoint I I' ∧ w369767 (v908891 Z X') ∧ w704569 Z (w886509 I) ∧ w704569 (w886509 I) Z ∧ w704569 X' (w886509 I') ∧ w704569 (w886509 I') X' := by
  obtain ⟨Z, I, -, w336062, w104329⟩ := w945056 ((α : σ) → ZMod (q α)) ∅
  obtain ⟨X', I', hd, w815779, w876650⟩ := w945056 ((α : σ) → ZMod (q' α)) I
  have w078149 : Setoid.ker Z = Setoid.ker (w886509 I) := by rw [w787874]; exact w063112.w420725.1 w104329
  have kX : Setoid.ker X' = Setoid.ker (w886509 I') := by rw [w787874]; exact w063112.w420725.1 w876650
  exact ⟨Z, X', I, I', hd, w250976.2 ⟨w336062, w815779, w188743 (w063112.w963161 w104329)
    (w063112.w963161 w876650) hd⟩, w049486 w078149.symm, w049486 w078149, w049486 kX.symm,
    w049486 kX⟩

theorem w257396 {Z : w131897 → (α : σ) → ZMod (q α)} {X' : w131897 → (α : σ) → ZMod (q' α)} (h : w369767 (v908891 Z X')) :
    w369767 fun o β => w222983 Z X' β o := by
  convert w063112.w523873 h (Equiv.sumPiEquivProdPi fun β => ZMod (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem w440379 {Z : w131897 → (α : σ) → ZMod (q α)} {X' : w131897 → (α : σ) → ZMod (q' α)} (h : w369767 (v908891 Z X')) :
    w369767 fun o α => v156606 (fun o => Z o α) (w136914 fun o => X' o α) o := by
  obtain ⟨w512847, -, hI⟩ := w250976.1 h
  convert (Indep.w381272 w512847 hI fun x : (α : σ) → ZMod (q' α) =>
    Equiv.addRight fun α => (((x α).val : ℤ) : ZMod (q α))).1 using 1
  funext o α
  rfl

theorem w781077 {Z : w131897 → (α : σ) → ZMod (q α)} {X' : w131897 → (α : σ) → ZMod (q' α)}
    (hU : w369767 (v908891 Z X')) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (F F' : w131897 → σ → ZMod m) (Q : w131897 → (α : σ) → Fin (q α / m)) (Q' : w131897 → (α : σ) → Fin (q' α / m)),
      w369767 (v908891 (v908891 F Q) (v908891 F' Q')) ∧
        (∀ α, v780494 (fun o => w136914 (fun o => Z o α) o ≠ w136914 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q α) ∧
        ∀ α, v780494 (fun o => w136914 (fun o => X' o α) o ≠ w136914 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q' α := by
  have w513829 := w257396 hU
  obtain ⟨I, hI⟩ := w513829.1
  have hind : Indep (fun o β => w222983 Z X' β o) (fun _ : w131897 => ()) :=
    w188743 (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨E, Q, w089491, -, hb⟩ := w327327 (q := Sum.elim q q') (X := fun β => w222983 Z X' β) w513829
    (Z := fun _ : w131897 => ()) ⟨∅, fun _ _ _ => rfl⟩ hind (m := m) (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun o α => (E (Sum.inl α) o), fun o α => (E (Sum.inr α) o), fun o α => Q (Sum.inl α) o,
    fun o α => Q (Sum.inr α) o, w063112.w523873 w089491 (w050890 q q' m), fun α => hb (Sum.inl α),
    fun α => hb (Sum.inr α)⟩

theorem w537398 {Z : w131897 → (α : σ) → ZMod (q α)} {X' : w131897 → (α : σ) → ZMod (q' α)} {m : ℕ} [NeZero m]
    {F F' : w131897 → σ → ZMod m} {Q : w131897 → (α : σ) → Fin (q α / m)} {Q' : w131897 → (α : σ) → Fin (q' α / m)}
    (hU : w369767 (v908891 (v908891 F Q) (v908891 F' Q')))
    (w512847 : ∀ α, v780494 (fun o => w136914 (fun o => Z o α) o ≠ w136914 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, v780494 (fun o => w136914 (fun o => X' o α) o ≠ w136914 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    w098394 t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) (fun β => w136914 (w222983 Z X' β)) := by
  obtain ⟨w133356, w329375, hI⟩ := w250976.1 hU
  have hP : w369767 (v908891 F F') := w250976.2 ⟨w063112.w812984 w133356, w063112.w812984 w329375,
    hI.mono (w063112.w918754 F Q) (w063112.w918754 F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert w063112.w523873 hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · refine (w344807 ?_).trans ((w512847 α).trans (ht α))
      intro o ho he
      apply ho
      show F o α = ((((Z o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact w026689 he
    · refine (w344807 ?_).trans ((hX α).trans (ht' α))
      intro o ho he
      apply ho
      show F' o α = ((((X' o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact w026689 he

theorem w886669 {Z : w131897 → (α : σ) → ZMod (q α)} {m : ℕ} [NeZero m] {F : w131897 → σ → ZMod m}
    {Q : w131897 → (α : σ) → Fin (q α / m)}
    (w512847 : ∀ α, v780494 (fun o => w136914 (fun o => Z o α) o ≠ w136914 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (α : σ) :
    v780494 (fun o => F o α ≠ (fun (β : σ) (z : (α : σ) → ZMod (q α)) => (((z β).val : ℕ) : ZMod m)) α (Z o)) ≤
      (m : ℝ) / q α := by
  refine (w344807 ?_).trans (w512847 α)
  intro o ho he
  exact ho (w026689 he)

theorem w029789 {K : Type} [Field K] (W : w058570 K) {Z : w131897 → (α : σ) → ZMod (q α)} (w336062 : w369767 Z)
    {m : ℕ} [NeZero m] {F : w131897 → σ → ZMod m} {Q : w131897 → (α : σ) → Fin (q α / m)} (w133356 : w369767 (v908891 F Q))
    (w512847 : ∀ α, v780494 (fun o => w136914 (fun o => Z o α) o ≠ w136914 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (w851296 W Z) (w851296 W (v908891 F Q)) ≤
      2 * w001460 (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → ZMod (q α)))) := by
  set G : w131897 → (α : σ) → ZMod (q α) := fun o α => (((F o α).val + m * (Q o α : ℕ) : ℕ) : ZMod (q α)) with hG
  have w441061 : Setoid.ker (v908891 F Q) = Setoid.ker G := by
    ext a b
    show (F a, Q a) = (F b, Q b) ↔ G a = G b
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' := fun α => w537706 (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (e' α).1, funext fun α => (e' α).2⟩
  have w707145 : w851296 W (v908891 F Q) = w851296 W G := by unfold w851296; rw [w441061]
  rw [w707145]
  have w406982 : Loc G := w133356.1.comp fun x : (σ → ZMod m) × ((α : σ) → Fin (q α / m)) =>
    fun α => (((x.1 α).val + m * (x.2 α : ℕ) : ℕ) : ZMod (q α))
  have hr : ∀ Y : w131897 → (α : σ) → ZMod (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → ZMod (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine w301022 W w336062.1 w406982 (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (w344807 (B := fun o => ∃ α, w136914 (fun o => Z o α) o ≠
    w136914 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) fun o ho => ?_)
    ((w521121 _).trans (Finset.sum_le_sum fun α _ => w512847 α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => w111974 (hc α))

theorem w575207 {Z : w131897 → (α : σ) → ZMod (q α)} {X' : w131897 → (α : σ) → ZMod (q' α)} (w437781 : w369767 (v908891 Z X'))
    {m : ℕ} [NeZero m] {F F' : w131897 → σ → ZMod m} {Q : w131897 → (α : σ) → Fin (q α / m)}
    {Q' : w131897 → (α : σ) → Fin (q' α / m)} (hU : w369767 (v908891 (v908891 F Q) (v908891 F' Q')))
    (w512847 : ∀ α, v780494 (fun o => w136914 (fun o => Z o α) o ≠ w136914 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, v780494 (fun o => w136914 (fun o => X' o α) o ≠ w136914 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α) :
    (w369767 fun o α => F o α + F' o α) ∧
      ∀ α, v780494 (fun o => F o α + F' o α ≠ w398963 m (w136914 (v156606 (fun o => Z o α) (w136914 fun o => X' o α))) o) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (q' α : ℝ) / q α := by
  obtain ⟨w133356, w329375, hI⟩ := w250976.1 hU
  have w384548 : Indep F' F :=
    (hI.mono (w063112.w918754 F Q) (w063112.w918754 F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.w381272 (w063112.w812984 w329375) w384548 fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨w019127, -, w050167⟩ := w250976.1 w437781
  have w660618 : w369767 fun o => Z o α := ((w834876 (E := fun α o => Z o α)).1 w019127).1 α
  have w418712 : Indep (fun o => Z o α) (w136914 fun o => X' o α) :=
    w050167.mono (fun o o' e => congrFun e α) fun o o' e => by
      show (((X' o α).val : ℕ) : ℤ) = (((X' o' α).val : ℕ) : ℤ)
      rw [e]
  have hw := w401992 w660618 w418712 (m := (q' α : ℝ)) fun o => by
    show |(((((X' o α).val : ℕ) : ℤ) : ℝ))| ≤ (q' α : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (X' o α)).le
  have key : ∀ o, w136914 (fun o => Z o α) o = w136914 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) →
      w136914 (fun o => X' o α) o = w136914 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ) →
      w136914 (v156606 (fun o => Z o α) (w136914 fun o => X' o α)) o = w136914 (fun o => Z o α) o + w136914 (fun o => X' o α) o →
      F o α + F' o α = w398963 m (w136914 (v156606 (fun o => Z o α) (w136914 fun o => X' o α))) o := by
    intro o h1 h2 h3
    simp only [w398963]
    rw [h3, h1, h2]
    simp only [w136914]
    push_cast
    simp
  calc v780494 (fun o => F o α + F' o α ≠ w398963 m (w136914 (v156606 (fun o => Z o α) (w136914 fun o => X' o α))) o)
      ≤ v780494 (fun o => (w136914 (fun o => Z o α) o ≠ w136914 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) ∨
          w136914 (fun o => X' o α) o ≠ w136914 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ∨
          w136914 (v156606 (fun o => Z o α) (w136914 fun o => X' o α)) o ≠ w136914 (fun o => Z o α) o + w136914 (fun o => X' o α) o) :=
        w344807 fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := w278166 _ _
    _ ≤ _ := add_le_add (w278166 _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (w512847 α) (hX α)) hw

theorem w552676 {Γ : Type} (A B C : w131897 → Γ) :
    v780494 (fun o => A o ≠ C o) ≤ v780494 (fun o => A o ≠ B o) + v780494 (fun o => C o ≠ B o) := by
  refine le_trans (w344807 (B := fun o => A o ≠ B o ∨ C o ≠ B o) fun o ho => ?_) (w278166 _ _)
  by_contra hc
  push Not at hc
  exact ho (hc.1.trans hc.2.symm)

theorem w087676 {Z : w131897 → (α : σ) → ZMod (q α)} (w512847 : w369767 Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
  have w463900 : Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => by simp [ZMod.card, NeZero.ne]]
    calc ∑ α, Real.log ((Fintype.card (ZMod (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by rw [ZMod.card]; exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨w512847.H ▸ w463900, w463900⟩

end v265048
end w883580
