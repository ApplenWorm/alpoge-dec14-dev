module

public import P.M69609
public import Q.M19235

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413

structure v011500 (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [w532904 : Fintype Z]
  [w694825 : Fintype W]
  [w091526 : Fintype V]
  [w121722 : DecidableEq V]
  [w433045 : ∀ v, Fintype (X v)]
  T : w889322 B Z W V X
  y : V → P

attribute [instance] v011500.w532904 v011500.w694825 v011500.w091526 v011500.w121722 v011500.w433045

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem w466017 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (U : w889322 B Z' W' V' X')
    (S T : w889322 B Z W V X) : w661838 U (S + T) = w661838 U S + w661838 U T := by
  funext z w x; simp only [w661838, w668941, Pi.add_apply, mul_add]

theorem w929652 [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) : w671985 (w443571 B c) y (w443571 B c') y :=
  w671985.w242674 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (w509897.v807956 (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
      simp [w443571, w889322.w842520, w142603, h]

namespace v011500

instance : Mul (v011500 P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, w933840 S.X T.X, w661838 S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (v011500 P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, w443571 B 1, Empty.elim⟩⟩

abbrev v382633 (S : v011500 P B) (T : w889322 B S.Z S.W S.V S.X) : v011500 P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : v011500 P B) : Prop := w671985 S.T S.y T.T T.y

def size (S : v011500 P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : v011500 P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := w671985.trans h h'
theorem Le.v731108 (h : S.Le T) (U : v011500 P B) : (U * S).Le (U * T) := w671985.w368135 h
theorem w130811 (S T : v011500 P B) : (S * T).Le (T * S) := w671985.w966746
theorem Le.v229617 (h : S.Le T) (U : v011500 P B) : (S * U).Le (T * U) := w671985.w159772 h

theorem w206140 (S T U : v011500 P B) : (S * T * U).Le (S * (T * U)) :=
  w671985.w030617 (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => v569708 (fun v => a (.inl (.inl v))) (v569708 (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem w623034 (S T U : v011500 P B) : (S * (T * U)).Le (S * T * U) :=
  (w130811 ..).trans <| ((w130811 T U).v229617 S).trans <| (w206140 U T S).trans <|
    (w130811 ..).trans ((w130811 T S).v229617 U)

theorem w334067 (S T U : v011500 P B) : (S * (T * U)).Le (T * (S * U)) :=
  (w623034 ..).trans (((w130811 S T).v229617 U).trans (w206140 ..))

theorem w374461 (S : v011500 P B) : (S * 1).Le S :=
  w671985.w030617 (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v)) (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem w396270 (S : v011500 P B) : S.Le (S * 1) :=
  w671985.w030617 (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := fun a => v569708 a fun _ => ())
    (fun v a a' H => by rcases v with v | v; exacts [H v rfl, rfl]) fun _ _ _ => (mul_one _).symm

theorem w536330 (S : v011500 P B) : (1 * S).Le S := (w130811 ..).trans (w374461 S)
theorem w315041 (S : v011500 P B) : S.Le (1 * S) := (w396270 S).trans (w130811 ..)

theorem w802486 [Nonempty P] (S : v011500 P B) (i c) : (S.v382633 (v493246 i c)).Le 1 :=
  (w512539 i c S.y Empty.elim).trans (w929652 c one_ne_zero _)

theorem v207317 [Nonempty P] (h : S.T ≠ 0) : Le 1 S :=
  let ⟨z, w, x, h⟩ := w198727.1 h
  (w929652 1 h _).trans (w555434 S.T S.y Empty.elim z w x)

end v011500

structure v858877 (f : v011500 P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : v011500 P B) (T T' : w889322 B S.Z S.W S.V S.X), f (S.v382633 (T + T')) ≤ f (S.v382633 T) + f (S.v382633 T')

theorem v858877.congr {f : v011500 P B → ℝ} (h : v858877 f) {S T : v011500 P B} (h1 : S.Le T) (h2 : T.Le S) : f S = f T :=
  le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem v858877.v986156 [Nonempty P] {f : v011500 P B → ℝ} (h : v858877 f) (S : v011500 P B) : f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ t : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.v382633 (∑ i ∈ t, v493246 i (S.T i.1 i.2.1 i.2.2))) ≤ (t.card + 1) * f 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using h.mono (S.v382633 0) 1 w671985.v665726
    | insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := h.mono _ _ (S.w802486 i (S.T i.1 i.2.1 i.2.2))
      refine (h.add ..).trans ?_
      push_cast; linarith
  have := key univ
  rwa [← w478610] at this

theorem w823703 [Nonempty P] : w552359.Cone (fun S : v011500 P B => (S.size + 1 : ℝ)) {f | v858877 f} where
  closed := by
    have : {f : v011500 P B → ℝ | v858877 f} = (⋂ S, {f | 0 ≤ f S}) ∩ ((⋂ S, ⋂ T, ⋂ _ : v011500.Le S T, {f | f S ≤ f T}) ∩
        ⋂ S : v011500 P B, ⋂ T, ⋂ T', {f | f (S.v382633 (T + T')) ≤ f (S.v382633 T) + f (S.v382633 T')}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter <|
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S => add_nonneg (hf.1 S) (hg.1 S), fun S T h => add_le_add (hf.2 S T h) (hg.2 S T h),
    fun S T T' => by have := hf.3 S T T'; have := hg.3 S T T'; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨fun S => mul_nonneg ha (hf.1 S), fun S T h => mul_le_mul_of_nonneg_left (hf.2 S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.3 S T T') ha).trans_eq (mul_add ..)⟩
  tr f hf U := ⟨fun S => hf.1 _, fun S T h => hf.2 _ _ (h.v731108 U), fun S T T' => by
    have := hf.3 (U * S) (w661838 U.T T) (w661838 U.T T')
    rwa [← w466017] at this⟩
  comm f hf S T U := v858877.congr hf (v011500.w334067 ..) (v011500.w334067 ..)
  one f hf S := v858877.congr hf S.w374461 S.w396270
  w236842 f hf U := ⟨hf.1 U, v858877.v986156 hf U⟩

theorem w052505 [Nonempty P] {G : ℝ} (hG : 0 < G) {g : v011500 P B → ℝ} (h : v858877 g) (h1 : g 1 = 1)
    (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : w838692 P B G, ∀ S : v011500 P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have pos : ∀ S : v011500 P B, S.T ≠ 0 → 0 < g S := fun S hS =>
    zero_lt_one.trans_le (h1 ▸ h.mono _ _ (v011500.v207317 hS))
  have w373349 : ∀ S T : v011500 P B, S.Le T → S.T ≠ 0 →
      (if S.T = 0 then 0 else G * Real.log (g S)) ≤ if T.T = 0 then 0 else G * Real.log (g T) := fun S T H hS => by
    rw [ite_eq_right hS, ite_eq_right (w671985.v915263 H hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos S hS) (h.mono _ _ H)) hG.le
  refine ⟨⟨fun T y => if T = 0 then 0 else G * Real.log (g ⟨_, _, _, _, T, y⟩), fun y => ite_eq_left rfl,
    fun y H hS => w373349 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (w671985.w725465 H) hS,
    fun y H hS => w373349 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (w671985.w883905 H) hS, ?_, ?_, ?_, ?_⟩,
    fun S hS => ite_eq_right hS⟩
  · intro Z W Z' W' V X X' _ _ _ _ _ _ _ _ S T y hS hT
    rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (w085598 hS hT), ← mul_add,
      ← Real.log_mul (pos _ hS).ne' (pos _ hT).ne', ← hm]
    exact congrArg (fun a => G * Real.log a) (h.congr (w197305 S T y) (w685236 S T y))
  · intro Z W V V' X _ _ _ _ _ _ _ f T y hT
    exact le_antisymm (w373349 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, _⟩ (w039871 f T y) ((w037592 f T y).v915263 hT))
      (w373349 ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, y⟩ (w037592 f T y) hT)
  · intro V X _ _ _ T y hy
    split_ifs with hT
    · rfl
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
      rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
      exacts [⟨Classical.arbitrary P, fun v => isEmptyElim v⟩, ⟨y v, fun u => hy u v⟩]
    have : v011500.Le ⟨_, _, _, _, w889322.w842520 B T, y⟩ 1 :=
      w671985.w242674 (T := w443571 B 1) (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun a _ => T a)
        (w509897.v807956 (p := p) fun a a' _ _ H _ => congrArg T (funext fun v => H v (hp v))) fun _ _ _ => by
          simp [w443571, w889322.w842520, w142603]
    rw [h.congr this (v011500.v207317 hT), h1, Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    have e : ∀ U : w889322 B Z W V X, U ≠ 0 → Real.exp ((if U = 0 then 0 else G * Real.log (g ⟨_, _, _, _, U, y⟩)) / G) =
        g ⟨_, _, _, _, U, y⟩ := fun U hU => by
      rw [ite_eq_right hU, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (pos _ hU)]
    rw [e _ hS, e _ hT, e _ hST]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end w357961.v174784.w918413
