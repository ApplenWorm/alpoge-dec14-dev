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

theorem w929652 [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) :
    w671985 (w443571 B c) y (w443571 B c') y := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine w671985.w242674 (fun _ => .refl _) (fun _ _ w => w) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (w509897.v807956 (p := p) fun _ _ _ _ _ _ => rfl) fun _ _ _ => ?_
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
    (g := fun a => v569708 (fun v => a (.inl (.inl v)))
      (v569708 (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem w623034 (S T U : v011500 P B) : (S * (T * U)).Le (S * T * U) :=
  (w130811 S _).trans <| (w206140 T U S).trans <| (w130811 T _).trans <|
    (w206140 U S T).trans (w130811 U _)

theorem w334067 (S T U : v011500 P B) : (S * (T * U)).Le (T * (S * U)) :=
  (w623034 S T U).trans <| ((w130811 S T).v229617 U).trans (w206140 T S U)

theorem w374461 (S : v011500 P B) : (S * 1).Le S :=
  w671985.w030617 (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v))
    (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem w396270 (S : v011500 P B) : S.Le (S * 1) :=
  w671985.w030617 (Equiv.prodPUnit _).symm (·, ()) (g := fun a => v569708 a fun _ => ())
    (fun v _ _ H => by rcases v with v | v; exacts [H v rfl, v.elim]) fun _ _ _ => (mul_one _).symm

theorem w536330 (S : v011500 P B) : (1 * S).Le S := (w130811 1 S).trans (w374461 S)
theorem w315041 (S : v011500 P B) : S.Le (1 * S) := (w396270 S).trans (w130811 S 1)

theorem w802486 [Nonempty P] (S : v011500 P B) (i c) : (S.v382633 (v493246 i c)).Le 1 :=
  (w512539 i c S.y Empty.elim).trans (w929652 c one_ne_zero _)

theorem v207317 [Nonempty P] (h : S.T ≠ 0) : Le 1 S := by
  obtain ⟨z, w, x, hx⟩ := w198727.1 h
  exact (w929652 1 hx _).trans (w555434 _ _ _ z w x)

end v011500

structure v858877 (f : v011500 P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : v011500 P B) (T T' : w889322 B S.Z S.W S.V S.X),
    f (S.v382633 (T + T')) ≤ f (S.v382633 T) + f (S.v382633 T')

theorem v858877.congr {f : v011500 P B → ℝ} (h : v858877 f) {S T : v011500 P B} (h1 : S.Le T) (h2 : T.Le S) :
    f S = f T := le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem v858877.v986156 [Nonempty P] {f : v011500 P B → ℝ} (h : v858877 f) (S : v011500 P B) :
    f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ s : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.v382633 (∑ i ∈ s, v493246 i (S.T i.1 i.2.1 i.2.2))) ≤ (s.card + 1) * f 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h.mono (S.v382633 0) 1 w671985.v665726
    | insert a s ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha]
      have := h.add S (v493246 a (S.T a.1 a.2.1 a.2.2)) (∑ i ∈ s, v493246 i (S.T i.1 i.2.1 i.2.2))
      have := h.mono _ _ (v011500.w802486 S a (S.T a.1 a.2.1 a.2.2))
      push_cast
      linarith
  have := key univ
  rw [← w478610 S.T, card_univ] at this
  exact this

theorem w823703 [Nonempty P] :
    w552359.Cone (fun S : v011500 P B => (S.size + 1 : ℝ)) {f | v858877 f} where
  closed := isClosed_of_closure_subset fun f hf =>
    ⟨fun S => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : v858877 g) => hg.nonneg S) hf,
      fun S T h => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : v858877 g) => hg.mono S T h) hf,
      fun S T T' => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : v858877 g) => hg.add S T T') hf⟩
  add f (hf : v858877 f) g (hg : v858877 g) := ⟨fun S => add_nonneg (hf.nonneg S) (hg.nonneg S),
    fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun S T T' => (add_le_add (hf.add S T T') (hg.add S T T')).trans_eq (add_add_add_comm ..)⟩
  smul f (hf : v858877 f) a ha := ⟨fun S => mul_nonneg ha (hf.nonneg S),
    fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.add S T T') ha).trans_eq (mul_add ..)⟩
  tr f (hf : v858877 f) S := ⟨fun _ => hf.nonneg _, fun _ _ h => hf.mono _ _ (h.v731108 S),
    fun U T T' => by
      have e : w661838 S.T (T + T') = w661838 S.T T + w661838 S.T T' := by
        funext z w x; simp only [w661838, w668941, Pi.add_apply, mul_add]
      have := hf.add (S * U) (w661838 S.T T) (w661838 S.T T')
      rw [← e] at this
      exact this⟩
  comm f (hf : v858877 f) S T U := hf.congr (v011500.w334067 S T U) (v011500.w334067 T S U)
  one f (hf : v858877 f) S := hf.congr (v011500.w374461 S) (v011500.w396270 S)
  w236842 f (hf : v858877 f) U := ⟨hf.nonneg U, hf.v986156 U⟩

theorem w052505 [Nonempty P] {G : ℝ} (hG : 0 < G) {g : v011500 P B → ℝ} (h : v858877 g)
    (h1 : g 1 = 1) (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : w838692 P B G, ∀ S : v011500 P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have w762137 : ∀ S : v011500 P B, S.T ≠ 0 → 1 ≤ g S := fun S hS => h1 ▸ h.mono _ _ (v011500.v207317 hS)
  obtain ⟨v, w573381⟩ : ∃ v : v011500 P B → ℝ, ∀ S, v S = if S.T = 0 then 0 else G * Real.log (g S) :=
    ⟨_, fun _ => rfl⟩
  have vS : ∀ S : v011500 P B, S.T ≠ 0 → v S = G * Real.log (g S) := fun S hS =>
    (w573381 S).trans (if_neg hS)
  have w373349 : ∀ S T : v011500 P B, S.Le T → S.T ≠ 0 → v S ≤ v T := fun S T hST hS => by
    rw [vS S hS, vS T (w671985.v915263 hST hS)]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (one_pos.trans_le (w762137 S hS)) (h.mono _ _ hST)) hG.le
  have w341183 : ∀ S T : v011500 P B, S.Le T → T.Le S → T.T ≠ 0 → v S = v T := fun S T h2 h3 hT =>
    le_antisymm (w373349 S T h2 (w671985.v915263 h3 hT)) (w373349 T S h3 hT)
  have w951490 : ∀ S U R : v011500 P B, R.Le (S * U) → (S * U).Le R → S.T ≠ 0 → U.T ≠ 0 →
      v R = v S + v U := fun S U R h2 h3 hS hU => by
    rw [vS R (w671985.v915263 h3 (w438654 hS hU)), vS S hS, vS U hU, h.congr h2 h3, hm,
      Real.log_mul (zero_lt_one.trans_le (w762137 S hS)).ne' (zero_lt_one.trans_le (w762137 U hU)).ne',
      mul_add]
  have ex : ∀ S : v011500 P B, S.T ≠ 0 → Real.exp (v S / G) = g S := fun S hS => by
    rw [vS S hS, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (one_pos.trans_le (w762137 S hS))]
  refine ⟨{ val := fun T y => v ⟨_, _, _, _, T, y⟩
            zero := fun _ => (w573381 _).trans (if_pos rfl)
            res := fun _ hST hS => w373349 _ _ (w671985.w725465 hST) hS
            step := fun _ hST hS => w373349 _ _ (w671985.w883905 hST) hS
            mul := fun y hS hT => w951490 _ _ _ (w197305 _ _ y) (w685236 _ _ y) hS hT
            push := fun f T y hT => by apply w341183; exacts [w039871 f T y, w037592 f T y, hT]
            w995867 := ?one, add := ?add }, vS⟩
  case one =>
    intro V X _ _ _ T y hy
    beta_reduce
    by_cases h0 : w889322.w842520 B T = 0
    · exact (w573381 _).trans (if_pos h0)
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := (isEmpty_or_nonempty V).elim
      (fun _ => ⟨Classical.arbitrary P, isEmptyElim⟩) fun ⟨v₀⟩ => ⟨y v₀, (hy · v₀)⟩
    have hle := (h.mono ⟨_, _, _, _, w889322.w842520 B T, y⟩ 1 (w671985.w242674 (fun _ => .refl _)
      (fun _ _ w => w) (fun _ _ _ => 1) (K := fun a _ => T a)
      (w509897.v807956 (p := p) fun a a' _ _ ha _ => congrArg T (funext fun v => ha v (hp v)))
      fun _ _ x => show T x = (∏ _ : B, (1 : ℚ)) * ∑ _ : (∀ v : Empty, Unit), T x * 1 by
        simp [Fintype.sum_unique])).trans_eq h1
    rw [vS _ h0, le_antisymm hle (w762137 _ h0), Real.log_one, mul_zero]
  case add =>
    intro Z W V X _ _ _ _ _ S T y hS hT hST
    beta_reduce
    rw [ex _ hST, ex _ hS, ex _ hT]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end w357961.v174784.w918413
