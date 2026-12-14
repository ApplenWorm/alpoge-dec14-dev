module

public import P.M76425
public import P.M88553
import P.M19577

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

structure w738040 (R : Type) [CommRing R] extends w961244.{u} R where
  o : tov747052.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (tov747052.Sub ι)
  w217317 : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  w911396 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.v663963 t ∈ L ι
  w429455 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.v663963 s ∈ L κ
  w529293 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.w530411 B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → tov747052.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  w067730 : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  w415033 : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, w217317 ι⟩).1 ∧
    rel (shift s ι ⟨_, w217317 ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  w939556 : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, w429455 t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  w050510 : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, w911396 t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.v663963 t
  w000929 : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.v663963 s
  w131193 : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, w529293 A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.w530411 (shift r κ B).1

namespace w738040
variable {R : Type} [CommRing R] (N : w738040.{u} R) (ι : Type) [Fintype ι]
def w907786 {ι : Type} [Fintype ι] (A : N.tov747052.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal
section Basic
variable {N ι} {A B : N.tov747052.Sub ι}
private theorem w854380 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩) (N.w668624 A _ B)
private theorem w790545 {D : N.tov747052.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (hD : D ∈ N.L ι) (h : D ≤ A)
    (h' : D ≤ B) : (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hAB := (N.L ι).inf_mem hA hB
  have e := N.rel_add (le_inf h h') inf_le_left
  have e' := N.rel_add (le_inf h h') inf_le_right
  rw [N.w961613] at e
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm, N.w961613]] at e'
  rw [e, e', ENNReal.toReal_add (w854380 hA hB) (w854380 hAB hD), ENNReal.toReal_add (w854380 hB hA) (w854380 hAB hD)]
  ring
private theorem w604455 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.w907786 A - N.w907786 B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have ho := N.w217317 ι
  have hD := (N.L ι).inf_mem ((N.L ι).inf_mem hA hB) ho
  have w053395 : A ⊓ B ⊓ N.o.pow ι ≤ A := inf_le_left.trans inf_le_left
  have w635617 : A ⊓ B ⊓ N.o.pow ι ≤ B := inf_le_left.trans inf_le_right
  rw [w907786, w907786, w790545 hA ho hD w053395 inf_le_right, w790545 hB ho hD w635617 inf_le_right, w790545 hA hB hD w053395 w635617]
  ring
private theorem w360071 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.w907786 A - N.w907786 B = (N.rel A B).toReal := by
  rw [w604455 hA hB, N.w644840 h, ENNReal.toReal_zero, sub_zero]
private theorem w522324 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.w907786 A - N.w907786 B) := by
  rw [w360071 hA hB h, ENNReal.ofReal_toReal (w854380 hA hB)]
private theorem w535229 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])
private theorem w136595 (s : ℝ) (A : N.L ι) :
    N.w907786 (N.shift s ι A).1 = N.w907786 A.1 + N.w907786 (N.shift s ι ⟨_, N.w217317 ι⟩).1 := by
  have h := w604455 (N.shift s ι A).2 (N.shift s ι ⟨_, N.w217317 ι⟩).2
  rw [N.w067730, N.w067730] at h
  rw [w907786.eq_1 N A.1, ← h, sub_add_cancel]
private theorem w674729 {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.w907786 (N.shift s ι A).1 = N.w907786 A.1 + s * Fintype.card ι := by
  obtain ⟨h, h'⟩ := N.w415033 s ι hs
  rw [w136595, w907786.eq_1 N (N.shift s ι _).1, h', N.w644840 h, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_zero, sub_zero]
end Basic
variable {N ι} in
theorem w384816 (A B : N.L ι) : N.w907786 (A ⊔ B).1 + N.w907786 (A ⊓ B).1 = N.w907786 A.1 + N.w907786 B.1 := by
  have h := w360071 (A ⊔ B).2 B.2 le_sup_right
  have h' := w360071 A.2 (A ⊓ B).2 inf_le_left
  rw [Sublattice.coe_sup, N.tow924590.w899563] at h
  rw [Sublattice.coe_inf, N.w961613] at h'
  rw [Sublattice.coe_sup, Sublattice.coe_inf]
  linarith
theorem w391940 : StrictMono fun A : N.L ι => N.w907786 A.1 := fun A B h => by
  have := ENNReal.toReal_pos (fun e => h.not_ge (N.strict e)) (w854380 B.2 A.2)
  rwa [← w360071 B.2 A.2 h.le, sub_pos] at this
theorem w513480 (a : ℕ → N.L ι) (h : Monotone a) (hb : BddAbove (Set.range fun n => N.w907786 (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.w907786 (a n).1) atTop (𝓝 (N.w907786 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.up (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.w907786 (a 0).1)) <| iSup_le fun n => by
      rw [w522324 (a n).2 (a 0).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, zero_add] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_sub (N.w907786 B)
  rw [ENNReal.toReal_zero, sub_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← w360071 mem (a n).2 (N.strict (h₀ n)), sub_sub_cancel]
theorem w003570 (a : ℕ → N.L ι) (h : Antitone a) (hb : BddBelow (Set.range fun n => N.w907786 (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.w907786 (a n).1) atTop (𝓝 (N.w907786 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨B, h₀, hB⟩ := N.complete.down (fun n => (a n).1) h <|
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.w907786 (a 0).1 - C)) <| iSup_le fun n => by
      rw [w522324 (a 0).2 (a n).2 (h n.zero_le)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hC ⟨n, rfl⟩) _)
  have mem : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa only [h₀, add_zero] using hB)
  refine ⟨⟨B, mem⟩, fun n => N.strict (h₀ n), ?_⟩
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB).const_add (N.w907786 B)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  rw [Function.comp_apply, ← w360071 (a n).2 mem (N.strict (h₀ n)), add_sub_cancel]
theorem w645241 (s : ℝ) (A : N.L ι) : N.w907786 (N.shift s ι A).1 = N.w907786 A.1 + s * Fintype.card ι := by
  rcases le_total 0 s with hs | hs
  · exact w674729 hs A
  · have h := w674729 (neg_nonneg.2 hs) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, w535229] at h
    linarith
theorem w464316 : N.w907786 (N.o.pow ι) = 0 := sub_self _
instance : w529494 (N.L ι) where
  val A := N.w907786 A.1
  w391512 := w384816
  strict := N.w391940 ι
  up := N.w513480 ι
  down := N.w003570 ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  w439090 := N.w645241 ι
  base := ⟨_, N.w217317 ι⟩
  w823633 := N.w464316 ι
  w944690 s hs := (N.w415033 s ι hs).1
abbrev X := v887503 (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]
theorem w306537 (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := w854380 A.2 B.2
theorem w903916 (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (w919496.rel A B) := by
  rw [← N.w961613]
  exact w522324 A.2 (A ⊓ B).2 inf_le_left
theorem w585891 (A B : N.L ι) : N.w907786 A.1 - N.w907786 B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal :=
  w604455 A.2 B.2
private theorem w453515 {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R} {p : Matrix κ ι R}
    {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) (X : N.tov747052.Sub ι) :
    (X.v663963 j).map j = X ⊓ v747052.Sub.v663963 p ⊥ := by
  refine v747052.Sub.ext fun x => ⟨?_, fun ⟨hx, hp⟩ => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, v747052.Sub.v205885.2 (v747052.Sub.v860310.2 (by rw [w240270, h₄, w237600]))⟩
  · have e : v089970 N.W j (v089970 N.W r x) = x := by
      have := v834731 (R := R) x
      rwa [← h₃, w228837, w963817, w963817, v747052.Sub.v860310.1 (v747052.Sub.v205885.1 hp), map_zero, add_zero] at this
    exact ⟨v089970 N.W r x, v747052.Sub.v205885.2 (e.symm ▸ hx), e⟩
theorem w852024 {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] (j : Matrix ι μ R)
    (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1) (h₂ : p * s = 1)
    (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.tov747052.Sub ι} (hA : A ∈ N.L ι) :
    N.w907786 A = N.w907786 (A.v663963 j) + N.w907786 (A.map p) := by
  have hj := (N.map_mem' r j h₁).2
  have hp := (N.map_mem' p s h₂).1
  have w385946 : ∀ X ∈ N.L ι, ∀ D ∈ N.L ι, D ≤ X → N.w907786 X - N.w907786 D =
      N.w907786 (X.map p) - N.w907786 (D.map p) + (N.w907786 (X.v663963 j) - N.w907786 (D.v663963 j)) := fun X hX D hD h => by
    rw [w360071 hX hD h, w360071 (hp X hX) (hp D hD) (v747052.Sub.v146988 p h),
      w360071 (hj X hX) (hj D hD) (v747052.Sub.v698166 j h),
      ← ENNReal.toReal_add (w854380 (hp X hX) (hp D hD)) (w854380 (hj X hX) (hj D hD)),
      ← N.tow924590.v817723 j, w453515 h₃ h₄, ← N.tow924590.w865360 p h]
  have hD := (N.L ι).inf_mem hA (N.w217317 ι)
  have e := w385946 A hA _ hD inf_le_left
  have e' := w385946 _ (N.w217317 ι) _ hD inf_le_right
  rw [v747052.Sub.v836588 h₂, v747052.Sub.w485331 h₁, w464316, w464316, w464316] at e'
  linarith
omit [Fintype ι] in
private theorem w057119 [DecidableEq ι] (e : κ ≃ ι) : w996693 R e.symm * w996693 R e = 1 := by
  rw [w970506, e.self_comp_symm, w382120]
private theorem w966486 (e : κ ≃ ι) {X : N.tov747052.Sub κ} (hX : X ∈ N.L κ) : X.v663963 (w996693 R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (w057119 e)).2 X hX
private theorem w935887 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, w966486 e X.2⟩).1 = (N.shift s κ X).1.v663963 (w996693 R e) := by
  classical
  exact (N.w000929 s _ _ (w057119 e) X).2
private def w896811 (ι J : Type) : (ι × J) ⊕ ι ≃ ι × Option J where
  toFun := Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none)
  invFun p := p.2.elim (.inr p.1) fun j => .inl (p.1, j)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_, _ | _⟩ <;> rfl
theorem w760036 {J : Type} [Fintype J] {A : J → N.tov747052.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    v747052.Sub.v361912 A ∈ N.L (ι × J) := by
  revert A
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ {A : J → N.tov747052.Sub ι}, (∀ j, A j ∈ N.L ι) → v747052.Sub.v361912 A ∈ N.L (ι × J)) ?_ ?_ ?_ J
  · intro α β _ e ih A h
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    convert w966486 ((Equiv.refl ι).prodCongr e) (ih fun a => h (e a)) using 1
    refine v747052.Sub.ext fun x => ?_
    rw [v747052.Sub.w336600, v747052.Sub.v089462, v747052.Sub.v089462]
    exact e.surjective.forall
  · intro A _
    rw [v747052.Sub.w791961 (v747052.Sub.v361912 A) (N.o.pow _)]
    exact N.w217317 _
  · intro α _ ih A h
    convert w966486 (w896811 ι α) (N.w529293 _ (ih fun a => h (some a)) _ (h none)) using 1
    refine v747052.Sub.ext fun x => ?_
    rw [v747052.Sub.w336600, v747052.Sub.w509559, v747052.Sub.v089462, v747052.Sub.v089462, Option.forall, and_comm]
    rfl
private theorem w389060 (e : κ ≃ ι) (U : N.tov747052.Sub Unit) : (U.pow κ).v663963 (w996693 R e) = U.pow ι := by
  classical
  exact v747052.Sub.w485331 (w057119 e) U
private theorem w542991 (A : N.L Unit) : ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι := by
  have equiv : ∀ {α β : Type} [Fintype α] [Fintype β] (_ : α ≃ β),
      (∃ h : A.1.pow α ∈ N.L α, ∀ s, (N.shift s α ⟨A.1.pow α, h⟩).1 = (N.shift s Unit A).1.pow α) →
      ∃ h : A.1.pow β ∈ N.L β, ∀ s, (N.shift s β ⟨A.1.pow β, h⟩).1 = (N.shift s Unit A).1.pow β := by
    rintro α β _ _ e ⟨h, hs⟩
    refine ⟨w389060 e A.1 ▸ w966486 e h, fun s => ?_⟩
    have := w935887 s e ⟨_, h⟩
    simpa only [hs, w389060] using this
  refine Fintype.induction_empty_option (P := fun ι _ => ∃ h : A.1.pow ι ∈ N.L ι,
    ∀ s, (N.shift s ι ⟨A.1.pow ι, h⟩).1 = (N.shift s Unit A).1.pow ι) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact equiv e ih
  · refine ⟨?_, fun s => v747052.Sub.w791961 _ _⟩
    rw [v747052.Sub.w791961 (A.1.pow _) (N.o.pow _)]
    exact N.w217317 _
  · rintro α _ ⟨h, hs⟩
    refine equiv (Equiv.optionEquivSumPUnit.{0} α).symm ?_
    have e : ∀ U : N.tov747052.Sub Unit, U.pow (α ⊕ Unit) = (U.pow α).w530411 U := fun U => by
      rw [v747052.Sub.w016701, v747052.Sub.w972527]
    refine ⟨e A.1 ▸ N.w529293 _ h _ A.2, fun s => ?_⟩
    have := N.w131193 s ⟨_, h⟩ A
    simpa only [hs, e] using this
theorem v027533 {A : N.tov747052.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := (w542991 ⟨A, h⟩).1
end Laws
end w738040

end w357961
