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
  w911396 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A ⊓ B.v663963 t ∈ L ι
  w429455 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R),
    t * s = 1 → (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.v663963 s ∈ L κ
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
  w000929 : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R)
    (s : Matrix ι κ R) (h : t * s = 1) (A : L ι),
    (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.v663963 s
  w131193 : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, w529293 A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.w530411 (shift r κ B).1

namespace w738040
variable {R : Type} [CommRing R] (N : w738040.{u} R) (ι : Type) [Fintype ι]
def w907786 {ι : Type} [Fintype ι] (A : N.tov747052.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

theorem w464316 : N.w907786 (N.o.pow ι) = 0 := sub_self _
section Basic
variable {N ι} {A B : N.tov747052.Sub ι}

private theorem w854380 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩)
    (N.w668624 A (N.o.pow ι) B)

private theorem w790545 {D : N.tov747052.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι)
    (hD : D ∈ N.L ι) (h : D ≤ A) (h' : D ≤ B) :
    (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hI : A ⊓ B ∈ N.L ι := (N.L ι).infClosed hA hB
  have e1 := N.rel_add (le_inf h h') (inf_le_left : A ⊓ B ≤ A)
  have e2 := N.rel_add (le_inf h h') (inf_le_right : A ⊓ B ≤ B)
  rw [N.w961613] at e1
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm]; exact N.w961613 B A] at e2
  rw [e1, e2, ENNReal.toReal_add (w854380 hA hB) (w854380 hI hD),
    ENNReal.toReal_add (w854380 hB hA) (w854380 hI hD)]
  ring

private theorem w604455 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.w907786 A - N.w907786 B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have hO := N.w217317 ι
  have hD : A ⊓ B ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed ((N.L ι).infClosed hA hB) hO
  unfold w907786
  linarith [w790545 hA hO hD (inf_le_left.trans inf_le_left) inf_le_right,
    w790545 hB hO hD (inf_le_left.trans inf_le_right) inf_le_right,
    w790545 hA hB hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]

private theorem w360071 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.w907786 A - N.w907786 B = (N.rel A B).toReal := by
  rw [w604455 hA hB, N.w644840 h, ENNReal.toReal_zero, sub_zero]

private theorem w522324 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.w907786 A - N.w907786 B) := by
  rw [w360071 hA hB h, ENNReal.ofReal_toReal (w854380 hA hB)]

private theorem w535229 (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])

private theorem w674729 {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.w907786 (N.shift s ι A).1 = N.w907786 A.1 + s * Fintype.card ι := by
  obtain ⟨hle, hrel⟩ := N.w415033 s ι hs
  have h := w360071 (N.shift s ι ⟨_, N.w217317 ι⟩).2 (N.w217317 ι) hle
  rw [hrel, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 := w604455 (N.shift s ι A).2 (N.shift s ι ⟨_, N.w217317 ι⟩).2
  rw [N.w067730, N.w067730, ← w604455 A.2 (N.w217317 ι)] at h1
  linarith [w464316 N ι]
end Basic

variable {N ι} in
theorem w384816 (A B : N.L ι) :
    N.w907786 (A ⊔ B).1 + N.w907786 (A ⊓ B).1 = N.w907786 A.1 + N.w907786 B.1 := by
  have h1 := w360071 (A ⊔ B).2 A.2 (le_sup_left : A ≤ A ⊔ B)
  have h2 := w360071 B.2 (A ⊓ B).2 (inf_le_right : A ⊓ B ≤ B)
  erw [N.w190774, ← N.w961613 B.1, inf_comm] at h1
  linarith [h1.trans h2.symm]

theorem w391940 : StrictMono fun A : N.L ι => N.w907786 A.1 := by
  intro A B hAB
  have := ENNReal.toReal_pos (fun h0 => hAB.not_ge (N.strict h0)) (w854380 B.2 A.2)
  dsimp only
  linarith [w360071 B.2 A.2 hAB.le]

theorem w513480 (a : ℕ → N.L ι) (h : Monotone a)
    (hb : BddAbove (Set.range fun n => N.w907786 (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.w907786 (a n).1) atTop (𝓝 (N.w907786 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a n).1 (a 0).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.w907786 (a 0).1)) (iSup_le fun n =>
      (w522324 (a n).2 (a 0).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, w347809⟩ := N.complete.up (fun n => (a n).1) h hsup
  have w482950 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using w347809)
  refine ⟨⟨B, w482950⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.w907786 B)).sub
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp w347809) using 2
  · simp [← w360071 w482950 (a _).2 (N.strict (hB1 _))]
  · simp

theorem w003570 (a : ℕ → N.L ι) (h : Antitone a)
    (hb : BddBelow (Set.range fun n => N.w907786 (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.w907786 (a n).1) atTop (𝓝 (N.w907786 b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a 0).1 (a n).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.w907786 (a 0).1 - C)) (iSup_le fun n =>
      (w522324 (a 0).2 (a n).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, w347809⟩ := N.complete.down (fun n => (a n).1) h hsup
  have w482950 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using w347809)
  refine ⟨⟨B, w482950⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.w907786 B)).add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp w347809) using 2
  · simp [← w360071 (a _).2 w482950 (N.strict (hB1 _))]
  · simp

theorem w645241 (s : ℝ) (A : N.L ι) :
    N.w907786 (N.shift s ι A).1 = N.w907786 A.1 + s * Fintype.card ι := by
  rcases le_or_gt 0 s with hs | hs
  · exact w674729 hs A
  · have h := w674729 (neg_nonneg.2 hs.le) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, w535229] at h
    linarith

instance : w529494 (N.L ι) where
  val A := N.w907786 A.1
  w391512 := w384816
  strict := w391940 N ι
  up := w513480 N ι
  down := w003570 N ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  w439090 := w645241 N ι
  base := ⟨_, N.w217317 ι⟩
  w823633 := w464316 N ι
  w944690 s hs := (N.w415033 s ι hs).1

abbrev X := v887503 (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]

theorem w306537 (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := w854380 A.2 B.2

theorem w903916 (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (w919496.rel A B) :=
  (N.w961613 A.1 B.1).symm.trans (w522324 A.2 (A ⊓ B).2 inf_le_left)

theorem w585891 (A B : N.L ι) :
    N.w907786 A.1 - N.w907786 B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal := w604455 A.2 B.2

private theorem w453515 {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R}
    {p : Matrix κ ι R} {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1)
    (h₄ : p * j = 0) (X : N.tov747052.Sub ι) : (X.v663963 j).map j = X ⊓ v747052.Sub.v663963 p ⊥ := by
  rw [v747052.Sub.v116500, inf_comm]
  congr 1
  refine le_antisymm ?_ (v747052.Sub.v186788.2 fun x hx => ?_)
  · rw [v747052.Sub.w122697, v747052.Sub.v915491, h₄, v747052.Sub.v306500]
  · have hp : v089970 N.W p x = 0 := by simpa using v747052.Sub.v205885.1 hx
    refine v747052.Sub.v501117.2 ⟨v089970 N.W r x, by simp, ?_⟩
    simpa [w228837, w963817, hp] using   congrArg (fun t => v089970 N.W t x) h₃

private theorem w367053 [DecidableEq κ] {p : Matrix κ ι R} {s : Matrix ι κ R}
    (h : p * s = 1) (U : N.tov747052.Sub Unit) : (U.pow ι).map p = U.pow κ := by
  refine le_antisymm (v747052.Sub.v186788.2 fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
    rw [v747052.Sub.v998217] at hx ⊢
    refine fun k => ?_
    convert Submodule.sum_mem (t := Finset.univ) _ fun i _ => Submodule.smul_mem _ (p k i) (hx i)
      using 1
    funext u
    simp [w830422, Finset.sum_apply]
  · calc U.pow κ = ((U.pow κ).map s).map p := by rw [v747052.Sub.v708928, h, v747052.Sub.v117787]
      _ ≤ (U.pow ι).map p :=
        v747052.Sub.v146988 p (v747052.Sub.w122697.2 (v747052.Sub.w485331 h U).ge)

theorem w852024 {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (j : Matrix ι μ R) (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1)
    (h₂ : p * s = 1) (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.tov747052.Sub ι}
    (hA : A ∈ N.L ι) : N.w907786 A = N.w907786 (A.v663963 j) + N.w907786 (A.map p) := by
  have hO := N.w217317 ι
  have hD : A ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed hA hO
  have hj : ∀ {X}, X ∈ N.L ι → X.v663963 j ∈ N.L μ := fun hX => (N.map_mem' r j h₁).2 _ hX
  have hp : ∀ {X}, X ∈ N.L ι → X.map p ∈ N.L κ := fun hX => (N.map_mem' p s h₂).1 _ hX
  have key : ∀ {X}, X ∈ N.L ι → A ⊓ N.o.pow ι ≤ X → (N.rel X (A ⊓ N.o.pow ι)).toReal =
      (N.w907786 (X.map p) - N.w907786 ((A ⊓ N.o.pow ι).map p)) +
        (N.w907786 (X.v663963 j) - N.w907786 ((A ⊓ N.o.pow ι).v663963 j)) := by
    intro X hX hle
    rw [w360071 (hp hX) (hp hD) (v747052.Sub.v146988 p hle),
      w360071 (hj hX) (hj hD) (v747052.Sub.v698166 j hle),
      ← ENNReal.toReal_add (w854380 (hp hX) (hp hD)) (w854380 (hj hX) (hj hD)),
      N.w865360 p hle, ← w453515 h₃ h₄, N.v817723 j]
  have w450805 := key hO inf_le_right
  rw [w367053 h₂, v747052.Sub.w485331 h₁, w464316, w464316] at w450805
  linarith [w464316 N ι, key hA inf_le_left,
    (w604455 hA hO).trans (w790545 hA hO hD inf_le_left inf_le_right)]

private theorem w966486 (e : κ ≃ ι) {X : N.tov747052.Sub κ} (hX : X ∈ N.L κ) :
    X.v663963 (w996693 R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' (w996693 R e.symm) (w996693 R e)
    (by rw [w970506, Equiv.self_comp_symm, w382120])).2 X hX

private theorem w147796 {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (h : ∀ A : J → N.tov747052.Sub ι, (∀ j, A j ∈ N.L ι) → v747052.Sub.v361912 A ∈ N.L (ι × J))
    (A : J' → N.tov747052.Sub ι) (hA : ∀ j, A j ∈ N.L ι) : v747052.Sub.v361912 A ∈ N.L (ι × J') := by
  convert w966486 ((Equiv.refl ι).prodCongr e) (h (A ∘ e) fun j => hA (e j)) using 1
  ext x
  simp [v747052.Sub.v089462, Function.comp_def, e.forall_congr_left]

private theorem w474549 {J : Type} [Fintype J]
    (h : ∀ A : J → N.tov747052.Sub ι, (∀ j, A j ∈ N.L ι) → v747052.Sub.v361912 A ∈ N.L (ι × J))
    (A : Option J → N.tov747052.Sub ι) (hA : ∀ j, A j ∈ N.L ι) :
    v747052.Sub.v361912 A ∈ N.L (ι × Option J) := by
  convert w966486 (((Equiv.refl ι).prodCongr (Equiv.optionEquivSumPUnit.{0} J)).trans
    ((Equiv.prodSumDistrib ι J PUnit).trans ((Equiv.refl _).sumCongr (Equiv.prodPUnit ι)))).symm
    (N.w529293 _ (h (A ∘ some) fun j => hA _) _ (hA none)) using 1
  ext x
  rw [v747052.Sub.v089462, v747052.Sub.w336600, v747052.Sub.w509559, v747052.Sub.v089462]
  simp [Option.forall, and_comm]

theorem w760036 {J : Type} [Fintype J] {A : J → N.tov747052.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    v747052.Sub.v361912 A ∈ N.L (ι × J) := by
  refine Fintype.induction_empty_option (P := fun J [Fintype J] => ∀ A : J → N.tov747052.Sub ι,
    (∀ j, A j ∈ N.L ι) → v747052.Sub.v361912 A ∈ N.L (ι × J)) ?_ ?_ (fun _ => w474549) J A h
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    exact w147796 e h
  · intro A _
    convert N.w217317 (ι × PEmpty) using 1
    ext x
    simp [Subsingleton.elim x 0, zero_mem]

theorem v027533 {A : N.tov747052.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := by
  convert w966486 (Equiv.punitProd ι) (w760036 (J := ι) fun _ => h) using 1
  ext x
  rw [v747052.Sub.v998217, v747052.Sub.w336600, v747052.Sub.v089462]
  rfl
end Laws
end w738040

end w357961
