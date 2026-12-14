module
public import P.M69832
public import P.M78429

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open w439130.V.w618655 w439130.w364882

theorem w524064 {g M s s' : ℕ} (hs : s ≤ s') (h : w031002 g M s) : w031002 g M s' := by
  have hb : ∀ {ι D : Type} {H : Set D} {F : ι → D → ℂ}, w371575 s H F → w371575 s' H F :=
    fun ⟨P, hP, hB, w573381⟩ => ⟨P, hP, ⟨hB.1.trans hs, hB.2.trans (Nat.pow_le_pow_right two_pos hs)⟩, w573381⟩
  exact ⟨fun a f => hb (h.1 a f), fun f f' => hb (h.2.1 f f'), fun E f => hb (h.2.2.1 E f),
    fun f c => hb (h.2.2.2 f c)⟩

theorem w812607 (hT : v483322) (R : ℕ → ℕ) :
    w767388 fun b => w832872 b + ∑ j ∈ Finset.range (b + 1), R j := by
  refine ⟨fun a b hab => Nat.add_le_add (hT.2.1.1 hab) ?_, fun b => (hT.2.1.2 b).trans (Nat.le_add_right _ _)⟩
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem w820225 (hT : v483322) (w513829 : w011933) {R : ℕ → ℕ} (hR : Computable R) :
    Computable (w610434 R) := by
  have hsum : Computable fun b => ∑ j ∈ Finset.range (b + 1), R j := by
    have h := Computable.nat_rec (f := fun b : ℕ => b) (g := fun _ => R 0)
      (h := fun _ (p : ℕ × ℕ) => p.2 + R (p.1 + 1)) Computable.id (Computable.const _)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hR.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))
    refine h.of_eq fun b => ?_
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ← ih]
  have h₀ : Computable fun b => w832872 b + ∑ j ∈ Finset.range (b + 1), R j :=
    Primrec.nat_add.to_comp.comp hT.2.2.1 hsum
  rw [w610434, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  exact w513829 _ (w513829 _ (w513829 _ h₀))

theorem w745871 (hT : v483322) (w513829 : w011933) (w291879 : w231086)
    (w990265 : w288960) (hpres : w277221) (w286148 : w215089) (hcone : w899673) (w307406 : w289503)
    (w887369 : w258784) (w114966 : w184368) (w274414 : v472481) (hbelow : w321922) : w272523 := by
  intro M₁ M₂ R hL hR
  refine ⟨?_, w820225 hT w513829⟩
  have h₀ := w812607 hT R
  have hR₀ : ∀ j, R j ≤ (fun b => w832872 b + ∑ i ∈ Finset.range (b + 1), R i) j := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
      (Nat.le_add_left _ _)
  have hT₀ : ∀ j, w832872 j ≤ (fun b => w832872 b + ∑ i ∈ Finset.range (b + 1), R i) j := fun _ =>
    Nat.le_add_right _ _
  unfold w610434
  generalize (fun b => w832872 b + ∑ i ∈ Finset.range (b + 1), R i) = G₀ at h₀ hR₀ hT₀ ⊢
  have hH := h₀.w126701
  have w344057 : ∀ G', (∀ b, G₀ b ≤ G' b) → w247482 G' := fun G' h => hT.2.2.2.2 G' fun b => (hT₀ b).trans (h b)
  have tt : w855058 (w126701 G₀)^[99 ^ 0] w247482 := fun G' h => w344057 G' fun b => (h₀.w464388 b).trans (by simpa using h b)
  have va : w855058 (w126701 G₀)^[99 ^ 0] w140969 :=
    fun G' h => w307406 _ G' ⟨h₀, fun b => by simpa using h b⟩ (w344057 _ fun _ => le_rfl)
  have fa := hH.w858901 0 fun _ h => w887369 _ _ h (tt.at hH 0) (va.at hH 0)
  have pa := hH.w858901 0 fun _ h => w286148 _ _ h (tt.at hH 0)
  have fn := hH.w858901 1 fun _ h => w990265 _ _ h
  have pr := hH.w858901 1 fun _ h => hpres w291879 _ _ h (tt.at hH 1)
  have co := hH.w858901 1 fun _ h => hcone _ _ h (tt.at hH 1) (pa.at hH 1)
  have w302158 := hH.w858901 1 fun _ h => w114966 _ _ h (tt.at hH 1) (fa.at hH 1)
  have hle : ∀ b, G₀ b ≤ (w126701 G₀)^[99 ^ 2] b := fun b => by
    have h := hH.w324033 (i := 1) (j := 99 ^ 2) (b := b) (b' := b) (by norm_num) le_rfl
    rw [Function.iterate_one] at h
    exact (h₀.w464388 b).trans h
  have re : w475963 M₂ (w126701 G₀)^[99 ^ 2] := fun g =>
    ⟨(hR g).1, fun M hM hd => w524064 ((hR₀ _).trans (hle _)) ((hR g).2 M hM hd)⟩
  have li : Lift (w126701 G₀)^[99 ^ 2] (w126701^[3] G₀) := hH.w059522 2 fun b =>
    (hH.w111181 (i := 3) (by norm_num) b).trans
      (by simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h₀.w375972 2 1 b)
  exact hbelow w274414 M₁ M₂ _ _ li hL re (fn.at hH 2) (pr.at hH 2) (co.at hH 2) (w302158.at hH 2)

end w439130.w611278.w808686
