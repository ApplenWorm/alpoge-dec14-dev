module

public import P.M24752
public import P.M81766
public import P.M48652

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w886351

open w883580 w357961 w357961.w080701 w903466 w357961.w080701.w063112

theorem w236504 {Γ : Type} [Fintype Γ] {q d s : ℕ} [NeZero q] [NeZero d] [NeZero s] (w877104 : d ≤ q)
    (hs : s = q / d) {B : w131897 → Γ} {X : w131897 → ZMod q} (hBX : w369767 (v908891 B X)) :
    ∃ X' : w131897 → ZMod (d * s), w369767 (v908891 B X') ∧ v780494 (fun o => w136914 X o ≠ w136914 X' o) ≤ (d : ℝ) / q := by
  classical
  have w502324 : d * s ≤ q := by rw [hs]; exact Nat.mul_div_le q d
  have w035530 : q - d * s ≤ d := by
    rw [hs]
    have h1 := Nat.div_add_mod q d
    have h2 := Nat.mod_lt q (Nat.pos_of_ne_zero (NeZero.ne d))
    have h3 : d * (q / d) ≤ q := Nat.mul_div_le q d
    omega
  let φ : ZMod q × ZMod (d * s) → ZMod (d * s) × ZMod q := fun p =>
    if p.1.val < d * s then (((p.1.val : ℕ) : ZMod (d * s)), ((p.2.val : ℕ) : ZMod q)) else (p.2, p.1)
  have hinj : Function.Injective φ := by
    rintro ⟨x1, e1⟩ ⟨w838305, e2⟩ h
    have he1 : e1.val < q := lt_of_lt_of_le (ZMod.val_lt e1) w502324
    have w441559 : e2.val < q := lt_of_lt_of_le (ZMod.val_lt e2) w502324
    simp only [φ] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      have ha' := congrArg ZMod.val ha
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at ha'
      rw [ZMod.val_natCast_of_lt he1, ZMod.val_natCast_of_lt w441559] at hb'
      exact Prod.ext (ZMod.val_injective q ha') (ZMod.val_injective _ hb')
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt he1] at hb'
      have := ZMod.val_lt e1
      omega
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt w441559] at hb'
      have := ZMod.val_lt e2
      omega
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext hb ha
  have hcard : Fintype.card (ZMod q × ZMod (d * s)) = Fintype.card (ZMod (d * s) × ZMod q) := by
    simp only [Fintype.card_prod, ZMod.card, mul_comm]
  let w953518 := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩)
  obtain ⟨E, hE, w952469⟩ := w264918 (ZMod (d * s)) (Z := v908891 B X) hBX.1
  have w015004 : w369767 (v908891 (v908891 B X) E) := w250976.2 ⟨hBX, hE, w952469.symm⟩
  let Ψ : (Γ × ZMod q) × ZMod (d * s) ≃ (Γ × ZMod (d * s)) × ZMod q :=
    ((Equiv.prodAssoc Γ (ZMod q) (ZMod (d * s))).trans (Equiv.prodCongr (Equiv.refl Γ) w953518)).trans
      (Equiv.prodAssoc Γ (ZMod (d * s)) (ZMod q)).symm
  have hΨ := w523873 w015004 Ψ
  refine ⟨fun o => (φ (X o, E o)).1, ?_, ?_⟩
  · have h2 : w369767 (v908891 (v908891 B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) := by
      have heq : (v908891 (v908891 B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) =
          fun ω => Ψ (v908891 (v908891 B X) E ω) := by
        funext ω
        first | rfl | simp [pair, Ψ, w953518]
      rw [heq]; exact hΨ
    exact w812984 h2
  · have himp : ∀ o, w136914 X o ≠ w136914 (fun o => (φ (X o, E o)).1) o → d * s ≤ (X o).val := by
      intro o h
      by_contra hlt
      push_neg at hlt
      apply h
      simp only [w136914, φ, if_pos hlt]
      rw [ZMod.val_natCast_of_lt hlt]
    refine le_trans (w883580.w612694 himp) ?_
    have w815779 := w949131 hBX
    have hc := w883580.w196986.w645179 w815779 (fun x : ZMod q => d * s ≤ x.val) d (by
      intro _
      calc (Finset.univ.filter fun x : ZMod q => d * s ≤ x.val).card
          ≤ (Finset.Ico (d * s) q).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_)
              (fun b _ b' _ h => ZMod.val_injective q h)
            have hb' := (Finset.mem_filter.1 hb).2
            have hlt := ZMod.val_lt b
            simp only [Finset.coe_Ico, Set.mem_Ico]
            omega
        _ = q - d * s := Nat.card_Ico _ _
        _ ≤ d := w035530)
    rwa [ZMod.card] at hc

end w920300.v476208.w886351
