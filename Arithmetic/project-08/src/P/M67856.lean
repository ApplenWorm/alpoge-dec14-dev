module

public import P.M61141
public import Q.M63675
import P.M66534
import P.M13892

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open w162142

private def w892097 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H) (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, o097893 fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, o097893 (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * o097893 (pos m · = v) ^ 2 ≤ 1000 * ∑ u, o097893 (loc · = u) ^ 2 + c₀

private lemma w435072 {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → v188849 k) (m c₀ : ℕ), w892097 g m c₀ := by
  obtain ⟨g, m, c₀, h⟩ := @w983227.v132757 ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, c₀, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := h E loc
  simp only [← w831099] at load top
  refine ⟨pos, mv, start, step, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 load
  · simpa using top v

private lemma w299879 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {g : G → H} {m c₀ : ℕ}
    (hb : w892097 g m c₀) {C d β ld : ℕ} (hβ : 0 < β) (hC : ld * d ≤ C * β) :
    w056596 (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  obtain ⟨h, hh⟩ : ∃ h, h = card H := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (h * h) + h * β := ⟨_, rfl⟩
  refine ⟨(8 * m + 9) + h * (t + 2) + (2 * c₀ + C ^ 2 * (2 * c₀ + 2 * (h * t ^ 2))), fun J _ a b => ?_⟩
  obtain ⟨pos, mv, start, step, load, top⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  obtain ⟨c, hc⟩ := w732303 (pos m)
  obtain ⟨v, -, w573381⟩ := exists_max_image univ (fun v => o097893 (pos m · = v)) univ_nonempty
  obtain ⟨r, r₁, r₂⟩ := w063026 (o097893 (pos m · = v) + 2 * (h * h)) h0 hβ
  rw [add_assoc, ← ht] at r₂
  rw [← hh] at hc top
  obtain ⟨s, inj, hs⟩ := v135461 (p := pos m) (c := fun e => c e.1) (r := r) (β := β) fun u w =>
    Nat.le_of_mul_le_mul_left ((hc u w).trans ((Nat.add_le_add_right (w573381 u (mem_univ _)) _).trans r₁)) h0
  have w076362 : ∀ p : J × Bool → Prop, o097893 p ≤ 2 * card J := fun p => (card_le_univ _).trans (by simp [mul_comm])
  have cells : h * (h * (r * β)) ≤ h * (t + 2) * (card J + 1) := by
    have := w076362 (pos m · = v)
    rw [mul_assoc h (t + 2)]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine ⟨r, fun p => ∑ i : Fin m, o097893 fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_, ?_,
    fun 𝓦 Λ cl w995636 => ?_⟩
  ·
    have : r ≤ h * (h * (r * β)) := (Nat.le_mul_of_pos_right r hβ).trans
      ((Nat.le_mul_of_pos_left _ h0).trans (Nat.le_mul_of_pos_left _ h0))
    simp only [add_mul _ _ (card J + 1)]
    omega
  ·
    have : ∑ i : Fin m, o097893 (fun e => pos i e = p.1 ∧ mv i e = some p.2) ≤ (8 * m + 9) * (card J + 1) := by
      refine (sum_le_card_nsmul _ _ _ fun _ _ => w076362 _).trans ?_
      rw [card_univ, Fintype.card_fin, smul_eq_mul]
      nlinarith
    simp only [add_mul _ _ (card J + 1)] at this ⊢
    omega
  ·
    have w353121 := w958128 hC r₂
    have hQ := w161869 a b
    have w573381 := top v
    rw [← hh]
    generalize ∑ u, o097893 (a · = u) ^ 2 + ∑ u, o097893 (b · = u) ^ 2 = Z at *
    have := Nat.mul_le_mul_left (C ^ 2) (by omega : 2 * (h * o097893 (pos m · = v) ^ 2) + 2 * (h * t ^ 2) ≤
      4000 * Z + (2 * c₀ + 2 * (h * t ^ 2)))
    rw [mul_add _ (4000 * Z)] at this
    rw [add_mul, mul_assoc (C ^ 2)]
    dsimp only
    omega
  ·
    obtain ⟨f, hf, value⟩ := w136267 (start ▸ w649264 (𝓦 := 𝓦) g step m) inj hs cl w995636
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, value⟩
    have : (4 * m + 3) * (card J * 2) + 3 * card J ≤ (8 * m + 9) * (card J + 1) := by nlinarith
    simp only [← hh, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, add_mul _ _ (card J + 1)] at this ⊢
    omega

theorem w903956 : w162142 := by
  refine fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => ?_⟩
  obtain ⟨g, m, c₀, hb⟩ := w435072 hk
  exact ⟨_, w299879 hb hβ hC⟩

end
end w357961.v810778.v900361
