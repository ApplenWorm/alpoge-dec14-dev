module

public import P.M58773
public import P.M77173
import P.M72843

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967
open w421218

theorem w022349 (T k : ℕ) (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv]
    (w513829 : card J ≤ 2 ^ k) :
    w777142 (card Q * card J * (card Kv + 2 * k + 3)) 0
      (card Q * card J * (card Kv + 2 * k + 2))
      (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
      (w489190 (Q := Q) (J := J) (w613442 := Unit ⊕ w613442) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, hA, hL, hs, e⟩ := w109154 (w613442 := w613442) (Kv := Kv) w513829
  exact ((w333211.v227210 Q ⟨A, _, L, fun z i => z (r i), hA, hL, hs, fun i => Comp.w843220.v910903 _, e⟩).w104874
    T).mono (mul_assoc ..).ge le_rfl (mul_assoc ..).ge

private lemma w355977 {G β L n d b τ₁ τ₂ : ℕ} (w400965 : 0 < G) (w564077 : 0 < β) (n0 : 0 < n)
    (w763331 : 0 < L * d) (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) +
        L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤
      10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; simp at w763331)
  have hd := (Nat.le_mul_of_pos_left d hL).trans hb
  have hU : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ w564077
  simp only [show ∀ x, G * (n * β * x) = G * n * β * x from fun x => by ring]
  generalize hw : b + τ₁ + τ₂ = w
  have P : 0 < G * n * β * w := Nat.mul_pos (by positivity) (by omega)
  generalize G * n * β = V at hU P ⊢
  have w456038 : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := Nat.mul_le_mul_left _ (by omega)
  have w475049 : G * n * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := Nat.mul_le_mul hU (by omega)
  have w303567 : V * (2 * b + τ₁) ≤ V * (3 * w) := Nat.mul_le_mul_left _ (by omega)
  have w824431 : G * n * τ₂ ≤ V * w := Nat.mul_le_mul hU (by omega)
  constructor <;> nlinarith [Nat.mul_le_mul_left L (add_le_add w456038 w475049),
    Nat.mul_le_mul_left L (add_le_add w303567 w824431), Nat.mul_le_mul_left L P]

theorem w858273 {T G β L B n d b τ₁ τ₂ : ℕ} (Q J w613442 Kv : Type) [Fintype Q] [Fintype J]
    [Fintype w613442] [Fintype Kv] (w400965 : 0 < G) (w564077 : 0 < β) (w858269 : 0 < B) (w513829 : card J ≤ G * B * β)
    (w573381 : card w613442 + card Kv + 1 ≤ L * d) (hb : L * d + card w613442 + card Kv + 1 ≤ b)
    (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    w777142 (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂))
      (w489190 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
      (both
        (w034797 (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (w613442 := Fin τ₁) (Kv := Fin b))
        (w034797 (Q := Q × Fin L) (J := Fin (2 * (G * n))) (w613442 := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain _ | G := G; · omega
  obtain _ | β := β; · omega
  obtain _ | B := B; · omega
  have w601501 := w355977 (L := L) (n := n) (b := b) (d := d) (τ₁ := τ₁) (τ₂ := τ₂) w400965 w564077
    (by omega) (by omega) (by omega)
  have H := ((w487573 (J := J) (w613442 := w613442) (Kv := Kv) (L := L) (B := B) (w404475 b d h1)
    (w404475 ((β + 1) * b) d h2) w513829 (by omega) (by omega) hn).v227210 Q).target
    (fun y k => y (Sum.elim (fun p => (p.1.1, p.1.2.1, .inl (p.1.2.2, p.2)))
      (fun p => (p.1.1, p.1.2, .inr p.2)) k)) (fun _ => Comp.w843220.v910903 _)
    (g' := v908891
      (w278476 (Q × Fin L × Fin (G + 1))
        (w682678 (J := Fin (2 * (n * (β + 1)))) (w613442 := Fin τ₁) (Kv := Fin b)))
      (w278476 (Q × Fin L)
        (w682678 (J := Fin (2 * ((G + 1) * n))) (w613442 := Fin τ₂) (Kv := Fin ((β + 1) * b)))))
    fun y => by simp [w278476, v908891, prod_mul_distrib, Fintype.prod_prod_type]
  refine w777142.mono ?_ ((Nat.mul_le_mul_left (card Q) w601501.1).trans_eq (by ring)) le_rfl
    ((Nat.mul_le_mul_left (card Q) w601501.2).trans_eq (by ring))
  obtain ⟨A, _, L', r, hA, hL, hs, hr, e⟩ := H.w104874 T
  exact ⟨A, _, L', r, hA, hL, hs, hr, fun x =>
    (e x).trans (by simp only [both, w034797, v908891, w278476, prod_mul_distrib])⟩

end
end w357961.v810778
