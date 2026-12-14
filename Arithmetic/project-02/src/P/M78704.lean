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

theorem w022349 (T k : ℕ) (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv] (w513829 : card J ≤ 2 ^ k) :
    w777142 (card Q * card J * (card Kv + 2 * k + 3)) 0 (card Q * card J * (card Kv + 2 * k + 2))
      (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
      (w489190 (Q := Q) (J := J) (w613442 := Unit ⊕ w613442) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, h1, h2, h3, h4⟩ := w109154 (J := J) (w613442 := w613442) (Kv := Kv) w513829
  have H : w333211 _ _ w682678 v648205 := ⟨A, _, L, fun x i => x (r i), h1, h2, h3, fun _ => .v910903 _, h4⟩
  rw [mul_assoc, mul_assoc]
  exact (H.v227210 Q).w104874 T

private lemma w355977 {G β L n d b τ₁ τ₂ : ℕ} (w400965 : 0 < G) (w564077 : 0 < β) (n0 : 0 < n) (w763331 : 0 < L * d)
    (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) + L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤ 10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have L1 : 0 < L := Nat.pos_of_mul_pos_right w763331
  have d1 : d ≤ b := (Nat.le_mul_of_pos_left d L1).trans hb
  have w747348 : 0 < b := by omega
  have v1 : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ w564077
  have v0 : 0 < G * n * β := by positivity
  have e : ∀ t, G * (n * β * t) = G * n * β * t := fun t => by ring
  rw [e, e]
  generalize G * n * β = V at *
  generalize G * n = U at *
  obtain ⟨w, hw⟩ : ∃ w, w = b + τ₁ + τ₂ := ⟨_, rfl⟩
  have w450000 : 1 ≤ V * w := Nat.mul_pos v0 (by omega)
  have w456038 : V * b ≤ V * w := by gcongr; omega
  have w475049 : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := by gcongr; omega
  have w303567 : U * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := by gcongr; omega
  have w824431 : V * τ₁ ≤ V * w := by gcongr; omega
  have w353047 : U * τ₂ ≤ V * w := by gcongr; omega
  have w629055 : V * w ≤ L * (V * w) := Nat.le_mul_of_pos_left _ L1
  have w839076 := Nat.mul_le_mul_left L (show V * (5 * (d + τ₁) + 3) + U * (5 * (d + τ₂) + 3) ≤ 16 * (V * w) by linarith)
  have w670006 := Nat.mul_le_mul_left L (show 2 * (V * b) + (V * τ₁ + U * τ₂) ≤ 4 * (V * w) by linarith)
  rw [← hw]
  exact ⟨by linarith, by linarith⟩

theorem w858273 {T G β L B n d b τ₁ τ₂ : ℕ} (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv]
    (w400965 : 0 < G) (w564077 : 0 < β) (w858269 : 0 < B) (w513829 : card J ≤ G * B * β) (w573381 : card w613442 + card Kv + 1 ≤ L * d)
    (hb : L * d + card w613442 + card Kv + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    w777142 (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂)) (w489190 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
      (both (w034797 (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (w613442 := Fin τ₁) (Kv := Fin b))
        (w034797 (Q := Q × Fin L) (J := Fin (2 * (G * n))) (w613442 := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain ⟨G, rfl⟩ := Nat.exists_eq_add_one.2 w400965
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_one.2 w564077
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 w858269
  have H := (w487573 (J := J) (w613442 := w613442) (Kv := Kv) (w404475 b d h1) (w404475 ((β + 1) * b) d h2) w513829 (by omega)
    (by omega) hn).v227210 Q
  have H' := H.target (g' := v908891 (w278476 Q (w278476 (Fin L) (w278476 (Fin (G + 1)) w682678))) (w278476 Q (w278476 (Fin L) w682678)))
    (fun y k => y (k.elim (fun k => (k.1, k.2.1, .inl k.2.2)) fun k => (k.1, k.2.1, .inr k.2.2))) (fun _ => .v910903 _)
    fun y => by simp only [v908891, w278476, prod_mul_distrib, Sum.elim_inl, Sum.elim_inr]
  have H'' := H'.target (g' := v908891 (w278476 (Q × Fin L × Fin (G + 1)) w682678) (w278476 (Q × Fin L) w682678))
    (fun y k => y (k.map (fun k => (k.1.1, k.1.2.1, k.1.2.2, k.2)) fun k => (k.1.1, k.1.2, k.2))) (fun _ => .v910903 _)
    fun y => by simp only [v908891, w278476, Fintype.prod_prod_type, Sum.map_inl, Sum.map_inr]
  obtain ⟨c1, c2⟩ := w355977 (τ₁ := τ₁) (τ₂ := τ₂) w400965 w564077 (show 0 < n by omega)
    (show 0 < L * d by omega) (show L * d ≤ b by omega)
  have C := (H''.mono (Nat.mul_le_mul_left _ c1) (Nat.mul_le_mul_left _ c2)).w104874 T
  simp only [v908891, prod_mul_distrib] at C
  exact C.mono (le_of_eq (by ring)) le_rfl (le_of_eq (by ring))

end
end w357961.v810778
