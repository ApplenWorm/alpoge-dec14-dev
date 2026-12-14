module
public import P.M77574
public import P.M33568

@[expose] public section

namespace w357961.v810778.v155653
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section

lemma w709940 {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b (Nat.div_pos h hb)
  nlinarith

lemma w352737 {K x C C₀ C₀' β w h w417231 : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ w417231)
    (h1 : 256 * C * h ≤ C₀ * (w417231 * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (w471669 K (x + 1) C₀ C₀' β w).w077896 h (C * w417231) (w417231 / (8 * (x + 2))) := by
  have hx : 8 * (x + 2) ≤ w417231 := hC.trans hN
  have hσ := w709940 (a := w417231) (b := 8 * (x + 2)) (by omega) hx
  have w491196 : 1 + 4 * (x + 1) * C ≤ C ^ 2 := by
    have := Nat.mul_le_mul_right C hC
    nlinarith
  have w821773 : 16 ≤ C := by omega
  have w819175 : 32 ≤ C₀ * w := by
    have : 512 ≤ 512 * C ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)
    exact (show 32 ≤ C₀ by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have w630840 : 32 ≤ C₀' * w := by
    have hp : 0 < C ^ 2 * (x + 2) * (C₀ + β) := Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) (by omega)) (by omega)
    have he : 256 * C ^ 2 * (x + 2) * (C₀ + β) = 256 * (C ^ 2 * (x + 2) * (C₀ + β)) := by ring
    exact (show 32 ≤ C₀' by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have hE := w709940 (a := C₀ * w) (b := 32) (by norm_num) w819175
  have w512847 := w709940 (a := C₀' * w) (b := 32) (by norm_num) w630840
  simp only [w049791.w077896, w471669]
  generalize w417231 / (8 * (x + 2)) = σ at hσ ⊢
  generalize C₀ * w / 32 = E at hE ⊢
  generalize C₀' * w / 32 = Z at w512847 ⊢
  constructor
  · have key : 2048 * (x + 2) * (h + 2 * (C * w417231)) ≤ 2048 * (x + 2) * (E * σ) :=
      calc 2048 * (x + 2) * (h + 2 * (C * w417231)) = 2048 * (x + 2) * h + 4096 * (x + 2) * (C * w417231) := by ring
        _ ≤ 256 * C * h + 512 * C * (C * w417231) :=
          Nat.add_le_add (Nat.mul_le_mul_right h (by omega)) (Nat.mul_le_mul_right _ (by omega))
        _ ≤ C₀ * (w417231 * w) + C₀ * w417231 * w := by
          refine Nat.add_le_add h1 ?_
          calc 512 * C * (C * w417231) = 512 * C ^ 2 * w417231 := by ring
            _ ≤ C₀ * w417231 := Nat.mul_le_mul_right w417231 h2
            _ ≤ C₀ * w417231 * w := Nat.le_mul_of_pos_right _ hw
        _ = C₀ * w * w417231 * 2 := by ring
        _ ≤ 2 * 32 * E * (2 * (8 * (x + 2)) * σ) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hE hσ)
        _ = 2048 * (x + 2) * (E * σ) := by ring
    exact Nat.le_of_mul_le_mul_left key (by omega)
  · have w258653 : C ^ 2 * ((C₀ + β) * w * w417231) ≤ 4 * (Z * σ) := by
      have key : 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * w417231)) ≤ 256 * (x + 2) * (4 * (Z * σ)) :=
        calc 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * w417231)) = 256 * C ^ 2 * (x + 2) * (C₀ + β) * (w * w417231) := by ring
          _ ≤ C₀' * (w * w417231) := Nat.mul_le_mul_right _ h3
          _ = C₀' * w * w417231 := by ring
          _ ≤ 2 * 32 * Z * (2 * (8 * (x + 2)) * σ) := Nat.mul_le_mul w512847 hσ
          _ = 256 * (x + 2) * (4 * (Z * σ)) := by ring
      exact Nat.le_of_mul_le_mul_left key (by omega)
    have key : 4 * (h + (C₀ + β) * (x + 1) * w * (C * w417231)) ≤ 4 * (Z * σ) :=
      calc 4 * (h + (C₀ + β) * (x + 1) * w * (C * w417231))
          = 4 * h + 4 * (x + 1) * C * ((C₀ + β) * w * w417231) := by ring
        _ ≤ (C₀ + β) * w * w417231 + 4 * (x + 1) * C * ((C₀ + β) * w * w417231) := by
          refine Nat.add_le_add_right ?_ _
          calc 4 * h ≤ 256 * C * h := Nat.mul_le_mul_right h (by omega)
            _ ≤ C₀ * (w417231 * w) := h1
            _ ≤ (C₀ + β) * (w417231 * w) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            _ = (C₀ + β) * w * w417231 := by ring
        _ = (1 + 4 * (x + 1) * C) * ((C₀ + β) * w * w417231) := by ring
        _ ≤ C ^ 2 * ((C₀ + β) * w * w417231) := Nat.mul_le_mul_right _ w491196
        _ ≤ 4 * (Z * σ) := w258653
    exact Nat.le_of_mul_le_mul_left key (by omega)

lemma w892574 [Val] {D i x w s s' : ℕ} {p : w049791} (h : w456176 D i p x w s) (e : s ≤ s') : w456176 D i p x w s' := by
  obtain ⟨A, h1, h2, h3⟩ := h
  refine ⟨A, fun b => w550935 (h1 b) e, fun b y => ⟨(h2 b y).1, (h2 b y).2.trans ?_⟩, h3⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma w759721 [Val] {T : ℕ} {Q J w613442 Kv w730184 : Type} [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv] [Fintype w730184]
    {w196953 : Frame} {h i : ℕ} {p : w926654} (w573381 : card Kv ≤ card w730184)
    (H : Box w196953 h i p (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := w730184))) :
    Box w196953 h i p (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le w573381
  let r : (Q × J × ((Bool ⊕ w613442) ⊕ Kv) → F) → Q × J × ((Bool ⊕ w613442) ⊕ w730184) → F := fun y c =>
    Sum.elim (fun t => y (c.1, c.2.1, .inl t))
      (fun k' => (Function.partialInv e k').elim 0 fun k => y (c.1, c.2.1, .inr k)) c.2.2
  have hr : ∀ c, w843220 (r · c) := by
    rintro ⟨q, j, t | k'⟩
    · exact ⟨(q, j, .inl t), id, fun _ => rfl⟩
    · cases hk : Function.partialInv e k' with
      | none => exact ⟨(q, j, .inl (.inl true)), fun _ => 0, fun y => by simp [r, hk]⟩
      | some k => exact ⟨(q, j, .inr k), id, fun y => by simp [r, hk]⟩
  have H' := Box.use (w777142.comp r hr) H
  have hp : p + (⟨0, 0, 0 + 0, 0, 0⟩ : w926654) = p := by cases p; rfl
  rw [hp] at H'
  refine Box.congr H' fun x => ?_
  simp only [w034797]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_
  simp only [w682678]
  congr 1
  apply propext
  refine and_congr Iff.rfl (forall₂_congr fun a b => imp_congr_right fun _ => ?_)
  constructor
  · intro H k'
    cases hk : Function.partialInv e k' with
    | none => simp [r, hk]
    | some k => simp [r, hk, H]
  · intro H k
    simpa [r, Function.partialInv_left e.injective] using H (e k)

lemma w984360 (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨b₀, hb⟩ := @w465553 Val.v509967 (64 * l ^ 2 + 6) (6 * e)
  have ht : b₀ ≤ max b₀ 1 := le_max_left _ _
  have w038255 : 1 ≤ max b₀ 1 := le_max_right _ _
  generalize max b₀ 1 = t at ht w038255
  refine ⟨2 ^ t, 2 * t + 5, ?_, ?_⟩
  · have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 2 ^ (2 * t + 5) = (2 ^ t) ^ 2 * 32 := by rw [pow_add, pow_mul']; norm_num
    rw [h2]
    nlinarith
  · have hk : 6 * t ≤ (64 * l ^ 2 + 6) * t := Nat.mul_le_mul_right t (by omega)
    have hk' : 64 * l ^ 2 ≤ (64 * l ^ 2 + 6) * t := by nlinarith
    calc (64 * l ^ 2 * (2 * t + 5 + 1) ^ 5) ^ e
        ≤ (((64 * l ^ 2 + 6) * t + 2) ^ 6) ^ e := by
          refine Nat.pow_le_pow_left ?_ e
          rw [pow_succ' _ 5]
          exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 5)
      _ = ((64 * l ^ 2 + 6) * t + 2) ^ (6 * e) := by rw [← pow_mul]
      _ ≤ 2 ^ t := hb t ht

lemma v032406 {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have hk : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hW
  rw [pow_succ] at h2
  have h3 : T + 1 ≤ W := by
    generalize 2 ^ (T / 2) = P at hk h2
    omega
  have h4 : T + 1 ≤ 2 * u := by omega
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul h3 h4
    _ = 2 * (W * u) := by ring

lemma w399494 {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  subst hU
  have hs1 : 1 ≤ s := hw.trans hs
  have f1 := Nat.mul_le_mul_left (W * N * E) hs
  have f2 := Nat.mul_le_mul_left (W * N * (E * R)) hs1
  have w207706 := Nat.mul_le_mul_left (W * N * E) hs1
  have w816711 := Nat.mul_le_mul_left (W * N * B) hs
  have w337210 := Nat.mul_le_mul_left (W * N) hs
  have w182488 := Nat.mul_le_mul_right (W * N * s) hC
  constructor <;> nlinarith

end
end w357961.v810778.v155653
