module

public import P.M57599
public import P.M78704

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace w147677

def w601501 (K E Y : ℕ) : w926654 := ⟨E, K * Y, K * Y, 0, Y⟩

section w399494
variable (p q : w926654)
@[simp] lemma w223006 : (p + q).f670928 = p.f670928 + q.f670928 := rfl
@[simp] lemma w439400 : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma w583800 : (p + q).s = p.s + q.s := rfl
@[simp] lemma w755129 : (p + q).α = p.α + q.α := rfl
@[simp] lemma w870888 : (p + q).S = p.S + q.S := rfl
end w399494

lemma w831214 {w196953 : Frame} {i₀ i₁ i e h : ℕ} (H : w196953.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    w196953.Flat i (i + e) h := H.v121055 a ((Nat.le_add_right i e).trans b) b

lemma w168669 {a b : ℕ} (h : a ≤ b) : w553964 a ≤ w553964 b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma w362215 (a : ℕ) : 1 ≤ w553964 a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {w196953 : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : w926654}

lemma v505362.mono (H : v505362 w196953 T h i p W N τ v) (e : p.Le q) (hF : w196953.Flat i (i + q.f670928) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : v505362 w196953 T h i q W' N' τ' v' := fun Q J w613442 Kv _ _ _ _ a b c d =>
  (H Q J w613442 Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma w450218.mono (H : w450218 w196953 T h i p W N b) (e : p.Le q) (hF : w196953.Flat i (i + q.f670928) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : w450218 w196953 T h i q W' N' b' := fun Q J w613442 Kv _ _ _ _ a b c =>
  (H Q J w613442 Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma w450218.v425603 (hN : N ≤ 2 ^ k) : w450218 w196953 T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J w613442 Kv _ _ _ _ hQ w513829 hb
  have hp : w646382 (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (w613442 ⊕ Kv) → F =>
      ∏ q, v648205 fun p => x (q, p) := by
    let := Val.v509967
    refine w550935 (w613196 fun q => w609473 (w831517 (w513829.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.v376620 (@w379299.v807956 Val.v509967 _ _ _ _ _ hp) fun x => w849728.v227210 fun g => w849728.v227210 fun q => w849728.v777704 _

lemma w450218.v024928 (H : w450218 w196953 T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    v505362 w196953 T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J w613442 Kv _ _ _ _ hQ w513829 ht w573381
  refine Box.use ((w022349 T k Q J w613442 Kv (w513829.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ w513829 ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma w197687 {G β L B n d τ₁ τ₂ s a : ℕ} (w400965 : 0 < G) (w564077 : 0 < β) (w858269 : 0 < B) (hN : N ≤ G * B * β)
    (w573381 : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : v505362 w196953 T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : v505362 w196953 T h (i + p.f670928) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : w196953.Flat i (i + (p.f670928 + q.f670928)) h) :
    w450218 w196953 T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J w613442 Kv _ _ _ _ hQ w513829 ht
  have R := w858273 (T := T) (b := b) Q J w613442 Kv w400965 w564077 w858269 (w513829.trans hN) (le_trans (by omega) w573381)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => w849728.v227210 fun g => w849728.v227210 fun q => w849728.v777704 _)
    (fun x => w849728.v227210 fun g => w849728.v227210 fun q => w849728.v777704 _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end w147677
end
end w357961.v810778
