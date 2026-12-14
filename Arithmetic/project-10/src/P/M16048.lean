module

public import P.M64718

@[expose] public section

namespace w357961.v810778.w047098
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {H G w865836 w536022 L Y P ι : Type} [Fintype H] [Fintype G] [Fintype w865836] [Fintype w536022] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R : ℕ}

structure w323743 (H G w865836 w536022 L Y : Type) [Fintype H] [Fintype G] [Fintype w865836] [Fintype w536022] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card w865836
  slots : 2 * κ ≤ card w865836
  log : 2 * card w865836 ≤ 2 ^ σ
  bits : card (w559729 ⊕ w536022) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def v791575 (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

omit [Val] in
lemma w391233 (m R σ : ℕ) : m * R + m * (σ + 1) ≤ v791575 m R σ := by
  rw [v791575, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {T : w862380 H G w536022 L Y} (hd : w516496 1 T.w842519) (w573381 : ∀ v, w516496 1 (T.w934137 v)) (hF : w323743 H G w865836 w536022 L Y κ σ R)
include hF

lemma w513179 {c : (ι → F) → w865836 → w559729 ⊕ w536022 → F} (hc : ∀ j k, w843220 (c · j k)) (s : w599270) :
    w516496 (400 * v791575 (card w865836) R σ) fun x => v777704 (w266442 κ s (c x)) := by
  refine w550935 (w643423 (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := w391233 (card w865836) R σ
  have := Nat.mul_le_mul_right (σ + 1) (show card w865836 + 1 ≤ 2 * card w865836 by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card w865836 * R)]

lemma w549566 {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → w865836 → F} {val : (ι → F) → w865836 → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, w843220 (act · j)) (h1 : ∀ j k, w843220 (val · j k))
    (h2 : ∀ j k, w843220 (out · j k)) : w516496 (200000 * v791575 (card w865836) R σ) fun x =>
      v777704 (∀ i : Fin (2 * κ), out x i = v844889 (act x · = 1) (val x) i) := by
  have := hF.slots
  refine w550935 (w709088 ι w865836 K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card w865836) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [v791575]; ring

include hd in
lemma w110400 {c : (ι → F) → w865836 → w559729 ⊕ w536022 → F} {sl : (ι → F) → Fin (2 * κ) → H × L → F} (hc : ∀ j k, w843220 (c · j k))
    (hs : ∀ j k, w843220 (sl · j k)) : w516496 (200003 * v791575 (card w865836) R σ) fun x => T.w117678 (c x) (sl x) := by
  have hb := hF.bits
  have w : ∀ t, w843220 fun x : ι ⊕ w865836 × H × L → F => x (.inr t) := fun t => w843220.v910903 _
  refine w550935 (w481191 (B := w865836 × H × L) ((w782360
    (w624417 fun q : w865836 × H × L => w722664 ((hc q.1 fail).w876644 Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (w549566 hF (K := H × L) (by omega) (fun j => (hc j fail).w876644 Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).w876644 Sum.inl)).mul (w613196 fun b : w865836 => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))) ?_
  · rintro (k | k); exacts [(hc b k).w876644 Sum.inl, w _]
  · have := w391233 (card w865836) R σ
    have := Nat.mul_le_mul_left (card w865836) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card w865836) (show 1 ≤ R by omega)
    rw [Fintype.card_prod w865836]
    omega

include hd in
lemma w444098 (e : w412838 κ H w865836 w536022 L P) {Θ : (ι → F) → P → F} (hΘ : ∀ p, w843220 (Θ · p)) :
    w516496 (card P + 200403 * v791575 (card w865836) R σ) fun x => T.v485831 e (Θ x) :=
  w550935 ((w624417 fun p : P => w722664 (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((w513179 hF (fun _ _ => hΘ _) none).mul (w110400 hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)

include w573381 in
lemma w793335 (e : w412838 κ H w865836 w536022 L P) (v : H) {Θ : (ι → F) → P → F} {x : (ι → F) → w865836 → L → F}
    {w : (ι → F) → w865836 → (Bool × G) × Y → F} (hΘ : ∀ p, w843220 (Θ · p)) (hx : ∀ b l, w843220 (x · b l))
    (hw : ∀ b l, w843220 (w · b l)) : w516496 (200001 * v791575 (card w865836) R σ) fun a => T.v272779 e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine w550935 ((w549566 hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (w613196 fun b : w865836 => (w573381 v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := w391233 (card w865836) R σ
    have := Nat.mul_le_mul_left (card w865836) (show 1 ≤ R by omega)
    omega

omit hF in
include hd w573381 in
lemma w215756 (fl : G → Equiv.Perm H) {c : (ι → F) → w559729 ⊕ w536022 → F} {x : (ι → F) → H × L → F} (hc : ∀ k, w843220 (c · k))
    (hx : ∀ k, w843220 (x · k)) : w516496 (card ((H × G) × Y) + (1 + card H * 1)) fun a => ∑ u, T.w683382 fl (c a) (x a) u := by
  refine w481191 (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (w613196 fun v : H => (w573381 v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (v133105 fl v p.1, p.2)))) ?_))
  · rintro (k | k); exacts [(hc k).w876644 Sum.inl, (hx k).w876644 Sum.inl]
  · rintro (k | k | k); exacts [(hc k).w876644 Sum.inl, (hx _).w876644 Sum.inl, w843220.v910903 _]

include hd w573381 in
lemma w616378 (fl : G → Equiv.Perm H) (s : w599270) {X : (ι → F) → w865836 → H × L → F} (hX : ∀ b k, w843220 (X · b k)) :
    w516496 (402 * v791575 (card w865836) R σ) fun a => T.w917848 fl κ s (X a) := by
  have hb := hF.bits
  have w : ∀ t, w843220 fun x : ι ⊕ w865836 × (w559729 ⊕ w536022) → F => x (.inr t) := fun t => w843220.v910903 _
  refine (w481191 (B := w865836 × (w559729 ⊕ w536022)) ((w513179 hF (fun j k => w (j, k)) s).mul
    (w613196 fun b : w865836 => w215756 hd w573381 fl (fun k => w (b, k)) fun k => (hX b k).w876644 Sum.inl))).mono ?_ fun a => ?_
  · have := w391233 (card w865836) R σ
    have := Nat.mul_le_mul_left (card w865836) (show card (w559729 ⊕ w536022) ≤ R by omega)
    have := Nat.mul_le_mul_left (card w865836) (show card ((H × G) × Y) + (1 + card H * 1) ≤ R by omega)
    rw [Fintype.card_prod w865836]
    omega
  · rw [w862380.w917848, ← w058609]; rfl

end
end w357961.v810778.w047098
