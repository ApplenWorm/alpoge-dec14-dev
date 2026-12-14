module
public import P.M88508
import Mathlib.Algebra.Order.Floor.BigOperators

@[expose] public section

namespace w357961.v810778.w830823
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma w853824 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, w843220 (a · i)) (c : ℕ) :
    w516496 (5 * w + 1) fun x => v777704 (w733006 (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · exact w987486 (w285766.w452360 w ha (fun i => w843220.const (w687516 w c i)) (w843220.const 0) (w843220.const 1))
      fun x => by simp [w042790 hc]
  · exact w987486 w051011 fun x => w147641 (by have := w513146 (a x); omega)

lemma w612467 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, w843220 (a · i)) (c : ℕ) :
    w516496 (5 * w + 1) fun x => v777704 (c ≤ w733006 (a x)) := by
  by_cases hc : c < 2 ^ w
  · exact w987486 (w285766.w452360 w ha (fun i => w843220.const (w687516 w c i)) (w843220.const 0) (w843220.const 0))
      fun x => by simp [w042790 hc]
  · exact w550935 (w987486 (w722664 (w843220.const 0) (w843220.const 0) (w843220.const 0) fun _ _ _ => False)
      fun x => w279204 (iff_false_intro (by have := w513146 (a x); omega))) (by omega)

lemma w918325 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, w843220 (a · i)) (h off H : ℕ) :
    w516496 (10 * w + 2) fun x => v777704 (off < h + w733006 (a x) ∧ h + w733006 (a x) ≤ H + off) :=
  w550935 (w987486 (w782360 (w612467 ha (off + 1 - h)) (w853824 ha (H + off + 1 - h)))
    fun x => w279204 (by omega)) (by omega)

omit [Val] in
lemma w154466 (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (v777704 (v777704 (k.1 < m) = (0 : F) → z k = 0) : w654877) =
    2 ^ min n m := by
  refine (w763400 (X := fun _ => F)
    fun (k : Fin n) (y : F) => (v777704 (v777704 (k.1 < m) = (0 : F) → y = 0) : w654877)).trans ?_
  have h (k : Fin n) :
      ∑ y : F, (v777704 (v777704 (k.1 < m) = (0 : F) → y = 0) : w654877) = if k.1 < m then 2 else 1 := by
    by_cases hk : k.1 < m <;> simp [hk, v777704, ZMod]
  simp_rw [h, prod_ite, prod_const_one, mul_one, prod_const, Fin.card_filter_val_lt]

lemma w108178 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, w843220 (a · i)) (n : ℕ) :
    w516496 (1003 * (n + w + 1)) fun x => 2 ^ min n (w733006 (a x)) := by
  have h1 : w516496 (1000 * (n + w + 1)) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      v777704 (∀ j, y (.inr (.inl j)) = v777704 (j.1 < w733006 fun i => a (fun k => y (.inl k)) i)) :=
    w393114 (fun i => (ha i).w876644 Sum.inl) fun j => w843220.v910903 _
  have h2 : w516496 (Fintype.card (Fin n) * 1) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      v777704 (∀ k, y (.inr (.inl k)) = 0 → y (.inr (.inr k)) = 0) :=
    w624417 fun k => w722664 (w843220.v910903 _) (w843220.v910903 _) (w843220.const 0) fun p q _ => p = 0 → q = 0
  refine w550935 (w987486 (w481191 (w782360 h1 h2)) fun x => ?_) (by simp; omega)
  have e (o : Fin n → F) : (v777704 (∀ j, o j = v777704 (j.1 < w733006 (a x))) : w654877) =
      v777704 (o = fun j => v777704 (j.1 < w733006 (a x))) := w279204 funext_iff.symm
  rw [w968454, ← w154466 (w733006 (a x))]
  simp only [Sum.elim_inl, Sum.elim_inr, ← w123454, ← mul_sum]
  eta_reduce
  simp only [e, w967944, w781523]

omit [Val] in
lemma w308167 (z : Fin (T + w) → F) : w733006 (fun k => z (Fin.natAdd T k)) = w733006 z / 2 ^ T := by
  have hl := w513146 fun i : Fin T => z (Fin.castAdd w i)
  rw [w410035] at hl
  rw [w410035 z, Fin.sum_univ_add, w410035]
  simp_rw [Fin.val_natAdd, pow_add, ← mul_assoc, mul_right_comm _ (2 ^ T), ← sum_mul]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by simpa using hl), zero_add]

private lemma w537322 {s s' : ℕ} {Φ Ψ : (ι → F) → w654877} (h : w516496 s Φ) (h' : w516496 s' Ψ) :
    w516496 (s + s') fun x => Φ x * Ψ x :=
  w516496.mono (w516496.w453232 (J := Bool) (s := fun t => if t then s else s')
    (Φ := fun t => if t then Φ else Ψ) fun t => by cases t <;> assumption) (by simp) fun x => by simp

lemma w421494 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, w843220 (a · i))
    (hd : ∀ i, w843220 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → w654877, w516496 (1100 * (n + T + w + 1)) f ∧
      ∀ x, w733006 (a x) ≤ off → f x = 2 ^ min n ((off - w733006 (a x) + w733006 (ad x)) / 2 ^ T) := by
  let c (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (false, i))
  let q (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (true, i))
  let a' (y : ι ⊕ Bool × Fin (T + w) → F) := a fun j => y (.inl j)
  let w653472 (y : ι ⊕ Bool × Fin (T + w) → F) := ad fun j => y (.inl j)
  have hA := w195602 (T + w) (a := fun _ => w687516 (T + w) off) (b := fun y => v758983 (T + w) (w653472 y))
    (c := c) (fun _ => w843220.const _) (w082951 fun i => (hd i).w876644 Sum.inl) (fun _ => w843220.v910903 _) (w843220.const 0)
  have hB := w195602 (T + w) (a := q) (b := fun y => v758983 (T + w) (a' y)) (c := c)
    (fun _ => w843220.v910903 _) (w082951 fun i => (ha i).w876644 Sum.inl) (fun _ => w843220.v910903 _) (w843220.const 0)
  have hP := w108178 (a := fun y k => q y (Fin.natAdd T k)) (fun _ => w843220.v910903 _) n
  refine ⟨_, w550935 (w481191 (w537322 (w782360 hA hB) hP)) (by simp; omega), fun x hx => ?_⟩
  have hT : 2 ^ w + 2 ^ T ≤ 2 ^ (T + w) + 1 := by
    rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := T), Nat.one_le_two_pow (n := w)]
  have hX : off + w733006 (ad x) < 2 ^ (T + w) := by have := w513146 (ad x); omega
  set b₀ : Bool × Fin (T + w) → F :=
    fun p => w687516 (T + w) (if p.1 then off + w733006 (ad x) - w733006 (a x) else off + w733006 (ad x)) p.2
  have key (b : Bool × Fin (T + w) → F) : (w733006 (fun i => b (false, i)) = off + w733006 (ad x) ∧
      w733006 (fun i => b (false, i)) = w733006 (fun i => b (true, i)) + w733006 (a x)) ↔ b = b₀ := by
    simp only [b₀, funext_iff, Prod.forall, Bool.forall_bool, ↓reduceIte, Bool.false_eq_true]
    refine ⟨fun ⟨h1, h2⟩ => ⟨congrFun (w348184 h1), congrFun (w348184 (by omega))⟩, fun ⟨h1, h2⟩ => ?_⟩
    rw [funext h1, funext h2, w042790 hX, w042790 (by omega)]
    omega
  have ho : off < 2 ^ (T + w) := hoff.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  simp only [Sum.elim_inl, Sum.elim_inr, c, q, a', w653472, w885416 (Nat.le_add_left _ _),
    w885416 (Nat.le_add_right _ _), w042790 ho, ZMod.val_zero, add_zero]
  eta_reduce
  simp only [key, w967944, b₀, ↓reduceIte]
  rw [w308167, w042790 (by omega)]
  congr 3
  omega

omit [Val] in
lemma w677397 {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  exact_mod_cast Int.sum_range_add_ediv (q : ℤ) hN

omit [Val] in
lemma w887932 {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : v188849 T, min n ((q + w733006 g) / 2 ^ T) = q := by
  have h2 : 0 < 2 ^ T := by positivity
  have (g : v188849 T) : min n ((q + w733006 g) / 2 ^ T) = (q + w733006 g) / 2 ^ T :=
    min_eq_right (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2).2 (by have := w513146 g; nlinarith)))
  simp_rw [this]
  conv_rhs => rw [← w677397 h2 q, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun _ => rfl

lemma w130092 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, w843220 (a · i))
    (hd : ∀ i, w843220 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (v188849 T → ι → F) → w654877, w851932 (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, w733006 (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, hfx⟩ := w421494 ha hd n hoff
  refine ⟨_, w797114.loc (T := T) hf, fun x S hx hS hSo w567661 => ?_⟩
  simp only [fun g => hfx (x g) ((hS g).trans_le hSo), hS, hx, prod_pow_eq_pow_sum]
  rw [w887932 (by omega)]

end
end w357961.v810778.w830823
