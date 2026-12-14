module

public import P.M56743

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
variable [Val]
variable {ι κ : Type} {s s' : ℕ}


lemma w638728 {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, w843220 (g · k))
    (Φ : (K → F) → w654877) (hΦ : ∀ x, w849728 (Φ x) := by w356400) :
    w516496 (8 * 2 ^ card K) fun x => Φ (g x) := by
  exact (w322075 K Φ hΦ).comp hg
lemma w174327 {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, w843220 (f · k))
    (hg : ∀ k, w843220 (g · k)) :
    w516496 (card K) fun x => v777704 (f x = g x) := by
  exact (w624417 fun k => w722664 (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp)
    fun x => w279204 funext_iff.symm
lemma w971025 {n} (c : Fin (n + 1) → F) : w733006 c = (c 0).val + 2 * w733006 fun i => c i.succ := by
  simp only [w410035, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
lemma w348184 {n k} {a : Fin n → F} (h : w733006 a = k) : a = w687516 n k := by
  subst h; exact w323031 (w042790 (w513146 a)).symm

lemma w051190 [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, w843220 (a · j i)) (ho : ∀ i, w843220 (o · i)) :
    w516496 (300 * (card J + 1) * (w + 1)) fun x => v777704 (w733006 (o x) = ∑ j, w733006 (a x j)) := by
  suffices H : ∀ (S : Finset J) {ι : Type} [Nonempty ι] {a : (ι → F) → J → Fin w → F}
      {o : (ι → F) → Fin w → F}, (∀ j i, w843220 (a · j i)) → (∀ i, w843220 (o · i)) →
      w516496 (300 * (#S + 1) * (w + 1)) fun x => v777704 (w733006 (o x) = ∑ j ∈ S, w733006 (a x j)) by
    simpa using H univ ha ho
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine (w195602 w (a := o) (b := o) (c := o) (ci := fun _ => 0) ho ho ho (w843220.const _)).mono
      (by simp; omega) fun x => w279204 ?_
    simp
  | @insert j S hj ih =>
    intro ι _ a o ha ho
    refine w550935 (w243959 (B := Fin w) (w782360 (ih (a := fun y => a fun i => y (.inl i))
      (o := fun y i => y (.inr i)) (fun j i => (ha j i).w876644 _) fun i => w843220.v910903 _)
      (w195602 w (a := fun y => a (fun i => y (.inl i)) j) (b := fun y i => y (.inr i))
        (c := fun y => o fun i => y (.inl i)) (ci := fun _ => 0) (fun i => (ha j i).w876644 _)
        (fun i => w843220.v910903 _) (fun i => (ho i).w876644 _) (w843220.const _)))
      (fun x => w687516 w (∑ j ∈ S, w733006 (a x j))) fun x b => ?_) (by simp [hj]; nlinarith)
    simp only [Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, add_zero, Finset.sum_insert hj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨w348184 h1, by rw [← h1]; exact h2⟩
    · rintro ⟨rfl, h2⟩
      have : ∑ j ∈ S, w733006 (a x j) < 2 ^ w := by have := w513146 (o x); omega
      rw [w042790 this]; exact ⟨rfl, h2⟩

def v758983 {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma w885416 {n w} (h : n ≤ w) (a : Fin n → F) : w733006 (v758983 w a) = w733006 a := by
  let g : ℕ → ℕ := fun j => if h : j < n then (a ⟨j, h⟩).val * 2 ^ j else 0
  have e1 : w733006 (v758983 w a) = ∑ j ∈ range w, g j := by
    rw [w410035, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v758983, g]; split_ifs <;> simp
  have e2 : w733006 a = ∑ j ∈ range n, g j := by
    rw [w410035, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
  rw [e1, e2]
  exact (Finset.sum_subset (range_mono h) fun j _ hj =>
    by simp only [g, dif_neg (by simpa using hj : ¬ j < n)]).symm
lemma w082951 [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, w843220 (a · i)) (i) :
    w843220 fun x => v758983 w (a x) i := by
  unfold v758983; exact w843220.v740925 (fun _ => h _) fun _ => w843220.const 0

lemma w505707 {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (w573381 : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : w516496 s fun x : ι ⊕ G × Fin w → F =>
      v777704 (∀ g, w733006 (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : w516496 s' fun x : ι ⊕ G × Fin w → F =>
      v777704 (p (fun i => x (.inl i)) fun g => w733006 fun i => x (.inr (g, i)))) :
    w516496 (card G * w + (s + s')) fun x => v777704 (p x (v x)) := by
  have hv' : ∀ x g, w733006 (w687516 w (v x g)) = v x g := fun x g => w042790 (w573381 x g)
  refine w550935 (w243959 (w782360 h h') (fun x q => w687516 w (v x q.1) q.2) fun x b => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (w348184 (hb q.1)) q.2,
    by rintro rfl g; exact hv' x g⟩).trans (and_congr_right ?_)
  rintro rfl; simp [hv']

lemma w807754 [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, w843220 (a · j k)) (ho : ∀ j k, w843220 (o · j k))
    (hg : ∀ j k, w843220 (g · j k)) :
    w516496 (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => v777704 (∀ j, o x j = g x (a x j)) := by
  refine (w909573 ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id)
    (fun x => Sum.elim (o x) (g x)) (by simpa using h)
    (by rintro (j | y) k; exacts [ha j k, w843220.const _])
    (by rintro (j | y) k; exacts [ho j k, hg y k])).mono (by simp)
    fun x => w279204 ⟨fun H j => H (.inl j) (.inr (a x j)) rfl, ?_⟩
  rintro H (j | y) (j' | y') e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e ⊢
  · rw [H, H, e]
  · rw [H, e]
  · rw [H, e]
  · rw [e]

lemma w915655 {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F}
    (ha : ∀ j, w843220 (act · j)) (w513829 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    w516496 (20 * (card J + 1) * (w + 1)) fun x => v777704 (w130284 (act x · = 1) (card J) ≤ n) := by
  haveI : Nonempty (ι ⊕ Fin (card J + 1) × Fin (w + 1)) := ⟨.inr (0, 0)⟩
  have hct : ∀ x t, w130284 (act x · = 1) t < 2 ^ (w + 1) := fun x t =>
    (card_le_univ _).trans_lt w513829
  refine w550935 (w243959 (w782360 (w646692 (act := fun y => act fun i => y (.inl i))
      (r := fun y t k => y (.inr (t, k))) (fun j => (ha j).w876644 _) fun t k => w843220.v910903 _)
    (w285766.w452360 (w + 1) (a := fun y k => y (.inr (Fin.last _, k)))
      (b := fun _ => w687516 (w + 1) n) (ci := fun _ => 1) (co := fun _ => 1) (fun k => w843220.v910903 _)
      (fun k => w843220.const _) (w843220.const _) (w843220.const _)))
    (fun x q => w687516 (w + 1) (w130284 (act x · = 1) q.1) q.2) fun x b => ?_) ?_
  · have hv' : ∀ t, w733006 (w687516 (w + 1) (w130284 (act x · = 1) t)) = w130284 (act x · = 1) t :=
      fun t => w042790 (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (w348184 (hb q.1)) q.2,
      by rintro rfl t; exact hv' t⟩).trans (and_congr_right ?_)
    rintro rfl
    simp [hv', w042790 hn, ← le_iff_lt_or_eq]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J * w)]

lemma w817915 {ι : Type} {a b c e : (ι → F) → F} (ha : w843220 a) (hb : w843220 b) (hc : w843220 c) (he : w843220 e)
    (p : F → F → F → F → Prop) : w516496 128 fun x => v777704 (p (a x) (b x) (c x) (e x)) := by
  exact (w638728 (K := Bool × Bool) (g := fun x k => match k with
    | (false, false) => a x | (false, true) => b x | (true, false) => c x | (true, true) => e x)
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun y =>
      v777704 (p (y (false, false)) (y (false, true)) (y (true, false)) (y (true, true)))).mono
    (by simp) fun x => rfl
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma w567012 (h : ∀ j, S j → v j = v' j) : v844889 S v = v844889 S v' := by
  funext i; unfold v844889; split_ifs with hi
  · exact h _ hi.choose_spec.1
  · rfl
lemma w268846 {K : Type} (v : J → K → F) (i k) : v844889 S v i k = v844889 S (v · k) i := by
  unfold v844889; split_ifs <;> rfl
lemma w831236 {p : Prop} : (v777704 p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [v777704, hp]
end
lemma w286000 {α β : Type} (s : α ↪ β) (f g : α → F) :
    (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔ ∀ a, f a = g a := by
  simp only [← funext_iff]; exact (Function.extend_injective s.injective 0).eq_iff
lemma w046022 {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    w843220 fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := by
  unfold Function.extend; exact w843220.v740925 (fun _ => w843220.v910903 _) fun _ => w843220.const 0

lemma w604805 {D : Type} {Φ : (D ⊕ ι → F) → w654877} (h : w516496 s Φ) (d : D → F) :
    w516496 (s + 2) fun x => Φ (Sum.elim d x) := by
  haveI : Nonempty (ι ⊕ Unit) := ⟨.inr ()⟩
  refine (w481191 (B := Unit) ((w722664 (w843220.v910903 (.inr ())) (w843220.v910903 (.inr ())) (w843220.v910903 (.inr ()))
    fun a _ _ => a = 0).mul (h.comp (g := fun y : ι ⊕ Unit → F => Sum.elim d fun i => y (.inl i))
      (by rintro (j | i); exacts [w843220.const _, w843220.v910903 _])))).mono
    (by rw [Fintype.card_unit]; omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit F) _ (fun c => v777704 (c = 0) * Φ (Sum.elim d x))
    fun _ => rfl).trans (by simp)

lemma w465553 (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt (2 * a) one_lt_two).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨N + κ + 2, fun b hb => ?_⟩
  have h1 : ((b : ℝ) ^ (2 * a) / 2 ^ b) < 1 := hN b (by omega)
  rw [div_lt_one (by positivity)] at h1
  have h3 : κ * b + 2 ≤ b ^ 2 := by nlinarith [Nat.mul_le_mul_right b (show κ + 2 ≤ b by omega)]
  calc (κ * b + 2) ^ a ≤ (b ^ 2) ^ a := Nat.pow_le_pow_left h3 a
    _ = b ^ (2 * a) := by rw [← pow_mul]
    _ ≤ 2 ^ b := by exact_mod_cast h1.le

lemma w242364 {Φ Ψ : (ι → F) → w654877} {b : (ι → F) → F} (hb : w843220 b) (h : w516496 s Φ) (h' : w516496 s' Ψ) :
    w516496 (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x := by
  refine ((w528417 _ _ _ _ hb h).mul (w528417 _ _ _ _ (hb.map (· + 1)) h')).mono le_rfl fun x => ?_
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (b x) with e | e <;>
    simp [e, show (1 + 1 : F) ≠ 1 by decide]

lemma w591477 (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then v777704 p else v777704 q : w654877) = v777704 ((c → p) ∧ (¬ c → q)) := by
  by_cases hc : c <;> simp [hc]
lemma w874353 {A : ℕ} {Φ : (ι → F) → w654877} (h : w153461 A Φ) (hΦ : ∀ x, w849728 (Φ x) := by w356400) :
    w516496 (8 * 2 ^ A) Φ := by
  obtain ⟨S, hS, w849675⟩ := h
  refine w550935 (s := 8 * 2 ^ Fintype.card S) (w987486 (w638728 (K := S)
    (g := fun (x : ι → F) k => x k) (fun k => w843220.v910903 _)
    (fun y => Φ fun i => if h : i ∈ S then y ⟨i, h⟩ else 0) fun y => hΦ _)
      fun x => w849675 x (fun i => if h : i ∈ S then x i else 0) fun i hi => by rw [dif_pos hi]) ?_
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right two_pos (by simpa using hS))
lemma w585228 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → w654877) :
    ∑ y, v777704 (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) := by
  refine (Fintype.sum_of_injective (fun y => Function.extend e y 0) (fun y z h => ?_) _ _
    (fun y hy => ?_) fun y => ?_).symm
  · ext a; simpa [e.injective.extend_apply] using congrFun h (e a)
  · by_contra w713276
    refine hy ⟨fun a => y (e a), funext fun p => ?_⟩
    by_cases hp : ∃ a, e a = p
    · obtain ⟨a, rfl⟩ := hp; exact e.injective.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hp).trans (w703454 (left_ne_zero_of_mul w713276) p hp).symm
  · have hz : ∀ p, (¬ ∃ a, e a = p) → Function.extend e y 0 p = 0 :=
      fun p hp => Function.extend_apply' _ _ _ hp
    rw [w147641 hz, one_mul]

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def w553964 (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma w995779 {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → w654877) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  exact w968454 f
lemma w506225 (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

end
end w357961.v810778
