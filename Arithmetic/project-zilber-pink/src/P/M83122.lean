module
public import P.M76094

@[expose] public section

namespace w357961.v810778.w383403
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

def w668957 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def w263970 (a κ n : ℕ) : Prop := w668957 a κ ≤ n ∧ n < w668957 a (κ + 1)

variable {a j k n κ w : ℕ}

lemma w263970.le (h : w263970 a κ n) : n ≤ 2 ^ κ * a := by
  exact Nat.lt_succ_iff.mp h.2

lemma w297718 (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), w263970 a κ n := by
  have hex : ∃ κ, n < w668957 a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_min' hex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec hex⟩
  show w668957 a (Nat.find hex) ≤ n
  rcases hκ : Nat.find hex with _ | m
  · exact Nat.zero_le _
  · exact Nat.le_of_not_lt (Nat.find_min hex (show m < Nat.find hex by omega))

lemma w719616 (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : w668957 a κ < 2 ^ (j + k + 1 + 1) := by
  cases κ with
  | zero => show 0 < _; positivity
  | succ m =>
    have h1 : 2 ^ m * a ≤ 2 ^ (j + k) := by
      rw [pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) ha
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    simp only [w668957]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma w268307 (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]

lemma w127860 {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (v777704 (w263970 a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  have hw : ∀ P : G × Q → Prop, wt (fun p : G × Q => (v777704 (P p) : F)) = #{p | P p} := by
    intro P; simp only [wt, w831236]
  rw [hw]
  cases κ with
  | zero =>
    have h1 := Finset.card_le_univ ({p | w263970 a 0 (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    rw [Fintype.card_prod] at h1
    simp only [pow_zero, one_mul]; omega
  | succ m =>
    set T := ({p | w263970 a (m + 1) (wt fun i => S (p.1, p.2, i))} : Finset (G × Q))
    have key : #T * (2 ^ m * a) ≤ a * N := calc
      #T * (2 ^ m * a) = ∑ p ∈ T, 2 ^ m * a := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ T, wt fun i => S (p.1, p.2, i) := Finset.sum_le_sum fun p hp => by
            have := (Finset.mem_filter.mp hp).2.1; simp only [w668957] at this; omega
      _ ≤ wt S := by
        rw [w268307 S]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      _ ≤ a * N := h
    have h2 : #T * 2 ^ m ≤ N := by
      have : a * (#T * 2 ^ m) ≤ a * N := by rw [show a * (#T * 2 ^ m) = #T * (2 ^ m * a) by ring]; exact key
      exact Nat.le_of_mul_le_mul_left this a0
    calc 2 ^ (m + 1) * #T = 2 * (#T * 2 ^ m) := by ring
      _ ≤ 2 * N := by omega

lemma w797212 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, w843220 (act · i)) (ho : w843220 o)
    (w513829 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    w516496 (20 * (card J + 1) * (w + 1)) fun x => v777704 (o x = v777704 (wt (act x) < n)) := by
  classical
  let B := Fin (card J + 1) × Fin (w + 1)
  have : Nonempty (ι ⊕ B) := ⟨.inr (0, 0)⟩
  have hct : ∀ (x : ι → F) (t : ℕ), w130284 (act x · = 1) t < 2 ^ (w + 1) := fun x t => by
    have : w130284 (act x · = 1) t ≤ card J := by unfold w130284; exact Finset.card_le_univ _
    omega
  have w264725 : ∀ x : ι → F, #{j | act x j = 1} < 2 ^ (w + 1) := fun x =>
    (Finset.card_le_univ _).trans_lt w513829
  have h1 := w646692 (ι := ι ⊕ B) (act := fun y => act fun i => y (.inl i))
    (r := fun y t k => y (.inr (t, k)))
    (fun j => by obtain ⟨i, φ, e⟩ := ha j; exact ⟨.inl i, φ, fun y => e _⟩)
    (fun t k => ⟨.inr (t, k), id, fun _ => rfl⟩)
  have h2 := w285766.w452360 (w + 1) (ι := ι ⊕ B) (a := fun y k => y (.inr (Fin.last _, k)))
    (b := fun _ => w687516 (w + 1) n) (ci := fun _ => 0) (co := fun y => o fun i => y (.inl i))
    (fun k => ⟨.inr (Fin.last _, k), id, fun _ => rfl⟩)
    (fun k => ⟨.inr (0, 0), fun _ => w687516 (w + 1) n k, fun _ => rfl⟩)
    ⟨.inr (0, 0), fun _ => 0, fun _ => rfl⟩
    (by obtain ⟨i, φ, e⟩ := ho; exact ⟨.inl i, φ, fun y => e _⟩)
  refine w550935 (w243959 (w782360 h1 h2) (fun x p => w687516 (w + 1) (w130284 (act x · = 1) p.1) p.2) fun x b => ?_) ?_
  · have w867565 : ∀ t : ℕ, w733006 (w687516 (w + 1) (w130284 (act x · = 1) t)) = w130284 (act x · = 1) t :=
      fun t => w042790 (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hb, ho'⟩
      have hb' : b = fun p => w687516 (w + 1) (w130284 (act x · = 1) p.1) p.2 := by
        funext ⟨t, k⟩
        exact congrFun (w348184 (hb t)) k
      refine ⟨hb', ?_⟩
      subst hb'
      rw [w381184, ho']
      simp [w419078, w042790 hn, wt]
      convert Iff.rfl using 2
      rw [w042790]
      · congr
      · exact (Finset.card_le_univ _).trans_lt w513829
    · rintro ⟨rfl, hq⟩
      refine ⟨fun t => w867565 t, ?_⟩
      rw [w381184] at hq
      rw [hq]; simp [w419078, w042790 hn, wt]
      convert Iff.rfl using 2
      rw [w042790]
      · congr
      · exact (Finset.card_le_univ _).trans_lt w513829
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J), Nat.zero_le w]

lemma w560997 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, w843220 (act · i)) (ho : w843220 o)
    (w513829 : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    w516496 (50 * (card J + 1) * (j + k + 2)) fun x => v777704 (o x = v777704 (w263970 a κ (wt (act x)))) := by
  classical
  have : Nonempty (ι ⊕ Bool) := ⟨.inr false⟩
  have hJ' : card J < 2 ^ (j + k + 1 + 1) := by
    have : 2 ^ j * a ≤ 2 ^ (j + k) := by rw [pow_add]; exact Nat.mul_le_mul_left _ hk
    have h2 : 2 ^ (j + k + 1 + 1) = 4 * 2 ^ (j + k) := by ring
    have h3 : 0 < 2 ^ (j + k) := by positivity
    omega
  have ha' : ∀ i, w843220 fun y : ι ⊕ Bool → F => act (fun l => y (.inl l)) i := fun i => by
    obtain ⟨l, φ, e⟩ := ha i; exact ⟨.inl l, φ, fun y => e _⟩
  have h1 := w797212 (o := fun y => y (.inr false)) (n := w668957 a κ) ha' ⟨.inr false, id, fun _ => rfl⟩ hJ'
    (w719616 (by omega) hk)
  have h2 := w797212 (o := fun y => y (.inr true)) (n := w668957 a (κ + 1)) ha' ⟨.inr true, id, fun _ => rfl⟩ hJ'
    (w719616 (by omega) hk)
  have h3 := w722664 (f := fun y : ι ⊕ Bool → F => o fun i => y (.inl i)) (g := fun y => y (.inr false))
    (k := fun y => y (.inr true)) (by obtain ⟨l, φ, e⟩ := ho; exact ⟨.inl l, φ, fun y => e _⟩)
    ⟨.inr false, id, fun _ => rfl⟩ ⟨.inr true, id, fun _ => rfl⟩ (fun o p q => (o = 1 ↔ p ≠ 1 ∧ q = 1))
  refine w550935 (w243959 (w782360 (w782360 h1 h2) h3)
    (fun x b => if b then v777704 (wt (act x) < w668957 a (κ + 1)) else v777704 (wt (act x) < w668957 a κ)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨hf, ht⟩, hc⟩
      refine ⟨funext fun b' => ?_, ?_⟩
      · cases b' <;> simp [hf, ht]
      · rw [w381184, hc, hf, ht]
        simp only [ne_eq, w831236, w263970, not_lt]
    · rintro ⟨rfl, hq⟩
      rw [w381184] at hq
      simp only [Bool.false_eq_true, ↓reduceIte, true_and, hq, ne_eq, w831236, w263970, not_lt]
  · simp only [Fintype.card_bool]
    nlinarith [Nat.zero_le (card J), Nat.zero_le (j + k)]

end

end
end w357961.v810778.w383403
