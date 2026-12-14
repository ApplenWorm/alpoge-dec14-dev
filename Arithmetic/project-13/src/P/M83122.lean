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

lemma w263970.le (h : w263970 a κ n) : n ≤ 2 ^ κ * a := Nat.le_of_lt_succ h.2

lemma w297718 (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), w263970 a κ n := by
  have ex : ∃ κ, n < w668957 a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show w668957 a (Nat.find ex) ≤ n
  rcases e : Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))

lemma w719616 (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : w668957 a κ < 2 ^ (j + k + 1 + 1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1 : 2 ^ κ * a ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2 : 0 < 2 ^ j * 2 ^ k := by positivity
    show 2 ^ κ * a + 1 < _
    rw [pow_succ, pow_succ, pow_add]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma w268307 (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma w127860 {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (v777704 (w263970 a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  rcases κ with _ | κ
  · have : wt (fun p : G × Q => (v777704 (w263970 a 0 (wt fun i => S (p.1, p.2, i))) : F)) ≤ card G * card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key : wt (fun p : G × Q => (v777704 (w263970 a (κ + 1) (wt fun i => S (p.1, p.2, i))) : F)) * (2 ^ κ * a) ≤ wt S := by
    rw [w268307 S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (w831236.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith

lemma w797212 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, w843220 (act · i)) (ho : w843220 o)
    (w513829 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    w516496 (20 * (card J + 1) * (w + 1)) fun x => v777704 (o x = v777704 (wt (act x) < n)) := by
  have v : ∀ t, w843220 fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => w843220.v910903 _
  have hc : ∀ (p : J → Prop) t, w733006 (w687516 (w + 1) (w130284 p t)) = w130284 p t := fun p t =>
    w042790 ((card_le_univ _).trans_lt w513829)
  have hw : ∀ x, wt (act x) = w130284 (act x · = 1) (card J) := fun x => by rw [w419078, wt]; congr
  refine w550935 (w243959 (w782360 (w646692 (fun j => (ha j).w876644 Sum.inl) fun t k => v (t, k))
    (v810778.w285766.w452360 (w + 1) (fun k => v (.last _, k)) (fun k => w843220.const (w687516 (w + 1) n k))
      (w843220.const 0) (ho.w876644 Sum.inl))) (fun x p => w687516 (w + 1) (w130284 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, w042790 hn, w381184, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (w323031 ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)

lemma w560997 {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, w843220 (act · i)) (ho : w843220 o)
    (w513829 : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    w516496 (50 * (card J + 1) * (j + k + 2)) fun x => v777704 (o x = v777704 (w263970 a κ (wt (act x)))) := by
  have v : ∀ t, w843220 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => w843220.v910903 _
  have hJ' : card J < 2 ^ (j + k + 1 + 1) :=
    lt_trans (Nat.lt_succ_of_le w513829) (w719616 (κ := j + 1) le_rfl hk)
  refine w550935 (w243959 (w782360 (w782360
    (w797212 (fun i => (ha i).w876644 Sum.inl) (v false) hJ' (w719616 (κ := κ) (by omega) hk))
    (w797212 (fun i => (ha i).w876644 Sum.inl) (v true) hJ' (w719616 (κ := κ + 1) (by omega) hk)))
    (w722664 (ho.w876644 Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => v777704 (wt (act x) < w668957 a (cond b (κ + 1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * (j + k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, w381184, ne_eq, w831236, w831236, not_lt, w263970]

end

end
end w357961.v810778.w383403
