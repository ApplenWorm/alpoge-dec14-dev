module

public import P.M76094

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
variable [V : Val]
namespace v074912

lemma w781441 {ι : Type} [Nonempty ι] {m n : ℕ} {a : (ι → F) → Fin m → F} {b : (ι → F) → Fin n → F}
    (ha : ∀ i, w843220 (a · i)) (hb : ∀ i, w843220 (b · i)) : w516496 (m + n) fun x => v777704 (w733006 (a x) = w733006 (b x)) := by
  refine (w174327 (w082951 (w := m + n) ha) (w082951 (w := m + n) hb)).mono (by simp) fun x => w279204 ?_
  rw [← w323031.eq_iff, w885416 (Nat.le_add_right m n), w885416 (Nat.le_add_left n m)]

omit V in
lemma w342088 {J : Type} {v n : ℕ} {S : Finset J} (h : #S ≤ 2 ^ n) (a : J → Fin v → F) :
    ∑ j ∈ S, w733006 (a j) < 2 ^ (v + n) := by
  have h1 : ∑ j ∈ S, w733006 (a j) ≤ #S * (2 ^ v - 1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (w513146 _)
  have h2 : 2 ^ n * (2 ^ v - 1) < 2 ^ n * 2 ^ v :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) (by positivity)
  have h3 := Nat.mul_le_mul_right (2 ^ v - 1) h
  rw [pow_add, mul_comm]; omega

omit V in
lemma w629040 {J : Type} {m : ℕ} {S : Finset J} (h : #S ≤ 2 * m) :
    ∃ H : Bool → Finset J, (∀ b, #(H b) ≤ m) ∧ ∀ f : J → ℕ, ∑ j ∈ S, f j = ∑ j ∈ H true, f j + ∑ j ∈ H false, f j := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S) (n := min m #S) (min_le_right _ _)
  refine ⟨fun b => cond b (S \ A) A, ?_, fun f => (sum_sdiff hA).symm⟩
  rintro (_ | _)
  · simp [hc]
  · simp only [Bool.cond_true, card_sdiff_of_subset hA, hc]; omega

lemma v454483 {J : Type} {v : ℕ} (n : ℕ) : ∃ s, s + 8 * (v + n) + 15 ≤ 2 ^ n * (15 * (v + 1)) ∧
    ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin v → F) (o : (ι → F) → Fin (v + n) → F),
      #S ≤ 2 ^ n → (∀ j i, w843220 (a · j i)) → (∀ i, w843220 (o · i)) →
      w516496 s fun x => v777704 (w733006 (o x) = ∑ j ∈ S, w733006 (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2 * v, by omega, fun S ι _ a o hS ha ho => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (w781441 (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [w410035]
    · obtain rfl : S = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hS i hi j hj⟩
      exact (w781441 ho (ha j)).mono (by omega) fun x => by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2 * (v + n) + (2 * s + (6 * (v + (n + 1)) + 1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho => ?_⟩
    obtain ⟨H, hH, e⟩ := w629040 (m := 2 ^ n) (hS.trans_eq (pow_succ' 2 n))
    have hw : v + n ≤ v + (n + 1) := by omega
    refine (w505707 (w := v + n) (v := fun x b => ∑ j ∈ H b, w733006 (a x j))
      (p := fun x c => w733006 (o x) = c true + c false) (fun x b => w342088 (hH b) _)
      (w624417 fun b => ih (H b) (ι ⊕ Bool × Fin (v + n)) (fun x => a fun i => x (.inl i))
        (fun x i => x (.inr (b, i))) (hH b) (fun j i => (ha j i).w876644 Sum.inl) fun i => w843220.v910903 _)
      (w987486 (w195602 (v + (n + 1)) (a := fun x => v758983 _ fun i => x (.inr (true, i)))
        (b := fun x => v758983 _ fun i => x (.inr (false, i))) (w082951 fun _ => w843220.v910903 _) (w082951 fun _ => w843220.v910903 _)
        (fun i => (ho i).w876644 Sum.inl) (w843220.const 0)) fun x => ?_)).mono (by simp) fun x => by rw [e]
    simp only [w885416 hw, ZMod.val_zero, add_zero]

omit V in
lemma w468971 (m : ℕ) : ∃ n, m ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * m + 1 := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog one_lt_two _, ?_⟩
  rcases le_or_gt m 1 with h | h
  · simp [Nat.clog_of_right_le_one h]
  · have := Nat.pow_pred_clog_lt_self one_lt_two h
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]; omega

variable {ι J : Type} [Nonempty ι] [Fintype J]

lemma w941198 {v w : ℕ} {a : (ι → F) → J → Fin v → F} {o : (ι → F) → Fin w → F} (ha : ∀ j i, w843220 (a · j i))
    (ho : ∀ i, w843220 (o · i)) :
    w516496 (45 * (card J * (v + 1)) + w) fun x => v777704 (w733006 (o x) = ∑ j, w733006 (a x j)) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact (w781441 (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [w410035]
  obtain ⟨n, h1, h2⟩ := w468971 (card J)
  obtain ⟨s, hs, ht⟩ := v454483 (J := J) (v := v) n
  refine (w505707 (G := Unit) (w := v + n) (v := fun x _ => ∑ j, w733006 (a x j))
    (p := fun x c => w733006 (o x) = c ()) (fun x _ => w342088 h1 _)
    (w624417 fun b => ht univ (ι ⊕ Unit × Fin (v + n)) (fun x => a fun i => x (.inl i))
      (fun x i => x (.inr (b, i))) h1 (fun j i => (ha j i).w876644 Sum.inl) fun i => w843220.v910903 _)
    (w781441 (fun i => (ho i).w876644 Sum.inl) fun i => w843220.v910903 (Sum.inr ((), i)))).mono ?_ fun x => rfl
  have h3 : 2 ^ n ≤ 3 * card J := by have : 0 < card J := Fintype.card_pos; omega
  have h4 := Nat.mul_le_mul_right (15 * (v + 1)) h3
  have h5 : 3 * card J * (15 * (v + 1)) = 45 * (card J * (v + 1)) := by ring
  simp only [Fintype.card_unit]; omega

omit [Nonempty ι] in
lemma w268307 (a : J → F) : wt a = ∑ j, w733006 fun _ : Fin 1 => a j := by
  rw [wt, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases w506225 (a j) with e | e <;> simp [e, w410035, ZMod.val_one]

omit V [Nonempty ι] in
lemma w569586 (a : J → F) : wt a ≤ card J := card_le_univ _

lemma v655071 {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F} (ha : ∀ j, w843220 (a · j))
    (ho : ∀ i, w843220 (o · i)) : w516496 (90 * card J + w) fun x => v777704 (w733006 (o x) = wt (a x)) :=
  (w941198 (a := fun x j (_ : Fin 1) => a x j) (fun j _ => ha j) ho).mono (by omega) fun x => by rw [w268307]

def w742702 {n : ℕ} (j : Fin n) : Fin n := ⟨j - 1, (Nat.sub_le _ _).trans_lt j.2⟩

lemma w393807 {n N : ℕ} (o : Fin n → F) : (∀ j, o j = v777704 (j.1 < N)) ↔
    (∀ j, o j = 1 → o (w742702 j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [w381184]
  have key : (∀ j, o j = 1 → o (w742702 j) = 1) → ∀ j : Fin n, j.1 < wt o ↔ o j = 1 := fun h j => by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi => ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) (h _ hi)]
  have hn : wt o ≤ n := (w569586 o).trans_eq (Fintype.card_fin n)
  constructor
  · intro h
    have mono : ∀ j, o j = 1 → o (w742702 j) = 1 := fun j hj => (h _).2 ((Nat.sub_le _ _).trans_lt ((h j).1 hj))
    refine ⟨mono, not_lt.1 fun l => ?_, fun l j => ?_⟩
    · exact lt_irrefl N ((h ⟨N, l.trans_le hn⟩).1 ((key mono _).1 l))
    · rcases hn.eq_or_lt with e | l'
      · exact (key mono j).1 (j.2.trans_eq e.symm)
      · exact absurd ((key mono ⟨_, l'⟩).2 ((h _).2 l)) (lt_irrefl _)
  · rintro ⟨mono, h1, h2⟩ j
    rcases h1.eq_or_lt with e | l
    · rw [← key mono, e]
    · exact iff_of_true (h2 l j) (((key mono j).2 (h2 l j)).trans l)

omit [Nonempty ι] in
lemma w281736 {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, w843220 (a · i))
    (ho : ∀ i, w843220 (o · i)) : w516496 (200 * (n + w + 1)) fun x => v777704 (∀ j, o x j = v777704 (j.1 < w733006 (a x))) := by
  have c : ∀ t, w843220 fun x : ι ⊕ Option (Fin (n + w)) → F => x (.inr t) := fun t => w843220.v910903 _
  have ho' := fun j => (ho j).w876644 (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  have ha' := w082951 (w := n + w) fun j => (ha j).w876644 (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  refine w550935 (w243959 (w782360 (w782360 (v655071 ho' fun i => c (some i))
    (w285766.w452360 (n + w) (fun i => c (some i)) ha' (w843220.const 0) (c none)))
    (w782360 (w624417 fun j => w722664 (ho' j) (ho' (w742702 j)) (ho' j) fun p q _ => p = 1 → q = 1)
    (w782360 (w285766.w452360 (n + w) (fun i => c (some i)) ha' (w843220.const 1) (w843220.const 1))
      (w624417 fun j => w722664 (c none) (ho' j) (ho' j) fun p q _ => p = 1 → q = 1))))
    (fun x t => t.elim (v777704 (wt (o x) < w733006 (a x))) (w687516 (n + w) (wt (o x)))) fun x u => ?_) (by simp; omega)
  have hlt : wt (o x) < 2 ^ (n + w) :=
    ((w569586 _).trans (by simp)).trans_lt (Nat.lt_two_pow_self (n := n + w))
  simp only [Sum.elim_inl, Sum.elim_inr, w885416 (Nat.le_add_left w n), zero_ne_one, and_false, or_false, and_true,
    true_iff, ← le_iff_lt_or_eq, w393807]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [w381184.2 (h.1 ▸ h.2), congrFun (w348184 h.1) i]
  · rintro rfl
    simp only [Option.elim, w042790 hlt, w831236, and_self]
  · rintro rfl
    simp only [Option.elim, w042790 hlt, w831236, imp_forall_iff]

end v074912
end
end w357961.v810778
