module

public import P.M52794
import P.M27676
import P.M88508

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
namespace w102351

lemma w291605 (P D : Type) [Fintype P] [Fintype D] [Nonempty D] :
    ∃ col : P → D, ∀ d, card D * #{p | col p = d} ≤ card P + card D := by
  have h0 : 0 < card D := Fintype.card_pos
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := P) (β := D × Fin (card P / card D + 1))
    (by simpa using (Nat.lt_mul_div_succ _ h0).le)
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (card_le_card_of_injOn (t := univ) (fun p => (e p).2) (fun _ _ => mem_univ _)
      fun p hp q hq r => e.injective (Prod.ext ?_ r)).trans (by simp)
    exact (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  have := Nat.mul_div_le (card P) (card D)
  exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_add]; omega)

def w668957 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma w207869 (a : ℕ) : Monotone (w668957 a) := monotone_nat_of_le_succ fun l => by
  cases l with
  | zero => exact Nat.zero_le _
  | succ l => simp only [w668957, pow_succ]; nlinarith [Nat.zero_le (a * 2 ^ l)]

lemma w217813 {a n l : ℕ} (h : w668957 a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => omega
  | succ l => rw [pow_succ, ← mul_assoc]; simp only [w668957] at h; omega

lemma w130503 (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), w668957 a m ≤ n ∧ n < w668957 a (m + 1) ↔ l = m := by
  by_cases h : n ≤ 2 ^ j * a
  swap; · exact ⟨0, (absurd · h)⟩
  have hj : n < w668957 a (j + 1) := by rw [w668957, mul_comm]; omega
  have ex : ∃ l, n < w668957 a (l + 1) := ⟨j, hj⟩
  have h1 := Nat.find_spec ex
  have h2 : w668957 a (Nat.find ex) ≤ n := by
    rcases e : Nat.find ex with _ | l
    exacts [Nat.zero_le _, not_lt.1 (Nat.find_min ex (by omega))]
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex hj)⟩, fun _ m => ⟨fun k => Fin.ext ?_, ?_⟩⟩
  · have := (w207869 a).reflect_lt (k.1.trans_lt h1)
    have := Nat.find_min' ex k.2
    simp only; omega
  · rintro rfl; exact ⟨h2, h1⟩

variable [Val]

lemma w163569 {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → w654877} (r : J → ι) (h : w516496 s Φ) (h' : w516496 s' Ψ)
    (w513829 : card J < 2 ^ w) (hn : n < 2 ^ w) :
    w516496 (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have v : ∀ t, w843220 fun x : ι ⊕ Option (Fin w) → F => x (.inr t) := fun t => w843220.v910903 _
  have hw : ∀ x : ι → F, w733006 (w687516 w (wt fun j => x (r j))) = wt fun j => x (r j) := fun x =>
    w042790 ((card_le_univ _).trans_lt w513829)
  refine w987486 (w550935 (w481191 ((w782360 (w846913 (fun j => w843220.v910903 (.inl (r j))) fun i => v (some i))
    (w285766.w452360 w (fun i => v (some i)) (fun i => w843220.const (w687516 w n i)) (w843220.const 0) (v none))).mul
    (w242364 (v none) (w609473 h .inl) (w609473 h' .inl)))) (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, w042790 hn]
  have e : ∀ u : Option (Fin w) → F, ((w733006 fun i => u (some i)) = wt (fun j => x (r j)) ∧
      (u none = 1 ↔ (w733006 fun i => u (some i)) < n)) ↔
      u = fun t => t.elim (v777704 (wt (fun j => x (r j)) < n)) (w687516 w (wt fun j => x (r j))) := fun u => by
    refine ⟨fun ⟨a, b⟩ => funext ?_, ?_⟩
    · rintro (_ | i)
      exacts [w381184.2 (a ▸ b), congrFun (w348184 a) i]
    · rintro rfl
      exact ⟨hw x, w831236.trans (iff_of_eq (congrArg (· < n) (hw x).symm))⟩
  simp only [e, w967944, Option.elim_none, w831236]

theorem w946033 : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      w416968 (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := v748064
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k w513829 hk hD => ?_⟩
  have a0 : 0 < a := Fintype.card_pos.trans_le hD
  have split : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_comm a, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ l.2)]
  have small : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l =>
    split l ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  choose P _ ν hP inj w917848 using fun l : Fin (j + 1) =>
    hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (split l ▸ w513829) ((small l).trans hk)
  replace hP : ∀ l, card (P l) ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := fun l => (hP l).trans (by gcongr; omega)
  choose col hcol using fun l => w291605 (P l) D
  choose sc w890153 using w130503 a j
  have hw : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S => (card_le_univ _).trans w513829
  have w247121 : ∀ S : J → F, w668957 a (sc (wt S)) ≤ wt S ∧ wt S ≤ a * 2 ^ (sc (wt S) : ℕ) := fun S =>
    ((w890153 _ (hw S) _).2 rfl).imp_right Nat.le_of_lt_succ
  refine ⟨Σ l, P l, inferInstance, fun S i => ⟨sc (wt S), ν _ S i⟩, fun p => col _ p.2, ?_,
    ⟨fun S _ i hi i' hi' e => inj _ S (w247121 S).2 hi hi' (by simpa using e), ?_⟩, fun S d => ?_⟩
  · rw [Fintype.card_sigma]
    refine (sum_le_sum fun l _ => hP l).trans ?_
    rw [← mul_sum, ← mul_sum, Fin.sum_univ_eq_sum_range (2 ^ ·), Nat.geomSum_eq le_rfl]
    calc c * (j + 1) * (a * ((2 ^ (j + 1) - 1) / (2 - 1))) ≤ c * (j + 1) * (a * (2 ^ j * 2)) := by gcongr; omega
      _ = 2 * c * (j + 1) * (2 ^ j * a) := by ring
      _ ≤ _ := by gcongr; omega
  swap
  · have h1 : #{i | S i = 1 ∧ col _ (ν (sc (wt S)) S i) = d} ≤ #{p | col (sc (wt S)) p = d} :=
      card_le_card_of_injOn (ν _ S) (fun i hi => by simpa using (mem_filter.1 hi).2.2)
        fun i hi i' hi' e => inj _ S (w247121 S).2 (mem_filter.1 hi).2.1 (mem_filter.1 hi').2.1 e
    refine (Nat.mul_le_mul_left _ h1).trans ((hcol _ d).trans ?_)
    have h2 := (hP _).trans (Nat.mul_le_mul_left _ (w217813 (w247121 S).1))
    have h3 : a ≤ (j + 1) * (2 * wt S + a) := by nlinarith
    nlinarith [Nat.zero_le (c * ((j + 1) * (2 * wt S + a)))]
  obtain ⟨M, hM⟩ : ∃ M, M = (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := ⟨_, rfl⟩
  have w314287 : 0 < 2 ^ j * a := by positivity
  have w335936 : c * M = c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by rw [hM]; ring
  have zero : ∀ l, w516496 (c * M) fun x : J ⊕ (J ⊕ Σ l, P l) × Kv → F =>
      v777704 (∀ (p : P l) k, x (.inr (.inr ⟨l, p⟩, k)) = 0) := fun l =>
    w550935 (w624417 fun p : P l => w624417 fun k : Kv =>
      have v := w843220.v910903 (ι := J ⊕ (J ⊕ Σ l, P l) × Kv) (.inr (.inr ⟨l, p⟩, k))
      w722664 v v v fun u _ _ => u = 0)
      (w335936 ▸ Nat.mul_le_mul ((hP l).trans (Nat.mul_le_mul_left _ (small l))) (by omega))
  have fill := fun l : Fin (j + 1) => w550935 (s' := c * M) (w609473 (κ := J ⊕ (J ⊕ Σ l, P l) × Kv) (w917848 l)
    (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) (by rw [split, w335936]; gcongr <;> omega)
  have hk' : 2 ^ j * a + 1 < 2 ^ (k + 2) := by have := Nat.two_pow_pos k; rw [pow_add]; omega
  have ht : ∀ l : Fin (j + 1), w668957 a (l + 1) < 2 ^ (k + 2) := fun l => by have := small l; rw [w668957]; omega
  have w810971 : card J + (k + 2) + 1 ≤ 4 * M := by
    have h1 : 2 ^ j * a * (k + 1) ≤ M := by
      rw [hM]; exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ j.succ_pos) (by omega)
    nlinarith [Nat.zero_le (2 ^ j * a * k), Nat.le_mul_of_pos_left k w314287]
  refine w987486 (w550935 (w613196 fun l : Fin (j + 1) => w163569 Sum.inl (w163569 Sum.inl (zero l) (fill l)
    (w := k + 2) (by omega) ((w207869 a (Nat.le_succ _)).trans_lt (ht l))) (zero l) (by omega) (ht l)) ?_) fun x => ?_
  · rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (show _ ≤ (210 * c + 88000) * M by linarith)).trans (le_of_eq ?_)
    rw [hM]; ring
  simp only [Sum.map_inl, Sum.map_inr, Prod.map_apply, id, true_and, Sigma.forall, w807731 (J := Fin (j + 1))]
  generalize hS : (fun j => x (.inl j)) = S
  simp only [congrFun hS]
  refine prod_congr rfl fun l _ => ?_
  by_cases hl : sc (wt S) = l
  · subst hl
    have h1 : wt S < w668957 a (sc (wt S) + 1) := Nat.lt_succ_of_le (w247121 S).2
    simp [w043798, (w247121 S).2, h1, (w247121 S).1.not_gt]
  · have e : ∀ v (p : P l), w043798 S (fun i => (⟨sc (wt S), ν _ S i⟩ : Σ l, P l)) v ⟨l, p⟩ = 0 := fun v p =>
      w152891 fun i _ e => hl (congrArg Sigma.fst e)
    simp only [e]
    split_ifs with h1 h2
    exacts [rfl, absurd ((w890153 _ (hw S) l).1 ⟨not_lt.1 h2, h1⟩) hl, rfl]

end w102351
end
end w357961.v810778
