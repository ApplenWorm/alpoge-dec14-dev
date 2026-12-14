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
  have hD : 0 < card D := Fintype.card_pos
  have hle : card P ≤ card (D × Fin (card P / card D + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.lt_mul_div_succ _ hD).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun p => (e p).1, fun d => ?_⟩
  have h1 : #{p | (e p).1 = d} ≤ card P / card D + 1 := by
    refine (Finset.card_le_card_of_injOn (t := (univ : Finset (Fin (card P / card D + 1))))
      (fun p => (e p).2) (fun _ _ => mem_univ _) ?_).trans (by simp)
    intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact e.injective (Prod.ext (hx.trans hy.symm) hxy)
  have h2 := Nat.mul_div_le (card P) (card D)
  have h3 := Nat.mul_le_mul_left (card D) h1
  rw [mul_add, mul_one] at h3
  show card D * #{p | (e p).1 = d} ≤ card P + card D
  omega

def w668957 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => a * 2 ^ l + 1

lemma w207869 (a : ℕ) : Monotone (w668957 a) := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => simp [w668957]
  | succ l =>
    simp only [w668957]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) 1

lemma w217813 {a n l : ℕ} (h : w668957 a l ≤ n) : a * 2 ^ l ≤ 2 * n + a := by
  cases l with
  | zero => simp
  | succ m =>
    simp only [w668957] at h
    have : a * 2 ^ (m + 1) = 2 * (a * 2 ^ m) := by ring
    omega

lemma w130503 (a j n : ℕ) : ∃ l : Fin (j + 1), n ≤ 2 ^ j * a →
    ∀ m : Fin (j + 1), w668957 a m ≤ n ∧ n < w668957 a (m + 1) ↔ l = m := by
  by_cases hn : n ≤ 2 ^ j * a
  swap
  · exact ⟨0, fun h => absurd h hn⟩
  have hc : 2 ^ j * a = a * 2 ^ j := mul_comm _ _
  have hex : ∃ l, n < w668957 a (l + 1) := ⟨j, by simp only [w668957]; omega⟩
  have hj : Nat.find hex ≤ j := Nat.find_min' hex (by simp only [w668957]; omega)
  have hlo : w668957 a (Nat.find hex) ≤ n := by
    rcases h : Nat.find hex with _ | k
    · simp [w668957]
    · exact not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))
  refine ⟨⟨Nat.find hex, by omega⟩, fun _ m => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have := (w207869 a).reflect_lt (lt_of_le_of_lt h1 (Nat.find_spec hex))
    have := Nat.find_min' hex h2
    ext; simp only; omega
  · rintro rfl
    exact ⟨hlo, Nat.find_spec hex⟩

variable [Val]

lemma w163569 {ι J : Type} [Fintype J] {s s' w n : ℕ} {Φ Ψ : (ι → F) → w654877} (r : J → ι) (h : w516496 s Φ) (h' : w516496 s' Ψ)
    (w513829 : card J < 2 ^ w) (hn : n < 2 ^ w) :
    w516496 (10 * s + 10 * s' + 2000 * (card J + w + 1)) fun x => if wt (fun j => x (r j)) < n then Φ x else Ψ x := by
  have : Nonempty (ι ⊕ Option (Fin w)) := ⟨.inr none⟩
  have hW : ∀ x : ι → F, wt (fun j => x (r j)) < 2 ^ w := fun x =>
    lt_of_le_of_lt (card_filter_le _ _) (by rwa [card_univ])
  have w940701 : ∀ q : ι ⊕ Option (Fin w), w843220 fun x : ι ⊕ Option (Fin w) → F => x q :=
    fun q => ⟨q, id, fun _ => rfl⟩
  have hconst : ∀ c : F, w843220 fun _ : ι ⊕ Option (Fin w) → F => c :=
    fun c => ⟨.inr none, fun _ => c, fun _ => rfl⟩
  have h1 := w846913 (J := J) (a := fun (x : ι ⊕ Option (Fin w) → F) j => x (.inl (r j)))
    (o := fun x i => x (.inr (some i)))
    (fun _ => w940701 _) (fun _ => w940701 _)
  have h2 := w285766.w452360 w (a := fun (x : ι ⊕ Option (Fin w) → F) i => x (.inr (some i)))
    (b := fun _ => w687516 w n) (ci := fun _ => 0)
    (co := fun x => x (.inr none)) (fun _ => w940701 _) (fun _ => hconst _) (hconst 0) (w940701 _)
  have h3 := w242364 (b := fun x : ι ⊕ Option (Fin w) → F => x (.inr none)) (w940701 _) (w609473 h Sum.inl)
    (w609473 h' Sum.inl)
  refine w516496.mono (w481191 (B := Option (Fin w)) (w516496.mul (w782360 h1 h2) h3))
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) fun x => ?_
  have w254759 : ¬ ((0 : F) = 1) := by decide
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_eq_single (fun o => o.elim (v777704 (wt (fun j => x (r j)) < n)) (w687516 w (wt fun j => x (r j))))]
  · by_cases hc : wt (fun j => x (r j)) < n <;> simp [v777704, hc, w042790 (hW x), w042790 hn, w254759]
  · intro y _ hy
    simp only [v777704]
    rw [ite_eq_right ?_, zero_mul]
    rintro ⟨e1, e2⟩
    apply hy
    funext o
    cases o with
    | none =>
      simp only [Option.elim, w042790 hn, e1, w254759, and_false, or_false] at e2 ⊢
      by_cases hc : wt (fun j => x (r j)) < n
      · simp only [v777704, hc, ite_true]; exact e2.2 hc
      · simp only [v777704, hc, ite_false]
        exact (w506225 (y none)).resolve_right fun e => hc (e2.1 e)
    | some i => exact congrFun (w348184 e1) i
  · simp

theorem w946033 : ∃ c, 0 < c ∧ ∀ (J Kv D : Type) [Fintype J] [Fintype Kv] [Fintype D] [Nonempty D] (j a k : ℕ),
    card J ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → card D ≤ a →
    ∃ (P : Type) (_ : Fintype P) (ν : (J → F) → J → P) (col : P → D), card P ≤ c * (j + 1) * (2 ^ j * a) ∧
      w416968 (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv (fun _ => True) ν ∧
      ∀ S d, card D * #{i | S i = 1 ∧ col (ν S i) = d} ≤ c * (j + 1) * (2 * wt S + a) := by
  obtain ⟨c, hc⟩ := v748064
  refine ⟨210 * c + 88000, by omega, fun J Kv D _ _ _ _ j a k w513829 hk hD => ?_⟩
  have ha : 1 ≤ a := le_trans Fintype.card_pos hD
  have w462571 : ∀ l : Fin (j + 1), 2 ^ (j - l) * (a * 2 ^ (l : ℕ)) = 2 ^ j * a := fun l => by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 l.2), mul_comm]
  have w789970 : ∀ l : Fin (j + 1), a * 2 ^ (l : ℕ) ≤ 2 ^ j * a := fun l => by
    rw [← w462571 l]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hl := fun l : Fin (j + 1) => hc J Kv (j - l) (a * 2 ^ (l : ℕ)) k (by rw [w462571]; exact w513829)
    (le_trans (w789970 l) hk)
  choose w226225 w623488 w187056 hcard hinj hpc using hl
  choose cl w005232 using fun l => w291605 (w226225 l) D
  choose sc w890153 using fun n => w130503 a j n
  have hwt : ∀ S : J → F, wt S ≤ 2 ^ j * a := fun S =>
    le_trans (card_filter_le _ _) (by rw [card_univ]; exact w513829)
  have w028407 : ∀ S : J → F, w668957 a (sc (wt S)) ≤ wt S ∧ wt S < w668957 a ((sc (wt S) : ℕ) + 1) :=
    fun S => (w890153 _ (hwt S) _).2 rfl
  have w800715 : ∀ S : J → F, wt S ≤ a * 2 ^ ((sc (wt S)) : ℕ) := fun S => by
    have := (w028407 S).2; simp only [w668957] at this; omega
  refine ⟨Σ l : Fin (j + 1), w226225 l, inferInstance, fun S i => ⟨sc (wt S), w187056 (sc (wt S)) S i⟩,
    fun q => cl q.1 q.2, ?card, ?w781659, ?w300727⟩
  case card =>
    rw [Fintype.card_sigma]
    have hg : ∑ l : Fin (j + 1), 2 ^ (l : ℕ) + 1 = 2 ^ (j + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => 2 ^ l)]
      have := geom_sum_mul_add 1 (j + 1)
      norm_num at this
      exact this
    calc ∑ l, card (w226225 l) ≤ ∑ l : Fin (j + 1), c * (j + 1) * a * 2 ^ (l : ℕ) := by
          gcongr with l
          calc card (w226225 l) ≤ _ := hcard l
            _ ≤ c * (j + 1) * (a * 2 ^ (l : ℕ)) := by gcongr; omega
            _ = _ := by ring
      _ = c * (j + 1) * a * ∑ l : Fin (j + 1), 2 ^ (l : ℕ) := by rw [Finset.mul_sum]
      _ ≤ c * (j + 1) * a * 2 ^ (j + 1) := by gcongr; omega
      _ = 2 * c * ((j + 1) * (2 ^ j * a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 ^ j * a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case w300727 =>
    intro S d
    show card D * #{i | S i = 1 ∧ cl (sc (wt S)) (w187056 (sc (wt S)) S i) = d} ≤ _
    have h1 : #{i | S i = 1 ∧ cl (sc (wt S)) (w187056 (sc (wt S)) S i) = d} ≤ #{p | cl (sc (wt S)) p = d} := by
      refine Finset.card_le_card_of_injOn (fun i => w187056 (sc (wt S)) S i) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
        exact hi.2
      · intro i hi i' hi' e
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
        exact hinj _ S (w800715 S) hi.1 hi'.1 e
    have h3 := w217813 (w028407 S).1
    calc card D * #{i | S i = 1 ∧ cl (sc (wt S)) (w187056 (sc (wt S)) S i) = d}
        ≤ card D * #{p | cl (sc (wt S)) p = d} := Nat.mul_le_mul_left _ h1
      _ ≤ card (w226225 (sc (wt S))) + card D := w005232 _ d
      _ ≤ c * (j - (sc (wt S) : ℕ) + 1) * (a * 2 ^ ((sc (wt S)) : ℕ)) + a := add_le_add (hcard _) hD
      _ ≤ c * (j + 1) * (2 * wt S + a) + (j + 1) * (2 * wt S + a) := by
          gcongr
          · omega
          · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      _ = (c + 1) * ((j + 1) * (2 * wt S + a)) := by ring
      _ ≤ (210 * c + 88000) * (j + 1) * (2 * wt S + a) := by
          rw [mul_assoc (210 * c + 88000)]; exact Nat.mul_le_mul_right _ (by omega)
  case w781659 =>
    refine ⟨fun S _ i hi i' hi' e => hinj _ S (w800715 S) hi hi' (eq_of_heq (Sigma.mk.inj_iff.1 e).2), ?_⟩
    set M := (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) with hM
    have hM1 : card J + k + 3 ≤ 4 * M := by
      have e0 : 1 ≤ 2 ^ j * a := le_trans ha (Nat.le_mul_of_pos_left _ (by positivity))
      have e1 : 2 ^ j * a ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e2 : card Kv + k + j + 1 ≤ 2 ^ j * a * (card Kv + k + j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have w694113 : 2 ^ j * a * (card Kv + k + j + 1) ≤ M := by
        rw [hM, show (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) =
          (j + 1) * (2 ^ j * a * (card Kv + k + j + 1)) by ring]
        exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have w940701 : ∀ q : J ⊕ (J ⊕ (Σ l : Fin (j + 1), w226225 l)) × Kv,
        w843220 fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), w226225 l)) × Kv → F => x q := fun q => ⟨q, id, fun _ => rfl⟩
    have w512847 : ∀ l : Fin (j + 1), w516496 (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), w226225 l)) × Kv → F =>
        v777704 (∀ (p : w226225 l) (w219224 : Kv), x (.inr (.inr ⟨l, p⟩, w219224)) = 0) := fun l => by
      refine w550935 (w624417 fun p => w624417 fun w219224 => w722664 (w940701 (.inr (.inr ⟨l, p⟩, w219224)))
        (w940701 (.inr (.inr ⟨l, p⟩, w219224))) (w940701 (.inr (.inr ⟨l, p⟩, w219224))) (fun b _ _ => b = 0)) ?_
      calc card (w226225 l) * (card Kv * 1) ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by
            refine Nat.mul_le_mul ((hcard l).trans ?_) (by omega)
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (w789970 l)
        _ = c * M := by rw [hM]; ring
    have hF : ∀ l : Fin (j + 1), w516496 (c * M) fun x : J ⊕ (J ⊕ (Σ l : Fin (j + 1), w226225 l)) × Kv → F =>
        v777704 (wt (fun i => x (.inl i)) ≤ a * 2 ^ (l : ℕ) ∧ ∀ (p : w226225 l) (w219224 : Kv),
          x (.inr (.inr ⟨l, p⟩, w219224)) = ∑ i, v777704 (x (.inl i) = 1 ∧ w187056 l (fun i => x (.inl i)) i = p) *
            x (.inr (.inl i, w219224))) := fun l => by
      refine w550935 (w609473 (hpc l) (Sum.map id (Prod.map (Sum.map id (Sigma.mk l)) id))) ?_
      rw [w462571 l]
      calc c * (j - (l : ℕ) + 1) * (2 ^ j * a) * (card Kv + k + (j - (l : ℕ)) + 1)
          ≤ c * (j + 1) * (2 ^ j * a) * (card Kv + k + j + 1) := by gcongr <;> omega
        _ = c * M := by rw [hM]; ring
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have h5 := Nat.one_le_two_pow (n := k)
    have hw1 : card J < 2 ^ (k + 2) := by omega
    have w503105 : ∀ l : Fin (j + 1), w668957 a ((l : ℕ) + 1) < 2 ^ (k + 2) := fun l => by
      have := w789970 l; simp only [w668957]; omega
    have hw0 : ∀ l : Fin (j + 1), w668957 a l < 2 ^ (k + 2) := fun l =>
      lt_of_le_of_lt (w207869 a (Nat.le_succ _)) (w503105 l)
    have hT := fun l : Fin (j + 1) => w550935 (w163569 (w := k + 2) (n := w668957 a ((l : ℕ) + 1)) Sum.inl
      (w163569 (w := k + 2) (n := w668957 a l) Sum.inl (w512847 l) (hF l) hw1 (hw0 l)) (w512847 l) hw1 (w503105 l))
      (s' := (210 * c + 88000) * M) (by
        have e : (210 * c + 88000) * M = 210 * (c * M) + 88000 * M := by ring
        rw [e]; omega)
    refine w516496.mono (w613196 hT) (le_of_eq (by rw [Fintype.card_fin, hM]; ring)) fun x => ?_
    have hS := w028407 (fun i => x (.inl i))
    refine (Finset.prod_congr rfl (g := fun l : Fin (j + 1) => (v777704 (∀ (p : w226225 l) (w219224 : Kv),
        x (.inr (.inr ⟨l, p⟩, w219224)) = w043798 (fun i => x (.inl i))
          (fun i => (⟨sc (wt fun i => x (.inl i)), w187056 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
            Σ l : Fin (j + 1), w226225 l)) (fun i => x (.inr (.inl i, w219224))) ⟨l, p⟩) : w654877)) fun l _ => ?_).trans ?_
    · by_cases hl : sc (wt fun i => x (.inl i)) = l
      · subst hl
        rw [ite_eq_left hS.2, ite_eq_right (not_lt.2 hS.1)]
        congr 1
        apply propext
        simp only [w800715 (fun i => x (.inl i)), true_and, w043798, Sigma.mk.inj_iff, heq_eq_eq]
      · have hz : ∀ (p : w226225 l) (w219224 : Kv), w043798 (fun i => x (.inl i))
            (fun i => (⟨sc (wt fun i => x (.inl i)), w187056 (sc (wt fun i => x (.inl i))) (fun i => x (.inl i)) i⟩ :
              Σ l : Fin (j + 1), w226225 l)) (fun i => x (.inr (.inl i, w219224))) ⟨l, p⟩ = 0 :=
          fun p w219224 => w152891 fun i _ e => hl (congrArg Sigma.fst e)
        simp only [hz]
        by_cases h1 : wt (fun i => x (.inl i)) < w668957 a ((l : ℕ) + 1)
        · rw [ite_eq_left h1, ite_eq_left (not_le.1 fun h => hl ((w890153 _ (hwt _) l).1 ⟨h, h1⟩))]
        · rw [ite_eq_right h1]
    · rw [← w807731]
      congr 1
      apply propext
      simp only [true_and, Sigma.forall]

end w102351
end
end w357961.v810778
