module

public import P.M88508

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
  · refine w987486 (v810778.w285766.w452360 w ha (fun i => w843220.const (w687516 w c i)) (w843220.const 0) (w843220.const 1)) fun x => ?_
    simp [w042790 hc]
  · exact w987486 w051011 fun x => w147641 ((w513146 _).trans_le (not_lt.1 hc))

lemma w612467 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, w843220 (a · i)) (c : ℕ) :
    w516496 (5 * w + 1) fun x => v777704 (c ≤ w733006 (a x)) := by
  by_cases hc : c < 2 ^ w
  · refine w987486 (v810778.w285766.w452360 w ha (fun i => w843220.const (w687516 w c i)) (w843220.const 0) (w843220.const 0)) fun x => ?_
    simp [w042790 hc]
  · refine w987486 (w550935 (w722664 (w843220.const 0) (w843220.const 0) (w843220.const 0) fun _ _ _ => False) (by omega))
      fun x => w279204 (iff_false_intro fun h => hc (h.trans_lt (w513146 _)))

lemma w918325 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, w843220 (a · i)) (h off H : ℕ) :
    w516496 (10 * w + 2) fun x => v777704 (off < h + w733006 (a x) ∧ h + w733006 (a x) ≤ H + off) :=
  (w782360 (w612467 ha (off + 1 - h)) (w853824 ha (H + off + 1 - h))).mono (by omega)
    fun x => w279204 (by omega)

omit [Val] in
lemma w154466 (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (v777704 (v777704 (k.1 < m) = (0 : F) → z k = 0) : w654877) =
    2 ^ min n m := by
  have one : ∀ k : ℕ, ∑ y : F, (v777704 (v777704 (k < m) = (0 : F) → y = 0) : w654877) = if k < m then 2 else 1 := fun k => by
    rw [show (univ : Finset F) = {0, 1} from rfl]
    by_cases h : k < m <;> simp [h, one_add_one_eq_two]
  rw [w763400 fun (k : Fin n) (y : F) => (v777704 (v777704 (k.1 < m) = (0 : F) → y = 0) : w654877)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2 : w654877) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp

lemma w108178 [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, w843220 (a · i)) (n : ℕ) :
    w516496 (1003 * (n + w + 1)) fun x => 2 ^ min n (w733006 (a x)) := by
  have w281736 := w393114 (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).w876644 Sum.inl)
    fun _ => w843220.v910903 _
  have free := w481191 (ι := ι ⊕ Fin n) (B := Fin n) (w613196 fun k : Fin n =>
    w722664 (w843220.v910903 (.inl (.inr k))) (w843220.v910903 (.inr k)) (w843220.v910903 (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (w481191 (w281736.mul free)).mono (by simp; omega) fun x => ?_
  rw [← w154466, ← w967944 (fun k : Fin n => (v777704 (k.1 < w733006 (a x)) : F))
    fun o => ∑ z : Fin n → F, ∏ k, (v777704 (o k = 0 → z k = 0) : w654877)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (w279204 funext_iff.symm)

omit [Val] in
lemma w308167 (z : Fin (T + w) → F) : w733006 (fun k => z (Fin.natAdd T k)) = w733006 z / 2 ^ T := by
  have e : w733006 z = w733006 (fun k => z (Fin.castAdd w k)) + 2 ^ T * w733006 fun k => z (Fin.natAdd T k) := by
    simp only [w410035, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (w513146 _), zero_add]

lemma w421494 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, w843220 (a · i))
    (hd : ∀ i, w843220 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → w654877, w516496 (1100 * (n + T + w + 1)) f ∧
      ∀ x, w733006 (a x) ≤ off → f x = 2 ^ min n ((off - w733006 (a x) + w733006 (ad x)) / 2 ^ T) := by
  let B := Bool × Fin (T + w)
  have v : ∀ t, w843220 fun x : ι ⊕ B → F => x (.inr t) := fun t => w843220.v910903 _
  have w502888 := w195602 (T + w) (ι := ι ⊕ B) (a := fun _ => w687516 (T + w) off)
    (b := fun x => v758983 (T + w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => w843220.const _) (w082951 fun i => (hd i).w876644 Sum.inl) (fun _ => v _) (w843220.const 0)
  have w915083 := w195602 (T + w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => v758983 (T + w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (w082951 fun i => (ha i).w876644 Sum.inl) (fun _ => v _) (w843220.const 0)
  have pow := w108178 (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, w550935 (w481191 ((w782360 w502888 w915083).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have w641148 : off + w733006 (ad x) < 2 ^ (T + w) := by
    have := w513146 (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p * q)]
  let b₀ : B → F := fun t => w687516 (T + w) (cond t.1 (off - w733006 (a x) + w733006 (ad x)) (off + w733006 (ad x))) t.2
  have h0 : w733006 (fun k => b₀ (false, k)) = off + w733006 (ad x) := w042790 w641148
  have h1 : w733006 (fun k => b₀ (true, k)) = off - w733006 (a x) + w733006 (ad x) :=
    w042790 (k := off - w733006 (a x) + w733006 (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, w885416 (Nat.le_add_right T w), w885416 (Nat.le_add_left w T),
    w042790 (show off < 2 ^ (T + w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← w308167, ← w967944 b₀ fun b => (2 : w654877) ^ min n (w733006 fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (w279204 ?_)
  change w733006 (fun k => b (false, k)) = off + w733006 (ad x) ∧
    w733006 (fun k => b (false, k)) = w733006 (fun k => b (true, k)) + w733006 (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (w348184 h.1) k
    · exact congrFun (w348184 (show w733006 (fun k => b (true, k)) = off - w733006 (a x) + w733006 (ad x) by omega)) k
  · rintro rfl
    omega

omit [Val] in
lemma w677397 {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q + g) / N) N
    have h2 := sum_range_succ' (fun g => (q + g) / N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have : ∀ g, q + 1 + g = q + (g + 1) := fun g => by omega
    simp only [this]; omega

omit [Val] in
lemma w887932 {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : v188849 T, min n ((q + w733006 g) / 2 ^ T) = q := by
  have h : ∀ g : v188849 T, min n ((q + w733006 g) / 2 ^ T) = (q + w733006 g) / 2 ^ T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := w513146 g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (w677397 (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q + g) / 2 ^ T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl

lemma w130092 [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, w843220 (a · i))
    (hd : ∀ i, w843220 (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (v188849 T → ι → F) → w654877, w851932 (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, w733006 (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, e⟩ := w421494 ha hd n hoff
  refine ⟨_, v708981.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [w887932 (by omega)]

end
end w357961.v810778.w830823
