module
public import P.M76823

@[expose] public section

namespace w357961.v810778.w092135
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {T η : ℕ} {w613442 Kv : Type}

abbrev w525958 (η : ℕ) (Kv : Type) := (Bool × Bool × F × v188849 η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev w602529 (η : ℕ) (w613442 Kv : Type) := v188849 η × ((Bool ⊕ w613442) ⊕ Kv) ⊕ w525958 η Kv
abbrev w092399 (η : ℕ) (w613442 : Type) := v188849 η × (Bool ⊕ w613442) ⊕ Bool × (F × v188849 η) × Option (Bool × Fin η)
def w823293 : w092399 η w613442 → w602529 η w613442 Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def w163224 (x : w602529 η w613442 Kv → F) : Fin 3 → ((F × v188849 η) ⊕ F × v188849 η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![w290239 (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
            fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim v775217 fun n => v775217 (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    w290239 (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim v775217 fun n => v775217 (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    w290239 (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim v775217 fun n => v775217 (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

private lemma w390660 {ι : Type} {c : Prop} [Decidable c] {f g : (ι → F) → F} (hf : w843220 f) (hg : w843220 g) :
    w843220 fun x => if c then f x else g x := by
  by_cases h : c <;> simpa [h]

lemma w636151 (q p) : w843220 fun x : w602529 η w613442 Kv → F => w163224 x q p := by
  have : Nonempty (w602529 η w613442 Kv) := ⟨.inl (0, .inl (.inl true))⟩
  fin_cases q <;> refine w189139 (fun n => ?_) (fun n => ?_) (fun n k => ?_) (fun n k => ?_) p <;>
    rcases n with n | n <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    first
    | exact w843220.v910903 _
    | exact w843220.const _
    | exact w390660 (w843220.v910903 _) (w843220.const _)
    | (cases k <;> first | exact w843220.v910903 _ | exact w843220.const _)

variable [Fintype w613442] [Fintype Kv]

def w882117 (G : w207321 T η) (y : v188849 T × w602529 η w613442 Kv → F) : Prop := ∀ (s : Bool) (n : F × v188849 η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.v156606 s n.2, .inr ((s, false, n), r))

lemma w611015 (G : w207321 T η) :
    w516496 (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : v188849 T × w602529 η w613442 Kv → F => v777704 (w882117 G y) := by
  have h (j : Bool × F × v188849 η) := w782360
    (w624417 fun k : Kv => w722664 (w843220.v910903 (ι := v188849 T × w602529 η w613442 Kv) (0, .inr ((j.1, false, j.2), .inl none)))
      (w843220.v910903 (0, .inr ((j.1, false, j.2), .inr k))) (w843220.v910903 (0, .inr ((j.1, false, j.2), .inl none)))
      fun a b _ => a ≠ 1 → b = 0)
    (w624417 fun r : Option (Bool × Fin η) ⊕ Kv =>
      w722664 (w843220.v910903 (ι := v188849 T × w602529 η w613442 Kv) (0, .inr ((j.1, true, j.2), r)))
        (w843220.v910903 (G.v156606 j.1 j.2.2, .inr ((j.1, false, j.2), r))) (w843220.v910903 (0, .inr ((j.1, true, j.2), r)))
        fun a b _ => a = b)
  refine (w624417 h).mono (le_of_eq ?_) fun y => ?_
  · simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, ZMod.card]
    ring
  · simp only [w882117, Prod.forall]

lemma w637217 (G : w207321 T η) (m : (w506622 T η → Bool ⊕ w613442 → F) → Bool → w506622 T η → v188849 η) (ok : ∀ c, w071100 c → G.v364617 c (m c))
    (x : v188849 T → v188849 η × ((Bool ⊕ w613442) ⊕ Kv) → F) : w362597 x = ∑ u : v188849 T → w525958 η Kv → F,
      (v777704 ((fun s (p : w581521 T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.w556193 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          w071100 fun (j : w506622 T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, v777704 (w882117 G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      w034797 fun g p => w163224 (Sum.elim (x g) (u g)) p.1 p.2 := by
  rw [w362597, w857245]
  simp only [w034797, Fin.prod_univ_three, w163224, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, w864253, w781523, ← w935483, Sum.elim_inl, Sum.elim_inr]
  let c : w506622 T η → Bool ⊕ w613442 → F := fun j t => x j.1 (j.2, .inl t)
  let v : w506622 T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → w581521 T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.w556193 c (m c) s p) (v481252 (w696799 c) (G.w238639 c (m c) s) v p)
  let u₀ : v188849 T → w525958 η Kv → F := fun g q =>
    cond q.1.2.1 (G.w686044 q.1.1 (full q.1.1) g q.1.2.2) (full q.1.1 (g, q.1.2.2)) q.2
  refine (w285766.w963056 u₀ fun u => ?_).symm
  constructor
  · rintro ⟨⟨⟨w736258, w624778⟩, hw⟩, hp⟩
    have hc : ∀ s g n t, u g ((s, false, n), .inl t) = G.w556193 c (m c) s (g, n) t := fun s g n t =>
      congrFun (congrFun (congrFun w736258 s) (g, n)) t
    have hr : ∀ s g n r, u g ((s, true, n), r) = u (g + G.v156606 s n.2) ((s, false, n), r) := fun s g n r => by
      simpa only [add_zero, Sum.elim_inr] using (hw g s n).2 r
    have h0 : ∀ s g n k, G.w556193 c (m c) s (g, n) none ≠ 1 → u g ((s, false, n), .inr k) = 0 := fun s g n k h => by
      have := (hw g s n).1 k
      simp only [add_zero, Sum.elim_inr, hc] at this
      exact this h
    have key := (w207321.w024891 w624778 (ok c w624778) v fun s p k => u p.1 ((s, false, p.2), .inr k)).1
      ⟨fun s p h => funext fun k => h0 s p.1 p.2 k h, fun g => ?_, fun g => ?_, fun g => ?_⟩
    rotate_left
    · have := (hp g).1.1
      simp only [hc] at this
      exact this
    · have := (hp g).1.2
      simp only [hr, hc] at this
      exact this
    · have := (hp g).2
      simp only [hr, hc] at this
      exact this
    refine ⟨funext fun g => funext fun q => ?_, w624778, key.2⟩
    obtain ⟨⟨s, b, n⟩, r⟩ := q
    have e : ∀ g, u g ((s, false, n), r) = full s (g, n) r := fun g => by
      rcases r with t | k
      · exact hc s g n t
      · exact congrFun (congrFun (key.1 s) (g, n)) k
    cases b
    · exact e g
    · rw [hr]
      exact e _
  · rintro ⟨rfl, w624778, hmt⟩
    obtain ⟨h0, h1, h2, h3⟩ :=
      (w207321.w024891 w624778 (ok c w624778) v fun s => v481252 (w696799 c) (G.w238639 c (m c) s) v).2 ⟨fun _ => rfl, hmt⟩
    refine ⟨⟨⟨rfl, w624778⟩, fun g s n => ⟨fun k h => ?_, fun r => ?_⟩⟩, fun g => ⟨⟨h1 g, h2 g⟩, h3 g⟩⟩
    · simp only [add_zero, Sum.elim_inr] at h ⊢
      exact congrFun (h0 s (g, n) h) k
    · simp only [add_zero, Sum.elim_inr]
      rfl

lemma w812746 (hc : w311447) (w613442 Kv : Type) [Fintype w613442] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card w613442 + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    w777142 (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (w362597 (T := T) (J := v188849 η) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Fin 3) (J := (F × v188849 η) ⊕ F × v188849 η) (w613442 := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := w608066 h1
  obtain ⟨m, hm, hpc⟩ := G.w592482 hc w613442 (by omega) h2
  have hy : card w613442 + T ≤ (card w613442 + T) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hK : card (w092399 η w613442) < x := calc
    card (w092399 η w613442) = 2 ^ η * (2 + card w613442 + 4 * (2 * η + 1)) := by
      simp [w092399, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
      ring
    _ ≤ 2 ^ η * (15 * (card w613442 + T)) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ η * (10 ^ 16 * (card w613442 + T) ^ 5) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hy)) (by positivity)
    _ = 10 ^ 16 * 2 ^ η * (card w613442 + T) ^ 5 := by ring
    _ ≤ x := h3
  have hle : 10 ^ 16 * (2 ^ T * 2 ^ η) * (card w613442 + T) ^ 5 ≤ x * 2 ^ T := by
    rw [show 10 ^ 16 * (2 ^ T * 2 ^ η) * (card w613442 + T) ^ 5 = 2 ^ T * (10 ^ 16 * 2 ^ η * (card w613442 + T) ^ 5) by ring,
      mul_comm x]
    exact Nat.mul_le_mul_left _ h3
  have w736258 := hpc (v188849 T × w092399 η w613442) (fun z j t => z (j.1, .inl (j.2, t)))
    (fun z s p t => z (p.1, .inr (s, p.2, t))) (fun _ _ => w843220.v910903 _) (fun _ _ _ => w843220.v910903 _)
  refine ⟨w525958 η Kv, inferInstance, fun y : v188849 T → w602529 η w613442 Kv → F =>
      v777704 ((fun s (p : w581521 T η) t => y p.1 (.inr ((s, false, p.2), .inl t))) =
              G.w556193 (fun j t => y j.1 (.inl (j.2, .inl t))) (m fun j t => y j.1 (.inl (j.2, .inl t))) ∧
        w071100 fun (j : w506622 T η) t => y j.1 (.inl (j.2, .inl t))) * ∏ g, v777704 (w882117 G fun p => y (g + p.1) p.2),
    fun y p => w163224 y p.1 p.2, le_of_eq ?_, ?_, fun y => (w849728.v777704 _).mul (w849728.v227210 fun _ => w849728.v777704 _),
    fun _ => w636151 _ _, fun y => w637217 G m hm y⟩
  · simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
    ring
  · exact ((w379299.v425603 hT (fun _ => w550935 w736258 hle) hK h4).w876644 w823293).mul (w379299.v376620 (w599661 (w611015 G)))

theorem w278707 (hc : w311447) (T N : ℕ) (J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (w513829 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card w613442 + T) ^ 8 ≤ 2 ^ T) :
    w777142 (100 * N * (card Kv + (card w613442 + T) ^ 12)) (N * (card w613442 + T) ^ 10) (100 * N * (card Kv + card w613442 + T))
      (w362597 (T := T) (J := J) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Fin 3) (J := Fin (16 * N)) (w613442 := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := le_trans Nat.one_le_two_pow h1
  have w634868 : 4 ≤ (card w613442 + T) ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hA1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hA2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    omega
  have w387727 : T / 2 + 1 ≤ Nat.log 2 N + 1 := by
    have := Nat.le_log_of_pow_le (by norm_num) h1
    omega
  have w527486 : Nat.log 2 N + 1 < T := by
    have h4 : N * 4 ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ w634868) h2
    have e : 2 ^ T = 2 ^ (T - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : N ≠ 0) (show N < 2 ^ (T - 1) by omega)
    omega
  generalize Nat.log 2 N + 1 = η at hA1 hA2 w387727 w527486
  set y := card w613442 + T with hy
  have w083031 : T ≤ y := by omega
  have hx3 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 := calc
    10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
    _ = N * (2 * 10 ^ 16) * y ^ 5 := by ring
    _ ≤ N * y ^ 3 * y ^ 5 := by
      gcongr
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ^ 8 ≤ y) 3)
    _ = N * y ^ 8 := by ring
  refine w777142.mono (((w641511 ?_).trans (w812746 hc w613442 Kv hT w387727 w527486.le hx3 h2)).trans (w562442 ?_ ?_)) ?_ ?_ ?_
  · simp [ZMod.card]
    omega
  · simp [ZMod.card]
    omega
  · simp
    omega
  · have e1 : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := calc
      N * y ^ 8 * T ^ 4 ≤ N * y ^ 8 * y ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w083031 4)
      _ = N * y ^ 12 := by ring
    have e2 : 4 * 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 4 * (2 * N) * (2 * card Kv + 2 * T + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have w694113 : N * T ≤ N * y ^ 12 := Nat.mul_le_mul_left _ (le_trans w083031 (Nat.le_self_pow (by norm_num) _))
    have w033666 : N ≤ N * y ^ 12 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · simp only [zero_add, add_zero]
    calc N * y ^ 8 * T ^ 2 ≤ N * y ^ 8 * y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w083031 2)
      _ = N * y ^ 10 := by ring
  · have w574061 : 8 * 2 ^ η * (2 * η + 1 + card Kv) ≤ 8 * (2 * N) * (2 * T + 1 + card Kv) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have w727708 : N ≤ N * T := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

end
end w357961.v810778.w092135
