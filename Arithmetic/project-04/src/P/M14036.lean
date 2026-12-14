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

lemma w636151 (q p) : w843220 fun x : w602529 η w613442 Kv → F => w163224 x q p := by
  have : Nonempty (w602529 η w613442 Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine w189139 ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .v910903 _
    | exact .const _
    | exact w843220.v740925 (fun _ => .v910903 _) fun _ => .const _
    | exact fun _ => .v910903 _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .v910903 _])

variable [Fintype w613442] [Fintype Kv]

def w882117 (G : w207321 T η) (y : v188849 T × w602529 η w613442 Kv → F) : Prop := ∀ (s : Bool) (n : F × v188849 η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.v156606 s n.2, .inr ((s, false, n), r))

lemma w611015 (G : w207321 T η) :
    w516496 (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : v188849 T × w602529 η w613442 Kv → F => v777704 (w882117 G y) := by
  refine w550935 (w624417 fun s => w624417 fun n => w782360
    (w624417 fun k => w722664 (.v910903 _) (.v910903 _) (.v910903 (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (w624417 fun r => w722664 (.v910903 _) (.v910903 _) (.v910903 (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

lemma w637217 (G : w207321 T η) (m : (w506622 T η → Bool ⊕ w613442 → F) → Bool → w506622 T η → v188849 η) (ok : ∀ c, w071100 c → G.v364617 c (m c))
    (x : v188849 T → v188849 η × ((Bool ⊕ w613442) ⊕ Kv) → F) : w362597 x = ∑ u : v188849 T → w525958 η Kv → F,
      (v777704 ((fun s (p : w581521 T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.w556193 (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          w071100 fun (j : w506622 T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, v777704 (w882117 G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      w034797 fun g p => w163224 (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [w362597, w034797, w857245 fun p : w506622 T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, w163224, Matrix.cons_val,
    w864253, w781523, w123454, w882117, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc : (fun (j : w506622 T η) t => x j.1 (j.2, .inl t)) = c
  have hc' : ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v : w506622 T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → w581521 T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.w556193 c (m c) s p) (v481252 (w696799 c) (G.w238639 c (m c) s) v p)
  refine (w285766.w963056 (fun g p => cond p.1.2.1 (G.w686044 p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h : w071100 c => w207321.w024891 h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e' : ∀ s g n t, u g ((s, false, n), .inl t) = G.w556193 c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have w694113 : ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [w694113 s g n r, (w g s n r).trans (w694113 ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, w478572⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, w478572⟩

lemma w812746 (hc : w311447) (w613442 Kv : Type) [Fintype w613442] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card w613442 + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    w777142 (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (w362597 (T := T) (J := v188849 η) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Fin 3) (J := (F × v188849 η) ⊕ F × v188849 η) (w613442 := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := w608066 h1
  obtain ⟨m, ok, hm⟩ := G.w592482 hc w613442 (by omega) h2
  have w917848 := hm (v188849 T × w092399 η w613442) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .v910903 _) fun _ _ _ => .v910903 _
  have hx : card (w092399 η w613442) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a : card w613442 + T ≤ (card w613442 + T) ^ 5 := Nat.le_self_pow (by omega) _
    have b : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    generalize 2 ^ η = n, (card w613442 + T) ^ 5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n * card w613442)]
  have w425014 := ((w379299.v425603 (I := Unit) hT (fun _ => w550935 w917848 (by nlinarith [Nat.mul_le_mul_right (2 ^ T) h3])) hx h4).w876644
    (w823293 (Kv := Kv))).mul (w379299.v376620 (w599661 (w611015 (w613442 := w613442) (Kv := Kv) G)))
  refine ⟨w525958 η Kv, inferInstance, _, fun y p => w163224 y p.1 p.2, ?_, w425014,
    fun y => (w849728.v777704 _).mul (w849728.v227210 fun _ => w849728.v777704 _), fun p => w636151 _ _, w637217 G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem w278707 (hc : w311447) (T N : ℕ) (J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (w513829 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card w613442 + T) ^ 8 ≤ 2 ^ T) :
    w777142 (100 * N * (card Kv + (card w613442 + T) ^ 12)) (N * (card w613442 + T) ^ 10) (100 * N * (card Kv + card w613442 + T))
      (w362597 (T := T) (J := J) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Fin 3) (J := Fin (16 * N)) (w613442 := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩ : ∃ η, N < 2 ^ η ∧ 2 ^ η ≤ 2 * N := ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy : card w613442 + T = y at h2 ⊢
  have w223984 : 10 ^ 8 ≤ y := by omega
  have w273586 : y ≤ y ^ 8 := Nat.le_self_pow (by omega) _
  have w694113 : T / 2 + 1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have w033666 : η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (w223984.trans w273586)])
  have w574061 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 :=
    calc 10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
      _ = N * (2 * 10 ^ 16 * y ^ 5) := by ring
      _ ≤ N * (y ^ 3 * y ^ 5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left w223984 3)
      _ = _ := by ring
  have H := ((w641511 (J' := v188849 η) (w513829.trans (by simpa using e1.le))).trans
    (w812746 hc w613442 Kv hT w694113 w033666.le (hy ▸ w574061) h2)).trans
    (w562442 (J' := Fin (16 * N)) (w221716 := Fin T) (by simp; omega) (by simp; omega))
  have t : ∀ a, N * y ^ 8 * T ^ a ≤ N * y ^ (8 + a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have w109605 : y ≤ y ^ 12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := t 4
    have b : 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 2 * N * (2 * card Kv + 2 * y ^ 12) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * y ^ 12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N * y ^ 8 * T ^ 4 = p, 2 ^ η * (2 * card Kv + 2 * η + 1) = q, y ^ 12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N * card Kv)]
  · have b : 2 ^ η * (2 * η + 1 + card Kv) ≤ 2 * N * (2 * T + card Kv) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N * card Kv), Nat.zero_le (N * card w613442)]

end
end w357961.v810778.w092135
