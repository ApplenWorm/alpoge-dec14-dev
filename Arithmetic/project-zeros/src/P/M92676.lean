module

public import P.M44042
public import P.M83122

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

abbrev w870640 (w613442 Kv : Type) := (Bool ⊕ w613442) ⊕ Kv
abbrev v089970 {w613442 Kv : Type} : w870640 w613442 Kv := .inl (.inl true)

section
variable {J P V w613442 Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma w832755 (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) :
    w043798 S ν v (ν i) = v i := by
  rw [w043798, Fintype.sum_eq_single i fun j hj => by
    rw [w689352 fun e => hj (h e.1 hi e.2), zero_mul]]
  simp [hi]

lemma w616767 {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : w043798 S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [w689352 fun e => h ⟨j, e⟩, zero_mul]

lemma w537436 {x : P × w870640 w613442 Kv → F} (h : ∀ i, x (i, v089970) ≠ 1) : w682678 x = 1 :=
  w147641 ⟨fun i hi => absurd hi (h i), fun i _ m => absurd m.1 (h i)⟩

lemma w251412 (x : J × w870640 w613442 Kv → F) (hS : ∀ i, S i = x (i, v089970))
    (h : Set.InjOn ν {i | S i = 1}) :
    w682678 (fun p : P × w870640 w613442 Kv => w043798 S ν (fun i => x (i, p.2)) p.1) = w682678 x := by
  rw [w652516 (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p hp => by_contra fun n =>
    zero_ne_one ((w616767 (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans
      hp)) fun _ i hi => ?_, Fintype.prod_unique]
  have e := w832755 h ((hS _).trans hi)
  exact ⟨fun _ => e _, fun _ => e _, fun _ _ _ => rfl, fun j hj =>
    ⟨h ((hS _).trans hi) ((hS _).trans hj), forall_congr' fun _ => by
      dsimp only; rw [e, w832755 h ((hS _).trans hj)]⟩⟩

lemma w266221 [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F)
    (Φ : (V → F) → w654877) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => w043798 S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h)
    (fun _ _ => mem_univ _) (fun p _ hp => ?_) fun i hi => ?_).symm
  · rw [← h0]; congr 1; funext c
    exact w616767 (fun ⟨i, a, b⟩ => hp ⟨i, by simpa using a, b⟩) _
  · congr 1; funext c; exact (w832755 h (by simpa using hi) (Y · c)).symm
end

lemma w951140 : ∃ c, ∀ (a j k κ : ℕ) (J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × w870640 w613442 Kv → F) → J₁ × w870640 w613442 Kv → F),
      card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, w263970 a κ (wt fun i => x (i, v089970)) → w682678 (Y x) = w682678 x) ∧
      w523590 (c * (j + 1) ^ 2 * 2 ^ j * a * (card w613442 + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => v777704 (w263970 a κ (wt fun i => x (i, v089970)))) (Y x) := by
  obtain ⟨c, hc⟩ := v748064
  refine ⟨60 * c + 300, fun a j k κ J w613442 Kv _ _ _ w513829 ha a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  have hJ' : card J ≤ 2 ^ i * (2 ^ κ * a) := w513829.trans_eq (by rw [pow_add]; ring)
  obtain ⟨J₁, _, ν, c1, c2, w915672⟩ := hc J (w870640 w613442 Kv) i (2 ^ κ * a) (κ + k) hJ'
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ ha)
  refine ⟨J₁, inferInstance, fun x => if w263970 a κ (wt fun i => x (i, v089970)) then
      fun q => w043798 (fun i => x (i, v089970)) (ν fun i => x (i, v089970)) (fun i => x (i, q.2)) q.1
    else 0, ?_, fun x hx => ?_, ?_⟩
  · exact c1.trans (by rw [← mul_assoc]; gcongr <;> omega)
  · simp only [hx, ↓reduceIte]; exact w251412 x (fun _ => rfl) (c2 _ hx.le)
  unfold w523590
  refine w516496.mono (w516496.mul (w560997 (act := fun z i => z (.inl (i, v089970)))
    (o := fun z => z (.inr (.inl ()))) (fun _ => w843220.v910903 _) (w843220.v910903 _) w513829 ha hκ)
    (w242364 (w843220.v910903 (.inr (.inl ())))
    (w609473 w915672 (Sum.elim (fun j => .inl (j, v089970)) fun q => Sum.elim (fun j => .inl (j, q.2))
      (fun p => .inr (.inr (p, q.2))) q.1))
    (w174327 (f := fun z q => z (.inr (.inr q))) (g := fun _ _ => 0) (fun _ => w843220.v910903 _)
      fun _ => (w843220.v910903 (.inr (.inl ()))).map fun _ => 0))) ?_ fun z => ?_
  · have e1 : card J₁ ≤ c * (κ + i + 1) * (2 ^ i * (2 ^ κ * a)) :=
      c1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega))
        (Nat.le_mul_of_pos_left _ (by positivity)))
    have e2 : 0 < 2 ^ i * (2 ^ κ * a) := by positivity
    have hM : κ + i + k + 1 + (card w613442 + card Kv) ≤ (κ + i + 1) * (card w613442 + card Kv + k + 1) := by
      nlinarith [Nat.zero_le ((κ + i) * (card w613442 + card Kv + k))]
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    calc _ ≤ (60 * c + 300) * ((κ + i + 1) * ((2 ^ i * (2 ^ κ * a)) *
          ((κ + i + 1) * (card w613442 + card Kv + k + 1)))) := ?_
      _ = _ := by ring
    generalize 2 ^ i * (2 ^ κ * a) = N at hJ' e1 e2 ⊢
    generalize (κ + i + 1) * (card w613442 + card Kv + k + 1) = M at hM ⊢
    calc _ ≤ 50 * (2 * N) * (2 * M) + (10 * (c * (κ + i + 1) * N * (3 * M)) +
          10 * (c * (κ + i + 1) * N * (3 * M))) := by gcongr <;> omega
      _ ≤ _ := by nlinarith [Nat.le_mul_of_pos_left (N * M) (show 0 < κ + i + 1 by omega),
        Nat.zero_le (N * M)]
  · have key : ∀ g h : Unit ⊕ J₁ × w870640 w613442 Kv → F,
        g = h ↔ g (.inl ()) = h (.inl ()) ∧ ∀ q, g (.inr q) = h (.inr q) :=
      fun _ _ => ⟨fun e => e ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨a, b⟩ => funext fun t => by
        rcases t with _ | q; exacts [a, b q]⟩
    simp only [w591477, w123454, key, Sum.elim_inl, Sum.elim_inr]
    refine w279204 ?_
    by_cases hC : w263970 a κ (wt fun i => z (.inl (i, v089970))) <;>
      by_cases ho : z (.inr (.inl ())) = 1 <;>
      simp [hC, ho, w263970.le, w043798, funext_iff, Prod.forall]

end
end w357961.v810778.w383403
