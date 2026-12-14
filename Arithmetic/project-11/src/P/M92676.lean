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

lemma w832755 (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) : w043798 S ν v (ν i) = v i := by
  rw [w043798, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (w689352 fun o => n (h o.1 hi o.2)) _,
    w147641 ⟨hi, rfl⟩, one_mul]

lemma w616767 {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : w043798 S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (w689352 fun o => h ⟨i, o⟩) _

lemma w537436 {x : P × w870640 w613442 Kv → F} (h : ∀ i, x (i, v089970) ≠ 1) : w682678 x = 1 :=
  w147641 ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩

lemma w251412 (x : J × w870640 w613442 Kv → F) (hS : ∀ i, S i = x (i, v089970)) (h : Set.InjOn ν {i | S i = 1}) :
    w682678 (fun p : P × w870640 w613442 Kv => w043798 S ν (fun i => x (i, p.2)) p.1) = w682678 x := by
  have q : ∀ i, x (i, v089970) = 1 → ∀ c, w043798 S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => w832755 h ((hS i).trans m) _
  refine (w652516 (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((w616767 (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)

lemma w266221 [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F) (Φ : (V → F) → w654877) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => w043798 S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => w616767 (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (w832755 h (mem_filter.1 m).2 (Y · c)).symm)
end

lemma w951140 : ∃ c, ∀ (a j k κ : ℕ) (J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × w870640 w613442 Kv → F) → J₁ × w870640 w613442 Kv → F), card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, w263970 a κ (wt fun i => x (i, v089970)) → w682678 (Y x) = w682678 x) ∧
      w523590 (c * (j + 1) ^ 2 * 2 ^ j * a * (card w613442 + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => v777704 (w263970 a κ (wt fun i => x (i, v089970)))) (Y x) := by
  obtain ⟨c, H⟩ := v748064
  refine ⟨60 * c + 300, fun a j k κ J w613442 Kv _ _ _ w513829 hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, w915672⟩ := H J (w870640 w613442 Kv) i (2 ^ κ * a) (κ + k) (w513829.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if w263970 a κ (wt fun i => x (i, v089970)) then
    w043798 (fun i => x (i, v089970)) (ν fun i => x (i, v089970)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_ * _)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact w251412 x (fun _ => rfl) (c2 _ h.le)
  have fl : w843220 fun x : J × w870640 w613442 Kv ⊕ Unit ⊕ J₁ × w870640 w613442 Kv → F => x (.inr (.inl ())) := .v910903 _
  refine ((w560997 (act := fun x i => x (.inl (i, v089970))) (fun _ => .v910903 _) fl w513829 hk hκ).mul (w242364 fl
    (w609473 w915672 (Sum.elim (fun i => .inl (i, v089970)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (w174327 (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .v910903 _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e : card (w870640 w613442 Kv) = 2 + card w613442 + card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN : 0 < 2 ^ (κ + i) * a := by positivity
    have w306810 : card J₁ ≤ c * (κ + i + 1) * (2 ^ (κ + i) * a)           := c1.trans (by gcongr; omega)
    rw [show 2 ^ i * (2 ^ κ * a) = 2 ^ (κ + i) * a by ring, mul_assoc      _ (2 ^ _) a]
    generalize 2 ^ (κ + i) * a = N at *
    obtain ⟨M, hM⟩ : ∃ M, M = (κ + i + 1) * (card w613442 + card Kv + k + 1) := ⟨_, rfl⟩
    have hM' : 2 + card w613442 + card Kv + (κ + k) + i + 1 ≤ 3 * M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ + i) * (card w613442 + card Kv + k))]
    have h1 : 50 * (card J + 1) * (κ + i + k + 2) ≤ 50 * (2 * N) * (3 * M) := by gcongr <;> omega
    have h2 : c * (i + 1) * N * (2 + card w613442 + card Kv + (κ + k) + i + 1) ≤ c * (κ + i + 1) * N * (3 * M) := by
      gcongr; omega
    have h3 : card J₁ * (2 + card w613442 + card Kv) ≤ c * (κ + i + 1) * N * (3 * M) := Nat.mul_le_mul w306810 (by omega)
    have h4 : N * M ≤ (κ + i + 1) * (N * M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60 * c + 300) * (κ + i + 1) ^ 2 * N * (card w613442 + card Kv + k + 1) =
      (60 * c + 300) * (κ + i + 1) * N * M by rw [hM]; ring]
    linarith
  · rw [w591477, w123454]
    refine w279204 ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, w831236]
    by_cases q : w263970 a κ (wt fun i => x (.inl (i, v089970)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, w043798]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]

end
end w357961.v810778.w383403
