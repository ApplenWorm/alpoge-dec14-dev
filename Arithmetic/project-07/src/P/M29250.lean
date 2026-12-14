module

public import P.M92676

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

variable {Q J B J' w613442 Kv : Type} {j : ℕ}

def w609506 (t : Fin j → F) : w870640 (Fin j ⊕ w613442) Kv → F ⊕ w870640 w613442 Kv :=
  Sum.elim (Sum.elim (fun b => .inr (.inl (.inl b))) (Sum.elim (fun s => .inl (t s)) fun k => .inr (.inl (.inr k))))
    fun v => .inr (.inr v)

lemma w229843 [Fintype Q] [Fintype B] (w721243 : Q → B) (tg : Q → Fin j → F) (pl : Q → J → J')
    (h1 : ∀ q q', w721243 q = w721243 q' → tg q = tg q' → q = q') (h2 : ∀ q, (pl q).Injective)
    (z : Q × J × w870640 w613442 Kv → F) (z' : B × J' × w870640 (Fin j ⊕ w613442) Kv → F)
    (hz : ∀ q i c, z' (w721243 q, pl q i, c) = (w609506 (tg q) c).elim id fun c => z (q, i, c))
    (h0 : ∀ b i', z' (b, i', v089970) = 1 → ∃ q i, w721243 q = b ∧ pl q i = i') :
    ∏ b, w682678 (fun p => z' (b, p)) = ∏ q, w682678 fun p => z (q, p) := by
  rw [← Fintype.prod_fiberwise w721243]
  refine prod_congr rfl fun b _ => ?_
  have hz' : ∀ (q : {q // w721243 q = b}) i c,
      z' (b, pl q i, c) = (w609506 (tg q) c).elim id fun c => z (q, i, c) := by
    rintro ⟨q, rfl⟩; exact hz q
  refine w652516 (I := fun _ => J) (fun q : {q // w721243 q = b} => fun p => z (q, p)) _ (fun q => pl q)
    (fun i' m => ?_) fun q i _ => ⟨fun _ => hz' .., fun _ => hz' .., fun q' i' m => ?_,
      fun i' _ => ⟨fun e => h2 _ e, ?_⟩⟩
  · obtain ⟨q, i, rfl, rfl⟩ := h0 b i' m
    exact ⟨⟨q, rfl⟩, i, (hz q i v089970).symm.trans m, rfl⟩
  · refine Subtype.ext (h1 _ _ (q.2.trans q'.2.symm) (funext fun s => ?_))
    exact (hz' q i _).symm.trans ((m.2.2 (.inl s)).trans (hz' q' i' _))
  · simp [hz', w609506]

lemma w447665 [Fintype Q] [Fintype J] {κ N : ℕ} (hκ : κ ≤ j) (hN : 2 ^ (j - κ) * card J ≤ N) :
    ∃ (m : ℕ) (ρ : Fin m × Fin N × w870640 (Fin j ⊕ w613442) Kv → F ⊕ Q × J × w870640 w613442 Kv),
      2 ^ j * m ≤ 2 ^ κ * card Q + 2 ^ j ∧
      ∀ z : Q × J × w870640 w613442 Kv → F, ∏ b, w682678 (fun p => (ρ (b, p)).elim id z) = ∏ q, w682678 fun p => z (q, p) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  rw [Nat.add_sub_cancel_left] at hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := Fin (card Q / 2 ^ i + 1) × Fin (2 ^ i)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact (Nat.lt_mul_div_succ _ (Nat.two_pow_pos i)).le)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 ^ i) × J) (β := Fin N) (by simpa using hN)
  let E : Q × J → Fin (card Q / 2 ^ i + 1) × Fin N := fun p => ((e p.1).1, e' ((e p.1).2, p.2))
  have hE : E.Injective := fun p p' h => by
    obtain ⟨a, b⟩ := Prod.ext_iff.1 h
    obtain ⟨w747348, w583709⟩ := Prod.ext_iff.1 (e'.injective b)
    exact Prod.ext (e.injective (Prod.ext a w747348)) w583709
  let tg : Q → Fin (κ + i) → F := fun q => w687516 (κ + i) (e q).2
  have hlt : ∀ s : Fin (2 ^ i), w733006 (w687516 (κ + i) s) = s :=
    fun s => w042790 (s.2.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  let ρ : Fin (card Q / 2 ^ i + 1) × Fin N → w870640 (Fin (κ + i) ⊕ w613442) Kv → F ⊕ Q × J × w870640 w613442 Kv :=
    Function.extend E (fun p c => (w609506 (tg p.1) c).map id fun c => (p.1, p.2, c)) fun _ _ => .inl 0
  refine ⟨_, fun p => ρ (p.1, p.2.1) p.2.2, ?_, fun z => ?_⟩
  · have := Nat.mul_le_mul_left (2 ^ κ) (Nat.mul_div_le (card Q) (2 ^ i))
    rw [mul_add, mul_one, pow_add, mul_assoc]; omega
  refine w229843 (fun q => (e q).1) tg (fun q i => e' ((e q).2, i))
    (fun q q' a b => e.injective (Prod.ext a (Fin.ext ?_))) (fun q i i' h => (Prod.ext_iff.1 (e'.injective h)).2) z
    (fun p => (ρ (p.1, p.2.1) p.2.2).elim id z) (fun q i c => ?_) fun b i' m => ?_
  · rw [← hlt, ← hlt (e q').2]; exact congrArg w733006 b
  · show (ρ (E (q, i)) c).elim id z = _
    simp only [ρ, hE.extend_apply]
    cases w609506 (tg q) c <;> rfl
  · by_contra n
    have : ρ (b, i') = fun _ => .inl 0 := Function.extend_apply' _ _ _ fun ⟨p, h⟩ => n ⟨p.1, p.2, Prod.ext_iff.1 h⟩
    simp only [this] at m
    exact zero_ne_one m

end
end w357961.v810778.w383403
