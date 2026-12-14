module
public import P.M08877

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967
variable {R N ι B : Type} [Fintype ι] [Fintype B] {M S c c' : ℕ} {ν : (R → F) → N}

lemma v129527.w645163 (h : v129527 M S ν) (r : ι → B → R) (f : ι → N → (B → F) → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    v129527 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * (2 ^ card B * M) * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) fun b => ω (r j b) := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  have hf : ∀ j n β, f j n β < 2 ^ (w + 1) := fun j n β =>
    (Finset.single_le_sum (f := fun j' => f j' n β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_lt
      (hw n fun _ => β)
  refine ⟨Fin (w + 1), inferInstance, fun ω => w687516 (w + 1) (∑ j, f j (ν ω) fun b => ω (r j b)), w733006,
    by simp, fun ω => (w042790 (hw _ _)).symm, ?_⟩
  have hμ' : w523590 S fun x : R ⊕ Fin (w + 1) → F => μ fun i => x (.inl i) := by
    have := w609473 hμ (Sum.map (Sum.inl : R → R ⊕ Fin (w + 1)) id)
    exact this
  have : Nonempty (((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1)) := ⟨.inl (.inl (.inr 0))⟩
  have hj : ∀ j, w516496 (8 * 2 ^ card (B ⊕ I ⊕ Fin (w + 1))) fun z : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F =>
      v777704 (w733006 (fun t => z (.inr (j, t))) =
        f j (dec fun i => z (.inl (.inr i))) fun b => z (.inl (.inl (.inl (r j b))))) := fun j =>
    w638728 (g := fun (z : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) =>
        Sum.elim (fun b => z (.inl (.inl (.inl (r j b)))))
        (Sum.elim (fun i => z (.inl (.inr i))) fun t => z (.inr (j, t))))
      (by rintro (b | i | t) <;> exact ⟨_, id, fun _ => rfl⟩)
      (fun v => v777704 (w733006 (fun t => v (.inr (.inr t))) = f j (dec fun i => v (.inr (.inl i))) fun b => v (.inl b)))
  have hsum := w782360 (w624417 hj) (w051190 (J := ι) (w := w + 1)
    (a := fun z j t => z (.inr (j, t))) (o := fun z k => z (.inl (.inl (.inr k))))
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) fun _ => ⟨_, id, fun _ => rfl⟩)
  have hq := w243959 hsum
    (q := fun y => w733006 (fun k => y (.inl (.inr k))) =
      ∑ j, f j (dec fun i => y (.inr i)) fun b => y (.inl (.inl (r j b))))
    (fun y a => w687516 (w + 1) (f a.1 (dec fun i => y (.inr i)) fun b => y (.inl (.inl (r a.1 b)))) a.2) (by
      intro y a
      simp only [Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨funext fun ⟨j, t⟩ => congrFun (w348184 (h1 j)) t, ?_⟩
        rw [h2]; exact Finset.sum_congr rfl fun j _ => h1 j
      · rintro ⟨rfl, h2⟩
        refine ⟨fun j => by dsimp only; exact w042790 (hf _ _ _), ?_⟩
        rw [h2]; exact Finset.sum_congr rfl fun j _ => by dsimp only; exact (w042790 (hf _ _ _)).symm)
  have w264725 := w523590.use hμ' hq
  refine w550935 (w987486 w264725 fun x => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact congrArg v777704 (propext ⟨fun h => by rw [h, w042790 (hw _ _)], w348184⟩)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hM1 : 1 ≤ M := Nat.one_le_two_pow.trans hI
    have hP : M ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      calc M = 1 * M * 1 := by ring
        _ ≤ _ := by gcongr <;> exact Nat.one_le_two_pow
    have hQ : 2 ^ (w + 1) ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      calc 2 ^ (w + 1) = 1 * 1 * 2 ^ (w + 1) := by ring
        _ ≤ _ := by gcongr; exact Nat.one_le_two_pow
    have h1 : card I ≤ 2 ^ card B * M * 2 ^ (w + 1) := (Nat.lt_two_pow_self).le.trans (hI.trans hP)
    have h2 : w + 2 ≤ 2 ^ card B * M * 2 ^ (w + 1) := (Nat.lt_two_pow_self (n := w + 1)).trans_le hQ
    have h3 : 2 ^ (card B + (card I + (w + 1))) ≤ 2 ^ card B * M * 2 ^ (w + 1) := by
      rw [pow_add, pow_add, ← mul_assoc]; gcongr
    nlinarith

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : v479324 (Fin z) z}

lemma w300739.w469410 (h : w300739 Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : w943200 z c' ι) :
    w300739 Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  have hz2 : 2 ≤ z := hz.out
  set w := Nat.log 2 (z ^ c') with w032782
  have w100591 : 0 < z ^ c' := by positivity
  have hlt : z ^ c' < 2 ^ (w + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have w258490 : 2 ^ (w + 1) ≤ z ^ (c' + 1) := by
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 w100591.ne') hz2
  have hι' : card ι ≤ z ^ c' := hι
  have w637900 : card ι + 1 ≤ z ^ (c' + 1) := by omega
  have hw : ∀ n (b : ι → B → F), ∑ j, (if p j n (b j) then 1 else 0) < 2 ^ (w + 1) := by
    intro n b
    rw [← Finset.card_filter]
    exact ((card_filter_le _ _).trans (by simpa using hι')).trans_lt hlt
  have key := v129527.w645163 h r (fun j n β => if p j n β then 1 else 0) w hw
  simp only [← Finset.card_filter] at key
  refine key.mono (w258490.trans (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz2 _
  have w347544 : 400 ≤ z ^ 9 := le_trans (by norm_num) (Nat.pow_le_pow_left hz2 9)
  have hb : 400 * (card ι + 1) * (2 ^ card B * z ^ (c + 2)) * 2 ^ (w + 1) ≤
      Γ.v115716 (2 * c' + card B + c + 13) := by
    refine le_trans ?_ w016631
    calc _ ≤ z ^ 9 * z ^ (c' + 1) * (z ^ card B * z ^ (c + 2)) * z ^ (c' + 1) := by gcongr
      _ = z ^ (2 * c' + card B + c + 13) := by ring
  exact (w215399 le_rfl hb).trans (w881320 (by omega))

lemma w300739.w365392 (r : B → R) : w300739 Γ (card B * 414 + 412) fun ω b => ω (r b) := by
  exact w300739.v361912 fun b => w300739.v377247 (Γ := Γ) (r b)

end
end w357961.v810778.v900361
