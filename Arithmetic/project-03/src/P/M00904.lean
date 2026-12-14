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
  obtain ⟨I, _, μ, d, hI, hν, hμ⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => w687516 _ (∑ j, f j (ν ω) fun b => ω (r j b)), w733006, by simp,
    fun ω => (w042790 (hw _ _)).symm, ?_⟩
  have w979313 := w624417 fun j : ι => w638728 (K := B ⊕ I ⊕ Fin (w + 1))
    (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k =>
      x (k.elim (fun b => .inl (.inl (.inl (r j b)))) fun k => k.map Sum.inr (j, ·)))
    (fun _ => w843220.v910903 _)
    fun u => v777704 (w733006 (fun i => u (.inr (.inr i))) = f j (d fun i => u (.inr (.inl i))) fun b => u (.inl b))
  have k := w523590.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (w609473 hμ (Sum.map Sum.inl id))
    (w505707 (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) fun b => x (.inl (.inl (r j b))))
      (p := fun x v => w733006 (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _) w979313
      (w051190 (fun _ _ => w843220.v910903 _) fun _ => w843220.v910903 _))
  refine w987486 (w550935 k ?_) fun x => w279204 ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    have h0 : 0 < 2 ^ card B := by positivity
    simp only [Fintype.card_sum, Fintype.card_fin, pow_add 2 (card B), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have hM : M ≤ 2 ^ card B * M := Nat.le_mul_of_pos_left _ h0
    have h5 : 2 ^ card B * (2 ^ card I * t) ≤ 2 ^ card B * M * t := by rw [mul_assoc]; gcongr
    generalize 2 ^ card B * (2 ^ card I * t) = u at *
    generalize 2 ^ card B * M = M' at *
    have h3 : t ≤ M' * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M' ≤ M' * t := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc (400 * _)]
    generalize M' * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact ⟨fun h => h ▸ w042790 (hw _ _), w348184⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : v479324 (Fin z) z}

lemma w300739.w469410 (h : w300739 Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : w943200 z c' ι) :
    w300739 Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  simp only [card_filter]
  have h0 : 0 < z ^ c' := w150855 (c := 0) zero_le
  have k : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ 2 * z ^ c' := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  have k' : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ z ^ (2 + c') := k.trans (w029762 (w138570 2) le_rfl)
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz.out _
  refine (v129527.w645163 h r (fun j n t => if p j n t then 1 else 0) (Nat.log 2 (z ^ c')) fun n b => ?_).mono
    (k'.trans (w150855 (by omega))) ?_
  · rw [← card_filter]
    exact ((card_le_univ _).trans hι).trans_lt (Nat.lt_pow_succ_log_self one_lt_two _)
  · exact (w215399 le_rfl ((w029762 (w029762 (w029762 (w138570 400) (w647501 hι (w150855 (c := 0) le_rfl))) (w029762 hB le_rfl)) k').trans
      w016631)).trans (w881320 (by omega))

lemma w300739.w365392 (r : B → R) : w300739 Γ (card B * 414 + 412) fun ω b => ω (r b) := w300739.v361912 fun b => w300739.v377247 (r b)

end
end w357961.v810778.v900361
