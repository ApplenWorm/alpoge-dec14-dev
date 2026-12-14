module
public import P.M85748
public import P.M88508

@[expose] public section

namespace w357961.v810778.w047098
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev w559729 := Fin 3 ⊕ Bool
abbrev fail {w536022 : Type} : w559729 ⊕ w536022 := .inl (.inr true)

variable {J z κ : ℕ} {w865836 w536022 : Type} [Fintype w865836] [Fintype w536022]

def v347674 (st : w053045 J z) (f : w559729) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def v379607 (nm : w053045 J z ↪ (w536022 → F)) (st : w053045 J z) : w559729 ⊕ w536022 → F := Sum.elim (fun f => v777704 (v347674 st f)) (nm st)

lemma w320785 (nm : w053045 J z ↪ (w536022 → F)) : (v379607 nm).Injective := fun _ _ h =>
  nm.injective (funext fun k => congrFun h (.inr k))
lemma w319289 (nm : w053045 J z ↪ (w536022 → F)) (st : w053045 J z) (f : w559729) : v379607 nm st (.inl f) = 1 ↔ v347674 st f := @w831236 Val.v509967 _

def v990159 (c : w865836 → w559729 ⊕ w536022 → F) (f : w559729) : ℕ := #{b | c b (.inl f) = 1}
def w410749 (κ m : ℕ) (s : w599270) (f : w559729) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def w203848 (κ m : ℕ) (s : w599270) (f : w559729) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def w266442 (κ : ℕ) (s : w599270) (c : w865836 → w559729 ⊕ w536022 → F) : Prop :=
  ∀ f, w410749 κ (card w865836) s f ≤ v990159 c f ∧ v990159 c f ≤ w203848 κ (card w865836) s f

lemma w266442.w117086 {c : w865836 → w559729 ⊕ w536022 → F} (h : w266442 κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma w072613 (c : w865836 → w559729 ⊕ w536022 → F) (f : w559729) : v990159 c f ≤ card w865836 := card_le_univ _

lemma w129793 (nm : w053045 J z ↪ (w536022 → F)) (s : w599270) (st : w865836 → w053045 J z) :
    w266442 κ s (fun b => v379607 nm (st b)) ↔ w806907 κ s st := by
  have hc (f : w559729) : v990159 (fun b => v379607 nm (st b)) f = #{b | v347674 (st b) f} := by simp only [v990159, w319289]
  have ht : (∀ b, st b ≠ .inr none) ↔ #{b | st b = .inr none} = 0 := by simp [card_eq_zero, filter_eq_empty_iff]
  have hg : (∀ b j, st b ≠ .inl j) ↔ card w865836 ≤ #{b | ∀ j, st b ≠ .inl j} := by
    rw [← card_univ, (card_filter_le _ _).ge_iff_eq, card_filter_eq_iff]; simp
  have hfl : #{b | ∀ j, st b ≠ .inl j} ≤ card w865836 := card_le_univ _
  have hn : #{b | st b = .inr none} ≤ card w865836 := card_le_univ _
  have hd (c : Fin 3) : v253188 st c ≤ card w865836 := card_le_univ _
  have hu : #{b | st b = .inr none} = 0 → v253188 st 2 = 0 → #{b | ∀ j, st b ≠ .inl j} ≤ v253188 st 0 + v253188 st 1 := by
    intro h1 h2
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies] at h1
    simp only [v253188, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_exists] at h2
    simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
    rcases hs : st b with j | _ | ⟨c, k⟩
    · exact absurd hs (hb j)
    · exact (h1 hs).elim
    · fin_cases c
      · exact .inl ⟨k, rfl⟩
      · exact .inr ⟨k, rfl⟩
      · exact (h2 k hs).elim
  have e0 (c : Fin 3) : #{b | v347674 (st b) (.inl c)} = v253188 st c := by
    unfold v253188; congr 1; ext; simp [v347674]
  have e1 : #{b | v347674 (st b) (.inr false)} = #{b | st b = .inr none} := by
    congr 1; ext; simp [v347674]
  have e2 : #{b | v347674 (st b) (.inr true)} = #{b | ∀ j, st b ≠ .inl j} := by
    congr 1; ext; simp [v347674]
  rcases s with _ | _ | _ <;>
    simp only [w266442, w806907, w410749, w203848, hc, e0, e1, e2, Sum.forall, Fin.forall_fin_succ, Bool.forall_bool, ht, hg,
      Option.elim, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  all_goals have := hd 0; have := hd 1; have := hd 2; omega

lemma w059663 (nm : w053045 J z ↪ (w536022 → F)) (s : w599270) (T : w865836 → (w559729 ⊕ w536022 → F) → w654877)
    (hT : ∀ b c, (¬ ∃ st, v379607 nm st = c) → T b c = 0) :
    ∑ c : w865836 → w559729 ⊕ w536022 → F, v777704 (w266442 κ s c) * ∏ b, T b (c b) =
      ∑ st : w865836 → w053045 J z, v777704 (w806907 κ s st) * ∏ b, T b (v379607 nm (st b)) := by
  symm
  refine Fintype.sum_of_injective (fun st b => v379607 nm (st b))
    (fun _ _ h => funext fun b => w320785 nm (congrFun h b)) _ _ (fun c hc => ?_) fun st => by rw [w129793]
  obtain ⟨b, hb⟩ : ∃ b, ¬ ∃ st, v379607 nm st = c b := by
    by_contra! h
    exact hc ⟨fun b => (h b).choose, funext fun b => (h b).choose_spec⟩
  rw [prod_eq_zero (mem_univ b) (hT b _ hb), mul_zero]

variable [Val] {ι : Type} [Nonempty ι]

lemma w787048 {w : ℕ} {act : (ι → F) → w865836 → F} (ha : ∀ j, w843220 (act · j)) (hw : card w865836 < 2 ^ (w + 1))
    (lo hi : ℕ) : w516496 (40 * (card w865836 + 1) * (w + 1)) fun x =>
      v777704 (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hl : lo ≤ card w865836
  · have hn (j : w865836) : w843220 fun x => act x j + 1 := by
      obtain ⟨i, φ, h⟩ := ha j
      exact ⟨i, fun a => φ a + 1, fun x => congrArg (· + 1) (h x)⟩
    have h1 := w915655 hn hw (n := card w865836 - lo) (by omega)
    have h2 := w915655 ha hw (n := min hi (card w865836)) (by omega)
    refine w987486 (w550935 (w782360 h1 h2) (le_of_eq (by ring))) fun x => w279204 ?_
    have w456038 : w130284 (fun b => act x b = 1) (card w865836) = #{b | act x b = 1} := by
      rw [w419078]; congr
    have w475049 : w130284 (fun b => act x b + 1 = 1) (card w865836) = #{b | ¬ act x b = 1} := by
      rw [w419078]; congr 1; ext b; simp only [mem_filter, mem_univ, true_and]
      rcases w506225 (act x b) with h | h <;> rw [h] <;> decide
    have := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    rw [card_univ] at this
    omega
  · have hk : w843220 fun _ : ι → F => (0 : F) := ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
    refine w987486 (w550935 (w722664 hk hk hk fun _ _ _ => False) (Nat.one_le_iff_ne_zero.2 (by positivity)))
      fun x => w279204 ?_
    have : #{b | act x b = 1} ≤ card w865836 := card_le_univ _
    simp only [iff_false]
    omega

lemma w643423 {w : ℕ} {c : (ι → F) → w865836 → w559729 ⊕ w536022 → F} (hc : ∀ j k, w843220 (c · j k)) (hw : card w865836 < 2 ^ (w + 1))
    (s : w599270) : w516496 (200 * (card w865836 + 1) * (w + 1)) fun x => v777704 (w266442 κ s (c x)) :=
  w550935 (w624417 fun f => w787048 (act := fun x b => c x b (.inl f)) (fun b => hc b (.inl f)) hw
    (w410749 κ (card w865836) s f) (w203848 κ (card w865836) s f))
    (le_of_eq (by simp only [w559729, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; ring))

omit [Val] [Nonempty ι] in
lemma w799681 {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.v753664 j φ → ∀ t, w516496 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T ⊕ A) (β := Fin a) (by simpa using ha)
  let w996693 : T → T → F := fun t t' => v777704 (t' = t)
  have hs : w996693.Injective := fun t t' h => by
    have := congrFun h t
    simp only [w996693, w147641 rfl] at this
    exact (@w831236 Val.v509967 _).1 this.symm
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun y => ψ (Function.invFun w996693 (y ∘ .inl)) (y ∘ .inr)
  refine ⟨fun v => ψ' (v ∘ e), fun v => ⟨_, _, rfl⟩, fun V j ⟨tb, w779527, w573381, hφ⟩ t => ?_⟩
  have hh : V.v753664 j ψ' := ⟨tb, e.trans w779527, w573381, hφ⟩
  have hg (k : T ⊕ A) : w843220 fun u : A → F => Sum.elim (w996693 t) u k := by
    rcases k with t' | k
    · exact ⟨Classical.arbitrary A, fun _ => w996693 t t', fun _ => rfl⟩
    · exact ⟨k, id, fun _ => rfl⟩
  refine w987486 (w516496.w939384 hh hg) fun u => ?_
  simp only [ψ']
  congr
  exact (Function.leftInverse_invFun hs t).symm

end
end w357961.v810778.w047098
