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

lemma w320785 (nm : w053045 J z ↪ (w536022 → F)) : (v379607 nm).Injective := fun a b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
lemma w319289 (nm : w053045 J z ↪ (w536022 → F)) (st : w053045 J z) (f : w559729) : v379607 nm st (.inl f) = 1 ↔ v347674 st f :=
  @w831236 Val.v509967 _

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
  have e1 : ∀ c, v990159 (fun b => v379607 nm (st b)) (.inl c) = v253188 st c := fun c => by
    simp only [v990159, v253188, w319289]; convert rfl; rfl
  have e2 : v990159 (fun b => v379607 nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [v990159, w319289, v347674]
  have w694113 : card w865836 ≤ v990159 (fun b => v379607 nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(w072613 _ _).ge_iff_eq, v990159, ← card_univ, card_filter_eq_iff]
    simp [w319289, v347674]
  have w033666 : (∀ b, st b ≠ .inr none) → v253188 st 2 = 0 →
      v990159 (fun b => v379607 nm (st b)) (.inr true) ≤ v253188 st 0 + v253188 st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [v253188, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [w319289, mem_filter, mem_univ, true_and, v347674, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e : st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := w072613 fun b => v379607 nm (st b)
  have w702372 := l (.inl 0); have l1 := l (.inl 1); have w079641 := l (.inl 2)
  have w166225 := l (.inr true); have w285968 := l (.inr false)
  rw [e1] at w702372 l1 w079641
  rcases s with _ | _ | _ <;>
    simp only [w266442, w806907, w410749, w203848, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, w694113, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := w033666 h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, w285968, h.1, w166225⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, w166225⟩⟩

lemma w059663 (nm : w053045 J z ↪ (w536022 → F)) (s : w599270) (T : w865836 → (w559729 ⊕ w536022 → F) → w654877)
    (hT : ∀ b c, (¬ ∃ st, v379607 nm st = c) → T b c = 0) :
    ∑ c : w865836 → w559729 ⊕ w536022 → F, v777704 (w266442 κ s c) * ∏ b, T b (c b) =
      ∑ st : w865836 → w053045 J z, v777704 (w806907 κ s st) * ∏ b, T b (v379607 nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st : w865836 → w053045 J z) b => v379607 nm (st b))
    (fun a b h => funext fun i => w320785 nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra w713276
    have : ∀ b, ∃ st, v379607 nm st = c b := fun b => by
      by_contra h
      exact w713276 (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [w279204 (w129793 nm s st)]

variable [Val] {ι : Type} [Nonempty ι]

lemma w787048 {w : ℕ} {act : (ι → F) → w865836 → F} (ha : ∀ j, w843220 (act · j)) (hw : card w865836 < 2 ^ (w + 1))
    (lo hi : ℕ) : w516496 (40 * (card w865836 + 1) * (w + 1)) fun x =>
      v777704 (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo : lo ≤ card w865836
  · refine (w782360 (w915655 (n := card w865836 - lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (w915655 (n := min hi (card w865836)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => w279204 ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2 : #{b | act x b + 1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases w506225 (act x b) with h | h <;> simp [h]
    have h3 : ∀ a : w865836 → F, w130284 (a · = 1) (card w865836) = #{b | a b = 1} := fun a => by rw [w419078]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (w722664 (w843220.const 0) (w843220.const 0) (w843220.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => w279204 ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))

lemma w643423 {w : ℕ} {c : (ι → F) → w865836 → w559729 ⊕ w536022 → F} (hc : ∀ j k, w843220 (c · j k)) (hw : card w865836 < 2 ^ (w + 1))
    (s : w599270) : w516496 (200 * (card w865836 + 1) * (w + 1)) fun x => v777704 (w266442 κ s (c x)) :=
  w550935 (w624417 fun f : w559729 => w787048 (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))

omit [Val] [Nonempty ι] in
lemma w799681 {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.v753664 j φ → ∀ t, w516496 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ : Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let w996693 : T → T → F := fun t => Pi.single t 1
  have hs : w996693.Injective := fun t t' h => by
    by_contra w713276
    simpa [w996693, w713276] using congrFun h t
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun w996693 fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV : V.v753664 j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine w987486 (w516496.w939384 hV (g := fun u => Sum.elim (w996693 t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [w843220.const _, w843220.v910903 _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]

end
end w357961.v810778.w047098
