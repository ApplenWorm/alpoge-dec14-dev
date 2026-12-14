module

public import P.M76089

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w333723
variable {n J z : ℕ}

def w086941 (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev w870640 (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def w235267 (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma w124169 {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => v758983 n ((w086941 l).symm y), fun a => w086941 l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dif_neg hr, fun a ha => funext fun r => ?_⟩
  · simp [v758983]
  · by_cases hr : r < l
    · simp [v758983, hr]
    · simp [v758983, hr, ha r hr]

def w068006 (n p : ℕ) (ch : Option Bool) (e : w870640 n) : F := v777704 (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < w235267 n p b)
def w529345 (n : ℕ) (ch : Option Bool) (e : w870640 n) : F := v777704 (ch = none ∧ ∃ k, e.1 = .inr k)

lemma w403827 (p : ℕ) (b : Bool) : wt (w068006 n p (some b)) ≤ w235267 n p b := by
  refine (card_le_card_of_injOn (t := range (w235267 n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' w681963 k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := (@w831236 Val.v509967 _).1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, w456038, -⟩ := (@w831236 Val.v509967 _).1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, w475049, -⟩ := (@w831236 Val.v509967 _).1 (mem_filter.1 w681963).2
    exact Prod.ext (w456038.trans w475049.symm) (Fin.ext k)
lemma w080964 (p : ℕ) : wt (w068006 n p none) = 0 := by simp [wt, w068006]
lemma w613176 (b : Bool) : wt (w529345 n (some b)) = 0 := by simp [wt, w529345]
lemma w569588 : wt (w529345 n none) ≤ 4 * n := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' w681963 k => ?_).trans_eq (by simp)
  obtain ⟨-, a, w456038⟩ := (@w831236 Val.v509967 _).1 (mem_filter.1 he).2
  obtain ⟨-, b, w475049⟩ := (@w831236 Val.v509967 _).1 (mem_filter.1 w681963).2
  simp only [w456038, w475049, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [w456038, w475049, k.1]) k.2

lemma w450271 {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : w262327 (w651222 := fun _ => X) v992182 ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (w870640 n → F) → SignType, ∀ x, (t x : w654877) =
      ∑ d : Fin 4 → w870640 n → F, v777704 (v542655 (w068006 n p) d) * ∏ v, (T v (x v) (d v) : w654877) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl : (![p, p, n - p, n - p] : Fin 4 → ℕ) = ld at A h1 h2
  have w760782 : ∀ s, ld s = w235267 n p (w744003 s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 w694113 using fun s => w124169 (n := n) (l := ld s) (by
    rw [w760782]; cases w744003 s <;> simp [w235267, hp])
  let w259388 : w870640 n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < w235267 n p b
  let H : ((s : Fin 4) → Fin (2 ^ ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, w259388 e → d e = 0 then A v x fun s => dec s fun r => d (.inl (w744003 s), r) else 0,
    fun x => ?_⟩
  rw [show (t x : w654877) = ∑ y : (s : Fin 4) → Fin (2 ^ ld s), ∏ v, (A v (x v) y : w654877) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (w055375 v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have : H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, w302004] using congrFun₂ k (w830936 s) (.inl (w744003 s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra w713276
    have hc := w703454 (left_ne_zero_of_mul w713276)
    have hz : ∀ v e, w259388 e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul w713276) v (mem_univ _) (by beta_reduce; rw [if_neg k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (w830936 s) (.inl (w744003 s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k : ∀ s, H (fun s => dec s fun r => d (w830936 s) (.inl (w744003 s), r)) s = fun r => d (w830936 s) (.inl (w744003 s), r) :=
      fun s => w694113 s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← w760782])
    simp only [Sum.elim_inl, k, w984528]
    by_cases hr : r < w235267 n p b
    · refine hc (some b) _ (w147641 ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := w302004 (w055375 v b)
      rwa [w984528] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [w147641, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [if_pos, h1 v (x v) y fun s => dec s fun r => H y (w055375 v (w744003 s)) r]
      · rfl
      · intro s hs
        rw [(by decide : ∀ v s, (∃ b, v992182 s b = v) → w055375 v (w744003 s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [w760782, w984528]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := (@w831236 Val.v509967 _).1 hm
      exact congrArg (H y · r) hl

def w146833 (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : w870640 n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma w272919 (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → w870640 n → F, v777704 (v542655 (w529345 n) d) * ∏ v, mono i (w146833 f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [w147641, one_mul]
    · simp [w146833, Fin.prod_univ_four, w175930]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra w713276
    have hc := w703454 (left_ne_zero_of_mul w713276)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul w713276) v (mem_univ _)
    simp only [w146833, w556401] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (w703454 (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (w147641 ⟨rfl, k, rfl⟩) v k trivial).trans ((w703454 (left_ne_zero_of_mul (hz k))).2 r)

def w852426 (st : w053045 J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => v777704 (∃ a, st = .inr (some (c, a)))) fun b => cond b (v777704 (∃ j, st = .inl j)) (v777704 (st = .inr none))
def w079321 (κ : ℕ) (s : w599270) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma w081521 {w865836 : Type} [Fintype w865836] (κ : ℕ) (s : w599270) (st : w865836 → w053045 J z) :
    (∀ k, w079321 κ s k (wt fun b => w852426 (st b) k)) ↔ w806907 κ s st := by
  have h1 : ∀ c, (wt fun b => w852426 (st b) (.inl c)) = v253188 st c := fun c => by
    simp only [wt, v253188, w852426, Sum.elim_inl, @w831236 Val.v509967]
  have h2 : (wt fun b => w852426 (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, w852426, @w831236 Val.v509967]
  have h3 : (wt fun b => w852426 (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, w852426, @w831236 Val.v509967]
  rcases s with _ | _ | _ <;>
    simp only [w079321, w806907, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto

lemma w163087 {w865836 : Type} [Fintype w865836] {κ : ℕ} {st : w865836 → w053045 J z} (h : w806907 κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold v253188 at h3 h4; omega))
  have h5 : ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have w911673 := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e : st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e w911673
  · fin_cases c <;> simp_all

theorem w187355 {B : w036615 (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, w262327 (w651222 := fun _ => Fin (2 ^ n)) v992182 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : w911996 (w053045 J z) (w870640 n) (Fin 3 ⊕ Bool) (Fin n), S.flag = w852426 ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => w086941 n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => w450271 (hp j) (hw j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => w086941 n (x v) then (1, 0) else (0, 0)) fun d => B.v219170 lo hi d.1 d.2 fun v => w086941 n (x v)
  have hf : ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, w036615.v219170, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => w068006 n (p j)) fun _ => w529345 n, w852426, fun v => Sum.elim
    (fun j x d => (T j v (w086941 n x) d, if v = 0 then -B.h j else 0)) fun o => w146833 (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [w911996.term, w036615.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [w856803 i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, w175930]
    · refine (w272919 i (f o) x).trans ?_
      rcases o with _ | d
      · exact (w556401 ..).trans (by rw [w175930]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (w403827 _ false) (w403827 _ true)).trans (by simp only [w235267, cond]; omega)
    · simp [w613176]
  · rintro (j | o)
    · exact (w080964 _).le
    · exact w569588
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, w146833]
      split_ifs
      exacts [hf _ _, by simp, by simp]

end w333723
end
end w357961.v810778
