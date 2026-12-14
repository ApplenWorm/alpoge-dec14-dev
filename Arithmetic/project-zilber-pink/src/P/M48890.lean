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
  refine ⟨fun y => v758983 n ((w086941 l).symm y), fun a => w086941 l fun i => a (Fin.castLE h i), fun y => ?_, fun y r hr => ?_,
    fun a ha => ?_⟩
  · rw [← Equiv.eq_symm_apply]; funext i; simp [v758983]
  · simp [v758983, hr]
  · funext r; by_cases hr : (r : ℕ) < l
    · simp [v758983, hr]
    · simp [v758983, hr, ha r hr]

def w068006 (n p : ℕ) (ch : Option Bool) (e : w870640 n) : F := v777704 (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < w235267 n p b)
def w529345 (n : ℕ) (ch : Option Bool) (e : w870640 n) : F := v777704 (ch = none ∧ ∃ k, e.1 = .inr k)

lemma w403827 (p : ℕ) (b : Bool) : wt (w068006 n p (some b)) ≤ w235267 n p b := by
  have key : ∀ e, e ∈ ({e | w068006 n p (some b) e = 1} : Finset (w870640 n)) → e.1 = .inl b ∧ (e.2 : ℕ) < w235267 n p b := by
    intro e he; rw [mem_filter, w068006, @w831236 Val.v509967] at he
    obtain ⟨b', hb', h1, h2⟩ := he.2; cases Option.some_inj.1 hb'; exact ⟨h1, h2⟩
  unfold wt
  calc #{e : w870640 n | w068006 n p (some b) e = 1} ≤ #(range (w235267 n p b)) :=
        card_le_card_of_injOn (fun e => (e.2 : ℕ)) (fun e he => mem_range.2 (key e he).2)
          (fun e he e' w681963 hee => Prod.ext ((key e he).1.trans (key e' w681963).1.symm) (Fin.ext hee))
    _ = w235267 n p b := card_range _
lemma w080964 (p : ℕ) : wt (w068006 n p none) = 0 := by
  simp [wt, w068006, v777704]
lemma w613176 (b : Bool) : wt (w529345 n (some b)) = 0 := by
  simp [wt, w529345, v777704]
lemma w569588 : wt (w529345 n none) ≤ 4 * n := by
  unfold wt
  calc #{e : w870640 n | w529345 n none e = 1} ≤ #(univ.image fun q : Fin 4 × Fin n => ((.inr q.1 : Bool ⊕ Fin 4), q.2)) := by
        apply card_le_card; intro e he
        rw [mem_filter, w529345, @w831236 Val.v509967] at he
        obtain ⟨-, k, hk⟩ := he.2; exact mem_image.2 ⟨(k, e.2), mem_univ _, Prod.ext hk.symm rfl⟩
    _ ≤ 4 * n := card_image_le.trans (by simp)

lemma w450271 {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : w262327 (w651222 := fun _ => X) v992182 ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (w870640 n → F) → SignType, ∀ x, (t x : w654877) =
      ∑ d : Fin 4 → w870640 n → F, v777704 (v542655 (w068006 n p) d) * ∏ v, (T v (x v) (d v) : w654877) := by
  classical
  generalize hL : (![p, p, n - p, n - p] : Fin 4 → ℕ) = L at h
  have hl : ∀ s, L s = w235267 n p (w744003 s) := by subst hL; intro s; fin_cases s <;> rfl
  have hln : ∀ s, L s ≤ n := fun s => by rw [hl]; cases w744003 s <;> simp [w235267, hp]
  choose enc dec hde w134867 hed using fun s => w124169 (hln s)
  obtain ⟨A, hA, ht⟩ := h
  have hadj : ∀ s b v, v992182 s b = v → w055375 v (w744003 s) = s := by decide
  have w361782 : ∀ v b, w055375 (w830936 (w055375 v b)) b = w055375 v b := fun v b => by
    have := w302004 (w055375 v b); rwa [w984528] at this
  refine ⟨fun v x w269440 => if ∀ e : w870640 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < w235267 n p b) → w269440 e = 0 then
    A v x fun s => dec s fun r => w269440 (.inl (w744003 s), r) else 0, fun x => ?_⟩
  let φ : ((s : Fin 4) → Fin (2 ^ L s)) → Fin 4 → w870640 n → F := fun y v e =>
    Sum.elim (fun b => enc (w055375 v b) (y (w055375 v b)) e.2) (fun _ => 0) e.1
  rw [ht x]; push_cast
  refine @Fintype.sum_of_injective _ _ _ Pi.instFintype _ _ φ ?_ _ _ ?_ ?_
  · intro y y' w315725; funext s
    have h1 : ∀ r, enc s (y s) r = enc s (y' s) r := fun r => by
      have := congrFun (congrFun w315725 (w830936 s)) (.inl (w744003 s), r)
      simp only [φ, Sum.elim_inl] at this; rwa [w302004] at this
    rw [← hde s (y s), ← hde s (y' s)]; congr 1; funext r; exact h1 r
  · intro d hd; by_contra w713276; apply hd
    obtain ⟨hC, hp'⟩ := mul_ne_zero_iff.1 w713276
    have hT : ∀ v, ∀ e : w870640 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < w235267 n p b) → d v e = 0 := by
      intro v; by_contra w573381; apply prod_ne_zero_iff.1 hp' v (mem_univ _); simp only [w573381, ↓reduceIte, SignType.coe_zero]
    have hC' : v542655 (w068006 n p) d := v810778.w703454 hC
    refine ⟨fun s => dec s fun r => d (w830936 s) (.inl (w744003 s), r), ?_⟩
    funext v e; rcases e with ⟨b | k, r⟩
    · simp only [φ, Sum.elim_inl]
      rw [hed]
      · simp only [w984528]
        by_cases hr : (r : ℕ) < w235267 n p b
        · exact hC' (some b) (.inl b, r) (by rw [w068006, @w831236 Val.v509967]; exact ⟨b, rfl, rfl, hr⟩) _ v (w361782 v b)
        · rw [hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr'), hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr')]
      · intro r' hr'; apply hT; rintro ⟨b', hb', w240091⟩; rw [hl] at hr'
        simp only [Sum.inl.injEq] at hb'; subst hb'; exact hr' w240091
    · exact (hT v _ (by rintro ⟨b', hb', -⟩; cases hb')).symm
  · intro y
    have w099918 : v542655 (w068006 n p) (φ y) := by
      intro ch e he v v' w920957; rcases ch with _ | b
      · simp [w068006, v777704] at he
      · rw [w068006, @w831236 Val.v509967] at he; obtain ⟨b', hb', he1, -⟩ := he; obtain rfl : b = b' := Option.some_inj.1 hb'
        rcases e with ⟨c, r⟩; simp only at he1; subst he1; simp only [φ, Sum.elim_inl]
        rw [show w055375 v b = w055375 v' b from w920957]
    have w986228 : ∀ v, ∀ e : w870640 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < w235267 n p b) → φ y v e = 0 := by
      rintro v ⟨b | k, r⟩ he
      · simp only [φ, Sum.elim_inl]; apply w134867; rw [hl, w984528]; intro hr; exact he ⟨b, rfl, hr⟩
      · rfl
    rw [show (v777704 (v542655 (w068006 n p) (φ y)) : w654877) = 1 by simp only [v777704, w099918, ↓reduceIte], one_mul]
    refine prod_congr rfl fun v _ => ?_
    rw [ite_eq_left_iff.2 fun h => absurd (w986228 v) h]; congr 1; refine hA _ _ _ _ ?_
    rintro s ⟨b, w718680⟩; simp only [φ, Sum.elim_inl]; rw [hadj s b v w718680]; exact (hde s (y s)).symm

def w146833 (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : w870640 n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma w272919 (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → w870640 n → F, v777704 (v542655 (w529345 n) d) * ∏ v, mono i (w146833 f v (x v) (d v)) = mono i (f x) := by
  have hx : ∀ v, mono i (w146833 f v (x v) (fun e : w870640 n => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)) =
      if v = 0 then mono i (f x) else 1 := by
    intro v; by_cases w573381 : v = 0 <;> simp [w146833, w573381, w175930]
  rw [Finset.sum_eq_single (fun _ (e : w870640 n) => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)]
  · have hc : v542655 (w529345 n) fun _ (e : w870640 n) => Sum.elim (fun _ => (0 : F)) (fun k => x k e.2) e.1 :=
      fun _ _ _ _ _ _ => rfl
    simp only [hx, v777704, hc, ite_true, one_mul, Fin.prod_univ_four]; simp
  · intro d _ hd; by_contra w713276
    obtain ⟨hC, hp⟩ := mul_ne_zero_iff.1 w713276
    have H : ∀ v, (∀ b r, d v (.inl b, r) = 0) ∧ ∀ r, d v (.inr v, r) = x v r := by
      intro v; by_contra w573381; apply prod_ne_zero_iff.1 hp v (mem_univ _); rw [w146833, ite_eq_right_of_eq_false _ _ (eq_false w573381), w701050]
    apply hd; funext v e; rcases e with ⟨b | k, r⟩
    · exact (H v).1 b r
    · exact (v810778.w703454 hC none (.inr k, r) (by simp [w529345, v777704]) v k trivial).trans ((H k).2 r)
  · intro h; exact absurd (mem_univ _) h

def w852426 (st : w053045 J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => v777704 (∃ a, st = .inr (some (c, a)))) fun b => cond b (v777704 (∃ j, st = .inl j)) (v777704 (st = .inr none))
def w079321 (κ : ℕ) (s : w599270) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma w081521 {w865836 : Type} [Fintype w865836] (κ : ℕ) (s : w599270) (st : w865836 → w053045 J z) :
    (∀ k, w079321 κ s k (wt fun b => w852426 (st b) k)) ↔ w806907 κ s st := by
  have e1 : ∀ c, wt (fun b => w852426 (st b) (.inl c)) = v253188 st c := fun c => by
    unfold wt v253188; congr 1; ext b; simp [w852426, @w831236 Val.v509967]
  have e2 : ∀ c, wt (fun b => w852426 (st b) (.inr c)) = 0 ↔ ∀ b, w852426 (st b) (.inr c) ≠ 1 := fun c => by
    simp [wt, card_eq_zero, filter_eq_empty_iff]
  rcases s with _ | _ | _ <;> simp only [w079321, w806907, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, e1, e2] <;>
    simp [w852426, @w831236 Val.v509967] <;> tauto

lemma w163087 {w865836 : Type} [Fintype w865836] {κ : ℕ} {st : w865836 → w053045 J z} (h : w806907 κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h0, h2, ha, hb⟩ := h
  rw [v253188, card_eq_zero, filter_eq_empty_iff] at h2
  calc #{b | (st b).isRight} ≤ #(univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
        univ.filter (fun b => ∃ k, st b = .inr (some (1, k)))) := by
        apply card_le_card; intro b hb
        simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
        rcases hst : st b with j | _ | ⟨c, k⟩
        · simp [hst] at hb
        · exact absurd hst (h0 b)
        · fin_cases c
          · exact .inl ⟨k, rfl⟩
          · exact .inr ⟨k, rfl⟩
          · exact absurd ⟨k, hst⟩ (h2 (mem_univ b))
    _ ≤ v253188 st 0 + v253188 st 1 := card_union_le _ _
    _ ≤ 2 * κ := by omega

theorem w187355 {B : w036615 (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, w262327 (w651222 := fun _ => Fin (2 ^ n)) v992182 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : w911996 (w053045 J z) (w870640 n) (Fin 3 ⊕ Bool) (Fin n), S.flag = w852426 ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => w086941 n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hW using hG
  choose T hT using fun j => w450271 (hp j) (hW j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o w =>
    o.elim ((if I fun v => w086941 n (w v) then 1 else 0), 0) fun dg => B.v219170 lo hi dg.1 dg.2 fun v => w086941 n (w v)
  refine ⟨⟨fun st ch => st.elim (fun j => w068006 n (p j) ch) fun _ => w529345 n ch, w852426,
    fun v st x d => st.elim (fun j => (T j v (w086941 n x) d, if v = 0 then -B.h j else 0)) fun o => w146833 (f o) v x d⟩,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro i st x; rcases st with j | o
    · have hm : ∀ v d, mono i (T j v (w086941 n (x v)) d, if v = 0 then -B.h j else 0) =
          (T j v (w086941 n (x v)) d : w654877) * if v = 0 then mono i (1, -B.h j) else 1 := by
        intro v d; split_ifs
        · exact w856803 _ _ _
        · rw [w175930, mul_one]
      simp only [w911996.term, Sum.elim_inl, w036615.term, hm, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
      rw [hT j (fun v => w086941 n (x v)), sum_mul]; exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
    · simp only [w911996.term, Sum.elim_inr]; rw [w272919]
      rcases o with _ | dg
      · simp only [f, Option.elim, w036615.term, Sum.elim_inr, w175930]; split_ifs <;> simp [v777704, *]
      · rfl
  · rintro (j | o)
    · have h0 := w403827 (n := n) (p j) false; have h1 := w403827 (n := n) (p j) true
      simp only [Sum.elim_inl]; simp only [w235267, Bool.cond_true, Bool.cond_false] at h0 h1; have := hp j; omega
    · simp [w613176]
  · rintro (j | o)
    · simp [w080964]
    · simpa using w569588
  · have hh := hB.1
    rintro v (j | o) x d
    · have := hh j; simp only [Sum.elim_inl]; split_ifs <;> simp only [abs_neg, abs_zero] <;> try omega
      rw [abs_le]; omega
    · simp only [Sum.elim_inr, w146833]; split_ifs <;> try simp
      rcases o with _ | ⟨c, k⟩
      · simp [f]
      · have := k.2; fin_cases c <;> simp [f, w036615.v219170] <;> rw [abs_le] <;> constructor <;> omega

end w333723
end
end w357961.v810778
