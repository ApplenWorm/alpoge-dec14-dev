module
public import Q.M67946
public import Mathlib.Data.Nat.Choose.Sum
public import Q.M49307
public import Q.M38184
public import Q.M79276
public import Q.M15940
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Q.M09019
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace w552359
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : w662671 K V → ℝ}
  {Q : Finset V} {a b c : V}

noncomputable def v482476 (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  v777704 (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
noncomputable def w648733 (φ : w662671 K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (w482155 (v482476 K Bool Q))) / Real.log 2

lemma w467740.w061898 (h : w467740 φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (w482155 (v482476 K X Q)) ≤ φ (w482155 (v482476 K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.v163401 (v949032.sub' (fun _ => e) fun x => by simp [v482476])

lemma w467740.w539664 (h : w467740 φ) (n Q) :
    φ (w482155 (v482476 K (Fin n → X) Q)) = φ (w482155 (v482476 K X Q)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp only [v482476, w857491, w781523, funext_iff]; congr 1; grind

lemma w467740.w120084 (h : w467740 φ) [Nonempty X] (Q) : 1 ≤ φ (w482155 (v482476 K X Q)) :=
  h.v207317 _ (fun _ => Classical.arbitrary X) (by simp [v482476])

lemma w467740.w152126 (h : w467740 φ) (Q) : 0 ≤ w648733 φ Q :=
  div_nonneg (Real.log_nonneg (h.w120084 Q)) (Real.log_nonneg one_le_two)

lemma w467740.w395061 (h : w467740 φ) (Q) : φ (w482155 (v482476 K Bool Q)) = 2 ^ w648733 φ Q := by
  rw [w648733, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.w120084 Q))]

lemma w467740.w074377 (h : w467740 φ) [Nonempty X] (Q) :
    φ (w482155 (v482476 K X Q)) = (Fintype.card X : ℝ) ^ w648733 φ Q := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.w152126 Q
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ w648733 φ Q) ^ n = (a ^ n) ^ w648733 φ Q := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (w216611 (C := 2 ^ w648733 φ Q) 0 (by positivity) fun n => ?_)
    (w216611 (C := 2 ^ w648733 φ Q) 0 (one_pos.trans_le (h.w120084 Q)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.w539664, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.w061898 (Y := Fin (k + 1) → Bool) (by simpa using h2) Q).trans ?_
    rw [h.w539664, h.w395061, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.w061898 (X := Fin k → Bool) (by simpa using h1) Q) (by positivity))
    rw [h.w539664, h.w395061, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma w422012 (u v w : V) : w648733 φ {u, v, w} = g φ u v w := by
  unfold w648733 g; congr 4; ext x; simp only [v482476, w317477]; congr 1; simp; grind
lemma w693851 (u v : V) : w648733 φ {u, v} = d φ u v := by rw [d, ← w422012]; simp
lemma w442551 (ha : a ∈ Q) (x : V → X) :
    v482476 K X (insert c Q) x = v777704 (x a = x c) * v482476 K X Q x := by
  simp only [v482476, w123454, mem_insert]; congr 1; grind
lemma w467740.w773472 (h : w467740 φ) (ha : a ∈ Q) (c) : w648733 φ (insert c Q) ≤ d φ a c + w648733 φ Q := by
  refine w900100 ?_
  rw [← h.w395061, funext (w442551 ha)]
  exact h.w435533 _ _ (by simpa using h.w332089 (Y := Bool) (r := 1) (by simp) a c id id) (h.w395061 Q).le

omit [Fintype X] in
lemma v949032.w413055 {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, v949032 (S t) T) :
    v949032 (∑ t, S t) (w595371 (v482476 K ι univ) T) :=
  v949032.name (Z := fun _ => Y) (fun _ z => (z.1, z.2)) (fun t => by simpa [w595371, v482476] using h t)
    fun z hz v => w933934.w703454 (left_ne_zero_of_mul hz) v (mem_univ _) _ (mem_univ _)

lemma w467740.pull (h : w467740 φ) (σ : W → V) : ∃ ψ : w662671 K W → ℝ, w467740 ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ : w467740 fun S : w662671 K W => φ (w482155 (push σ S.f)) := ⟨⟨fun S T R => h.v163401 (R.push σ),
    fun X _ F G => h.add _ (push σ F) (push σ G), fun X _ => h.zero _⟩,
    le_antisymm (h.w033326 default fun _ => 1) (h.v207317 _ (fun _ _ => ()) one_ne_zero), fun S T => by
      rw [← h.mul']
      exact le_antisymm (h.v121055 (S := push _ (w595371 S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.v121055 (T := push _ (w595371 S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl)⟩
  refine ⟨_, hψ, fun a b => le_antisymm (w900100 ?_) (w900100 ?_)⟩
  · rw [d, ← hψ.w807288]
    have := h.w332089 (Y := Bool) (r := 1) (by simp) (σ a) (σ b) (fun s : W → Bool => s a) fun s => s b
    rw [one_mul] at this
    exact le_trans (h.v121055 (fun _ s => s) fun x => by simp [push, w317477]) this
  · rw [d, d, ← h.w807288, ← hψ.w807288]; exact h.v121055 (fun _ s _ => s) fun x => rfl

abbrev Sub (k j : ℕ) := {B : Finset (Fin k) // #B = j}
lemma w938821 {k i j : ℕ} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  refine ⟨fun B => (Equiv.sumCongr (Fintype.equivFinOfCardEq (α := {x // x ∈ B.1}) (by simp [B.2])).symm
    (Fintype.equivFinOfCardEq (α := {x // ¬ x ∈ B.1}) (by simp [B.2]; omega)).symm).trans
    (Equiv.sumCompl _), ?_⟩
  rintro B (t | t)
  · simp
  · simpa using Subtype.prop (p := fun x => ¬ x ∈ B.1) _
lemma w791556 (k : ℕ) (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  have := Fintype.prod_sum fun i (s : Bool) => cond s (F i) (G i)
  simp only [Fintype.sum_bool, cond_true, cond_false] at this
  rw [this, ← Fintype.sum_sigma' fun (j : Fin (k + 1)) (B : Sub k j) =>
    ∏ i, if i ∈ B.1 then F i else G i]
  refine (Fintype.sum_bijective (fun p i => decide (i ∈ p.2.1)) ⟨?_, fun σ => ⟨⟨⟨_, Nat.lt_succ_of_le
    ((card_le_univ _).trans (by simp))⟩, univ.filter (σ · = true), rfl⟩, by simp⟩⟩ _ _
    fun p => by simp only [Bool.cond_decide]).symm
  rintro ⟨j, B, h⟩ ⟨j', B', h'⟩ e
  obtain rfl : B = B' := by ext i; simpa using congrFun e i
  obtain rfl : j = j' := Fin.ext (h.symm.trans h')
  rfl
lemma w623605 {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k} (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft)
    (F G : Fin k → K) : (∏ t, if t ∈ B.1 then F t else G t) =
      (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp]; simp [hE]
lemma w428327 {k j : ℕ} (h : j ≤ k) : Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos h)

lemma w467740.w608946 (h : w467740 φ) (F G : (V → X) → K) {A : ℝ} (hF : φ (w482155 F) ≤ 2 ^ A) (hG : φ (w482155 G) ≤ 2 ^ A) :
    φ (w482155 (F + G)) ≤ 2 ^ (w648733 φ univ + A) := by
  refine w216611 (C := 1) 1 (by positivity) fun k => ?_
  rw [← h.pow]
  refine (h.v812981 (fun j : Fin (k + 1) => ∑ B : Sub k j, fun z : V → Fin k → X => ∏ i, if i ∈ B.1 then
    F fun v => z v i else G fun v => z v i) (fun z => by simp [w857491, w791556])
    (b := (2 ^ (w648733 φ univ + A)) ^ k) fun j => ?_).trans (by simp)
  obtain ⟨l, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ j.2)
  obtain ⟨E, hE⟩ := w938821 e
  have := w428327 (Nat.le_of_lt_succ j.2)
  refine (h.v163401 (v949032.w413055 (T := w595371 (w857491 j F) (w857491 l G)) fun B => v949032.sub'
    (fun _ s => (fun t => s (E B (.inl t)), fun t => s (E B (.inr t)))) fun z =>
    w623605 (hE B) _ _)).trans ?_
  rw [h.mul', h.mul', h.pow, h.pow, h.w074377, Real.rpow_add two_pos, mul_pow,
    show ((2:ℝ) ^ A) ^ k = (2 ^ A) ^ j.1 * (2 ^ A) ^ l by rw [← pow_add, ← e],
    ← Real.rpow_mul_natCast two_pos.le, mul_comm _ (k:ℝ), Real.rpow_natCast_mul two_pos.le]
  have := h.v479103 (w482155 F); have := h.v479103 (w482155 G); have := h.w152126 univ
  gcongr
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact_mod_cast Nat.choose_le_two_pow ..

def w862949 {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) : K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma w467740.w650692 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : w467740 φ) {r : ℝ}
    (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) (a b c e p : V) (F : A → B → C → D → K) :
    φ (w482155 (w862949 a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (w482155 (w862949 b c e p fun y z w x => F x y z w)) := by
  refine (h.move hr a p fun x (z : V → B × C × D) => F x (z b).1 (z c).2.1 (z e).2.2).trans ?_
  gcongr
  exact h.v163401 (v949032.sub' (fun _ s => (s.2.1, s.2.2.1, s.2.2.2, s.1)) fun x => rfl)
lemma w467740.w431753 (h : w467740 φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l)
    (hm : (Fintype.card Y : ℝ) ≤ 2 ^ m) (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (w482155 (w862949 a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.w650692 hl a b c e b _).trans ?_; gcongr
  refine (h.w650692 hm _ _ _ _ b _).trans ?_; gcongr
  refine (h.w650692 hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.w650692 hm _ _ _ _ q _).trans ?_; gcongr
  exact h.v301926 hr b q (fun s : X × Y × X × Y => α (s.1, s.2.1)) fun s => β s.2.2

theorem w345583 (m v : ℕ) (w573381 : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Inhabited V]
    (φ : w662671 K V → ℝ), w467740 φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ (m - v) = i + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hn2 : n + 1 = 2 ^ v * (i + 1) := by rw [← hi, ← pow_add, ← hn, Nat.add_sub_cancel' w573381]
  let Y := Fin (n + 1)
  have cs : ∀ j, (n + j + 1) * Fintype.card (Sym Y j) = Fintype.card (Sym Y (j + 1)) * (j + 1) :=
    fun j => by
      simp only [Sym.card_sym_eq_choose, Y, Fintype.card_fin]
      convert Nat.add_one_mul_choose_eq (n + j) j using 3 <;> omega
  obtain ⟨l, hl⟩ : ∃ l : ℝ, (Fintype.card (Sym Y (i + 1)) : ℝ) = 2 ^ l := 
    ⟨Real.log (Fintype.card (Sym Y (i + 1))) / Real.log 2, by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_log (by exact_mod_cast Fintype.card_pos)]⟩
  have hY : (Fintype.card Y : ℝ) = 2 ^ (m:ℝ) := by simp only [Y, Fintype.card_fin, ← hn, v488620]
  have r1 : (Fintype.card (Sym Y (i + 1 + 1)) : ℝ) ≤ 2 ^ (l + (v + 1 : ℕ)) := by
    rw [Real.rpow_add two_pos, ← hl, ← v488620]
    have := cs (i + 1); have := Nat.one_le_two_pow (n := v)
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1 + 1) (by
      rw [← cs, mul_comm, mul_assoc]; gcongr; rw [pow_succ]; nlinarith) (by omega)
  have r2 : (Fintype.card (Sym Y i) : ℝ) ≤ 2 ^ (l - v) := by
    rw [Real.rpow_sub two_pos, ← hl, ← v488620, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i + 1) (by
      rw [← cs, mul_assoc, mul_comm]; gcongr; omega) (by omega)
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, h, eq⟩ := h.pull ![a, b, c, e, b', e']
  have t1 := h.w431753 hl.le hY.le r1 0 1 2 3 4 (fun s t => v777704 (s.2 ::ₛ s.1 = t) * t.1.count s.2)
    fun s t => v777704 (t = s.2 ::ₛ s.1)
  have t2 := h.w431753 hl.le hY.le r2 0 3 2 1 5 (fun s t => v777704 (s.1 = s.2 ::ₛ t))
    fun s t => v777704 (s.1 = s.2 ::ₛ t) * -(s.1.1.count s.2 : K)
  have w823203 := (h.v121055 (S := w862949 0 1 2 3 fun x y z w => ∑ t : Sym Y i, v777704 (x = w ::ₛ t) *
    (v777704 (z = y ::ₛ t) * -(z.1.count y : K))) (fun _ s => (s.1, s.2.2.2, s.2.2.1, s.2.1))
    fun _ => by rfl).trans t2
  have lo := mul_le_mul (h.w348379 hl.ge 0 2 2) (h.w348379 hY.ge 1 3 3) (by positivity) (h.v479103 _)
  rw [← h.mul', ← Real.rpow_add two_pos] at lo
  have := w900100 (lo.trans (le_trans (h.v121055 (fun _ s => (s.1, s.2, s.1, s.2)) fun x => ?_)
    (h.w608946 _ _ (t1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left ..)))
    (w823203.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right ..))))))
  · have g1 := h.w773472 (Q := {0, 1}) (a := 0) (by simp) 2
    have g2 := h.w773472 (Q := {2, 0, 1}) (a := 0) (by simp) 3
    have w731638 := h.w773472 (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4
    have w969539 := h.w773472 (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5
    rw [w693851] at g1
    rw [show ({5, 4, 3, 2, 0, 1} : Finset (Fin 6)) = univ by decide] at w969539
    change l * d ψ 0 2 + m * d ψ 1 3 ≤ _ at this
    simp only [h.w471543] at this
    simp only [eq, Matrix.cons_val, v866139 c, v866139 e b'] at this g1 g2 w731638 w969539
    refine this.trans (add_le_add (by linarith) (max_le_max (le_of_eq ?_) (le_of_eq ?_))) <;>
      push_cast <;> ring
  · simp only [w595371, w317477, w862949, Pi.add_apply, and_self, mul_assoc, w963056]
    generalize (x 0).1 = A, (x 1).2 = y, (x 2).1 = C, (x 3).2 = w
    have key : ∑ t : Sym Y i, v777704 (A = w ::ₛ t) * (v777704 (C = y ::ₛ t) * -(C.1.count y : K)) =
        v777704 (y ::ₛ A = w ::ₛ C) * -(C.1.count y : K) := by
      by_cases q : y ∈ C
      · obtain ⟨s, rfl⟩ : ∃ s, C = y ::ₛ s := ⟨_, (Sym.cons_erase q).symm⟩
        simp only [Sym.cons_inj_right, mul_left_comm (v777704 (A = _)), w963056, Sym.cons_swap w]
      · rw [show C.1.count y = 0 from Multiset.count_eq_zero_of_notMem q]; simp
    rw [key]
    by_cases q : y ::ₛ A = w ::ₛ C
    · rw [q, show (w ::ₛ C).1 = w ::ₘ C.1 from rfl, Multiset.count_cons]
      by_cases q' : y = w
      · subst q'; simp [(Sym.cons_inj_right ..).1 q]
      · simp [q']
    · rw [w123454, w689352 q, w689352 fun e => q (by rw [e.1, e.2])]; simp

end w552359
