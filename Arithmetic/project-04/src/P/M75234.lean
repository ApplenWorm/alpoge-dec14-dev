import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.w419881
open Polynomial Set
section
variable {A : Type} [CommRing A] [Inv A] {S S' : Set A} {i j k d e : ℕ} {a b : A} {f g : A[X]}
def v510590 : ℕ → Set A → Set A
  | 0, S => insert 0 (insert 1 S)
  | k + 1, S => v510590 k S ∪ image2 (· + ·) (v510590 k S) (v510590 k S) ∪ image2 (· * ·) (v510590 k S) (v510590 k S) ∪ (- ·) '' v510590 k S ∪ (·⁻¹) '' v510590 k S
theorem up (h : a ∈ v510590 j S) (l : j ≤ k := by omega) : a ∈ v510590 k S := by
  induction l with
  | refl => exact h
  | step _ h => exact .inl (.inl (.inl (.inl h)))
theorem v130047 : 0 ∈ v510590 k S := up (j := 0) (.inl rfl)
theorem v452230 : 1 ∈ v510590 k S := up (j := 0) (.inr (.inl rfl))
theorem v929462 (h : a ∈ S) : a ∈ v510590 k S := up (j := 0) (.inr (.inr h))
theorem add (p : a ∈ v510590 k S) (q : b ∈ v510590 k S) : a + b ∈ v510590 (k + 1) S := .inl (.inl (.inl (.inr ⟨a, p, b, q, rfl⟩)))
theorem mul (p : a ∈ v510590 k S) (q : b ∈ v510590 k S) : a * b ∈ v510590 (k + 1) S := .inl (.inl (.inr ⟨a, p, b, q, rfl⟩))
theorem v480196 (p : a ∈ v510590 k S) : -a ∈ v510590 (k + 1) S := .inl (.inr ⟨a, p, rfl⟩)
theorem v308409 (p : a ∈ v510590 k S) : a⁻¹ ∈ v510590 (k + 1) S := .inr ⟨a, p, rfl⟩
theorem v121055 (p : a ∈ v510590 k S) (q : b ∈ v510590 k S) : a - b ∈ v510590 (k + 2) S := sub_eq_add_neg a b ▸ add (up p) (v480196 q)
theorem w799273 (h : S ⊆ v510590 j S') : v510590 k S ⊆ v510590 (j + k) S' := by
  induction k with
  | zero => rintro _ (rfl | rfl | a); exacts [v130047, v452230, h a]
  | succ k t =>
    rintro _ ((((a | ⟨_, p, _, q, rfl⟩) | ⟨_, p, _, q, rfl⟩) | ⟨_, p, rfl⟩) | ⟨_, p, rfl⟩)
    exacts [up (t a), add (t p) (t q), mul (t p) (t q), v480196 (t p), v308409 (t p)]
theorem w885135 (h : S ⊆ S') : v510590 k S ⊆ v510590 k S' := fun _ a => up (w799273 (j := 0) (fun _ b => v929462 (h b)) a)
theorem w199528 (h : S.Finite) : (v510590 k S).Finite := by
  induction k with
  | zero => exact (h.insert _).insert _
  | succ k t => exact (((t.union (t.image2 _ t)).union (t.image2 _ t)).union (t.image _)).union (t.image _)
theorem v078602 {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ v510590 k S) : ∑ i ∈ s, x i ∈ v510590 (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact v130047
  | cons i s n t =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact add (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem v227210 {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ v510590 k S) : ∏ i ∈ s, x i ∈ v510590 (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact v452230
  | cons i s n t =>
    rw [Finset.prod_cons, Finset.card_cons]
    exact mul (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem pow (h : a ∈ v510590 k S) (n : ℕ) : a ^ n ∈ v510590 (k + n) S := by simpa using v227210 (s := .range n) fun _ _ => h
theorem v284890 (n : ℕ) : (n : A) ∈ v510590 n S := by simpa using v078602 (k := 0) (S := S) (s := .range n) fun _ _ => v452230
omit [Inv A] in
def v288669 (d : ℕ) (S : Set A) : Set A[X] := {f | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ S}
omit [Inv A] in
theorem v288669.mono (h : f ∈ v288669 d S) (s : S ⊆ S') (l : d ≤ e := by omega) : f ∈ v288669 e S' := ⟨h.1.trans l, fun i => s (h.2 i)⟩
omit [Inv A] in
theorem v288669.fin (h : S.Finite) : (v288669 d S).Finite := Finite.of_injOn (f := fun (f : A[X]) (i : Fin (d + 1)) => f.coeff i)
  (t := {g | ∀ i, g i ∈ S}) (fun _ a i => a.2 i.1) (fun _ a _ b e => (ext_iff_natDegree_le a.1 b.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩)
  (Finite.pi' fun _ : Fin (d + 1) => h)
namespace v288669
theorem up (h : f ∈ v288669 d (v510590 j S)) (l : d ≤ e := by omega) (l' : j ≤ k := by omega) : f ∈ v288669 e (v510590 k S) := mono h (fun _ a => w419881.up a l') l
theorem v454453 (h : a ∈ v510590 k S) (l : i ≤ d := by omega) : monomial i a ∈ v288669 d (v510590 k S) :=
  ⟨(natDegree_monomial_le a).trans l, fun j => by rw [coeff_monomial]; split_ifs; exacts [h, v130047]⟩
theorem C (h : a ∈ v510590 k S) : C a ∈ v288669 d (v510590 k S) := v454453 h
theorem v665726 : (0 : A[X]) ∈ v288669 d (v510590 k S) := ⟨Nat.zero_le _, fun _ => v130047⟩
theorem X (l : 1 ≤ d := by omega) : X ∈ v288669 d (v510590 k S) := v454453 v452230
variable (p : f ∈ v288669 d (v510590 k S))
include p
theorem add (q : g ∈ v288669 d (v510590 k S)) : f + g ∈ v288669 d (v510590 (k + 1) S) :=
  ⟨natDegree_add_le_of_degree_le p.1 q.1, fun i => coeff_add f g i ▸ w419881.add (p.2 i) (q.2 i)⟩
theorem v480196 : -f ∈ v288669 d (v510590 (k + 1) S) := ⟨(natDegree_neg f).trans_le p.1, fun i => coeff_neg f i ▸ w419881.v480196 (p.2 i)⟩
theorem v121055 (q : g ∈ v288669 d (v510590 k S)) : f - g ∈ v288669 d (v510590 (k + 2) S) := sub_eq_add_neg f g ▸ add (up p) (v480196 q)
theorem v888293 (h : a ∈ v510590 k S) : Polynomial.C a * f ∈ v288669 d (v510590 (k + 1) S) :=
  ⟨(natDegree_C_mul_le a f).trans p.1, fun i => coeff_C_mul f ▸ w419881.mul h (p.2 i)⟩
theorem mul (q : g ∈ v288669 e (v510590 k S)) : f * g ∈ v288669 (d + e) (v510590 (k + (d + e) + 2) S) := ⟨natDegree_mul_le_of_le p.1 q.1, fun i => by
  obtain l | l := le_or_gt i (d + e)
  · rw [coeff_mul]; exact w419881.up (v078602 fun x _ => w419881.mul (p.2 _) (q.2 _)) (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le p.1 q.1).trans_lt l)]; exact v130047⟩
theorem w107538 : derivative f ∈ v288669 (d - 1) (v510590 (k + d + 1) S) := ⟨(natDegree_derivative_le f).trans (Nat.sub_le_sub_right p.1 1), fun i => by
  rw [coeff_derivative, ← Nat.cast_succ]
  obtain l | l := le_or_gt (i + 1) d
  · exact w419881.mul (w419881.up (p.2 _)) (w419881.up (v284890 _))
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt l), zero_mul]; exact v130047⟩
theorem ev (h : a ∈ v510590 k S) : f.eval a ∈ v510590 (k + 2 * d + 2) S := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
  exact w419881.up (v078602 (k := k + d + 1) fun i m => w419881.mul (w419881.up (p.2 i)) (w419881.up (pow h i) (by simp at m; omega))) (by simp; omega)
theorem v957874 (q : g ∈ v288669 1 (v510590 k S)) : f.comp g ∈ v288669 d (v510590 (k + d * (d + 3)) S) := by
  induction d generalizing f with
  | zero => rw [eq_C_of_natDegree_le_zero p.1, C_comp]; exact C (p.2 0)
  | succ d t =>
    rw [← f.divX_mul_X_add, add_comp, mul_comp, X_comp, C_comp]
    exact up (add (mul (t ⟨by rw [natDegree_divX_eq_natDegree_tsub_one]; have := p.1; omega, fun i => by rw [coeff_divX]; exact p.2 _⟩) (up q))
      (C (w419881.up (p.2 0)))) le_rfl (by ring_nf; omega)
omit p in
theorem v964276 [Nontrivial A] (m : g.Monic) (n : ℕ) : ∀ k f, g ∈ v288669 d (v510590 k S) → f ∈ v288669 d (v510590 k S) → f.degree < n →
    ∃ q ∈ v288669 d (v510590 (k + 4 * n) S), ∃ r ∈ v288669 d (v510590 (k + 4 * n) S), f = g * q + r ∧ r.degree < g.degree := by
  induction n with
  | zero => exact fun k f _ p l => ⟨0, v665726, f, p, by simp, l.trans_le (zero_le_degree_iff.2 m.ne_zero)⟩
  | succ n t =>
    intro k f a p l
    obtain c | c := lt_or_ge f.degree g.degree
    · exact ⟨0, v665726, f, up p, by simp, c⟩
    have o : f ≠ 0 := fun o => m.ne_zero (degree_eq_bot.1 (le_bot_iff.1 (by simpa only [o, degree_zero] using c)))
    have u := div_wf_lemma ⟨c, o⟩ m
    obtain ⟨q, b, r, b', e, l'⟩ := t (k + 3) _ (up a) ⟨(natDegree_le_natDegree u.le).trans p.1, fun i => by
      rw [coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
      exact w419881.v121055 (w419881.up (p.2 i)) (w419881.mul (p.2 _) (by split_ifs; exacts [a.2 _, v130047]))⟩
      (u.trans_le (Order.le_of_lt_succ (by exact_mod_cast l)))
    exact ⟨_, up (add b (v454453 (w419881.up (p.2 f.natDegree)) ((Nat.sub_le _ g.natDegree).trans p.1))), r, up b', by
      rw [← C_mul_X_pow_eq_monomial, coeff_natDegree]; linear_combination e, l'⟩
end v288669
end
section
variable {K K' : Type} [Field K] [Field K'] {S S' : Set (K × K')} {k d : ℕ} {f : (K × K')[X]}
def Z (S : Set (K × K')) : Prop := ∀ u ∈ S, u.1 = 0 ↔ u.2 = 0
theorem Z.v308409 (h : Z S) {u} (m : u ∈ S) (o : u ≠ 0) : u⁻¹ * u = 1 :=
  Prod.ext (inv_mul_cancel₀ fun e => o (Prod.ext e ((h u m).1 e))) (inv_mul_cancel₀ fun e => o (Prod.ext ((h u m).2 e) e))
theorem Z.v730958 (h : Z S) (p : f ∈ v288669 d S) (o : f ≠ 0) : (C f.leadingCoeff⁻¹ * f).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one (h.v308409 (p.2 _) (leadingCoeff_ne_zero.2 o))
theorem w501216 (b : K × K') : (f.eval b).1 = (f.map (.fst K K')).eval b.1 := by
  simpa using (eval₂_hom (p := f) (.fst K K') b).symm.trans (eval_map _ _).symm
theorem w206100 (b : K × K') : (f.eval b).2 = (f.map (.snd K K')).eval b.2 := by
  simpa using (eval₂_hom (p := f) (.snd K K') b).symm.trans (eval_map _ _).symm
structure w840385 {A : Type} [CommRing A] (G : ℕ → Set A) : Prop where
  one : 0 ∈ G 0 ∧ 1 ∈ G 0
  st : ∀ k, ∀ a ∈ G k, a ∈ G (k + 1) ∧ -a ∈ G (k + 1) ∧ ∀ b ∈ G k, a + b ∈ G (k + 1) ∧ a * b ∈ G (k + 1)
theorem w840385.up {A : Type} [CommRing A] {G : ℕ → Set A} (g : w840385 G) : Monotone G := monotone_nat_of_le_succ fun k a m => (g.st k a m).1
theorem w348245 {G : ℕ → Set (K × K')} (g : w840385 G) (s : S ⊆ G 0) (z : Z (G (2 * k))) :
    ∀ u ∈ v510590 k S, ∃ p ∈ G (2 * k), ∃ q ∈ G (2 * k), IsUnit q ∧ u * q = p := by
  induction k with
  | zero => exact fun u m => ⟨u, by rcases m with rfl | rfl | m; exacts [g.one.1, g.one.2, s m], 1, g.one.2, isUnit_one, mul_one u⟩
  | succ k t =>
    have w780697 : G (2 * k) ⊆ G (2 * (k + 1)) := g.up (by omega)
    have m : ∀ {a b}, a ∈ G (2 * k) → b ∈ G (2 * k) → a * b ∈ G (2 * k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
    replace t := t fun u a => z u (w780697 a)
    rintro _ ((((a | ⟨x, a, y, b, rfl⟩) | ⟨x, a, y, b, rfl⟩) | ⟨x, a, rfl⟩) | ⟨x, a, rfl⟩) <;> obtain ⟨p, a1, q, a2, a3, w560602⟩ := t _ a
    · exact ⟨p, w780697 a1, q, w780697 a2, a3, w560602⟩
    · obtain ⟨p', w747348, q', w583709, w462446, w810668⟩ := t _ b
      exact ⟨_, ((g.st _ _ (m a1 w583709)).2.2 _ (m w747348 a2)).1, _, (g.st _ _ (m a2 w583709)).1, a3.mul w462446, by rw [← w560602, ← w810668]; ring⟩
    · obtain ⟨p', w747348, q', w583709, w462446, w810668⟩ := t _ b
      exact ⟨_, (g.st _ _ (m a1 w747348)).1, _, (g.st _ _ (m a2 w583709)).1, a3.mul w462446, by rw [← w560602, ← w810668]; ring⟩
    · exact ⟨_, (g.st _ _ (g.st _ _ a1).2.1).1, q, w780697 a2, a3, by rw [← w560602]; ring⟩
    obtain rfl | o := eq_or_ne p 0
    · exact ⟨0, w780697 a1, q, w780697 a2, a3, by rw [a3.mul_left_eq_zero.1 w560602]; ext <;> simp⟩
    have := IsUnit.of_mul_eq_one_right _ (z.v308409 (w780697 a1) o)
    refine ⟨q, w780697 a2, p, w780697 a1, this, ?_⟩
    obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (isUnit_of_mul_isUnit_left (w560602 ▸ this))
    rw [← w560602]; ext <;> simp [c.ne_zero, c'.ne_zero]
structure w287700 (r : K → K → Prop) : Prop where
  zero : ∀ x, x = 0 ↔ r x 0 ∧ r 0 x
  sc : ∀ x y z, z ≠ 0 → (r (x * z ^ 2) (y * z ^ 2) ↔ r x y)
variable (r : K → K → Prop) (r' : K' → K' → Prop)
def v364617 (S : Set (K × K')) : Prop := ∀ u ∈ S, ∀ v ∈ S, r u.1 v.1 ↔ r' u.2 v.2
def Core : Prop := ∀ d S, S.Finite → v364617 r r' (v510590 (ack 4 (ack 4 d)) S) → ∀ b, ∃ b', v364617 r r' (eval (b, b') '' v288669 d (v510590 0 S))
variable {r r'}
omit [Field K] [Field K'] in
theorem v364617.mono (h : v364617 r r' S') (s : S ⊆ S') : v364617 r r' S := fun u a v b => h u (s a) v (s b)
variable (ρ : w287700 r) (ρ' : w287700 r')
include ρ ρ'
theorem v364617.z (h : v364617 r r' S) (o : 0 ∈ S) : Z S := fun u a => by rw [ρ.zero, ρ'.zero]; exact (h u a 0 o).and (h 0 o u a)
theorem v364617.w348245 {G : ℕ → Set (K × K')} (g : w840385 G) (s : S ⊆ G 0) (h : v364617 r r' (G (2 * k + 2))) : v364617 r r' (v510590 k S) := fun u a v b => by
  have t := w419881.w348245 g s ((h.mono (g.up (Nat.le_add_right _ 2))).z ρ ρ' (g.up (Nat.zero_le _) g.one.1))
  obtain ⟨⟨_, a1, q, a2, a3, rfl⟩, _, w747348, q', w583709, w462446, rfl⟩ := And.intro (t u a) (t v b)
  have m : ∀ {k a b}, a ∈ G k → b ∈ G k → a * b ∈ G (k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
  have := h _ (m (m a1 a2) (m w583709 w583709)) _ (m (m w747348 w583709) (m a2 a2))
  obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (a3.mul w462446)
  rw [show u * q * q * (q' * q') = u * (q * q') ^ 2 by ring, show v * q' * q' * (q * q) = v * (q * q') ^ 2 by ring] at this
  exact (ρ.sc _ _ _ c.ne_zero).symm.trans (this.trans (ρ'.sc _ _ _ c'.ne_zero))
theorem v364617.v955376 {β : K × K'} (h : v364617 r r' (eval β '' v288669 (2 ^ (2 * k + 2)) (v510590 (8 ^ (2 * k + 2)) S))) : v364617 r r' (v510590 k (insert β S)) := by
  refine v364617.w348245 ρ ρ' (G := fun j => eval β '' v288669 (2 ^ j) (v510590 (8 ^ j) S)) ⟨⟨⟨_, v288669.C v130047, eval_C⟩, _, v288669.C v452230, eval_C⟩, ?_⟩ ?_ h
  · rintro j _ ⟨f, p, rfl⟩
    have := Nat.pow_le_pow_left (show 2 ≤ 8 by omega) j
    have := Nat.two_pow_pos j
    exact ⟨⟨f, v288669.up p, rfl⟩, ⟨_, v288669.up (v288669.v480196 p), eval_neg _ _⟩, by
      rintro _ ⟨g, q, rfl⟩; exact ⟨⟨_, v288669.up (v288669.add p q), eval_add⟩, _, v288669.up (v288669.mul p q), eval_mul⟩⟩
  · rintro _ (rfl | a); exacts [⟨_, v288669.X, eval_X⟩, ⟨_, v288669.C (v929462 a), eval_C⟩]
end
end w399838.w419881
