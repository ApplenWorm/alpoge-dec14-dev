import P.M53586
import P.M92392

set_option autoImplicit false
noncomputable section
namespace w399838.w419881
open Set w060607 MvPolynomial
attribute [local irreducible] w857491
variable {K : Type} [Field K] {R x : ℕ}
theorem w789778 {σ : Type} {P Q : MvPolynomial σ K} (p : v071449 R P) (q : v071449 R Q) (o : 2 ≤ R) : v071449 (w857491^[8] R) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le p.1 q.1).trans (w180749 8 R)), fun m => by
    have g := (w680206 (K := K) o).st
    rw [sub_eq_add_neg]
    exact ((g 1 _ (g 0 _ (p.2 m)).1).2.2 _ (g 0 _ (q.2 m)).2.1).1⟩
theorem w501259 {σ : Type} [Fintype σ] {P : MvPolynomial σ K} (p : v071449 R P) (o : 2 ≤ R) (i : σ) : v071449 (w857491^[4] R) (pderiv i P) :=
  ⟨(w172399 i P).trans (p.1.trans (w180749 4 R)), fun m => by
    rw [coeff_pderiv]
    by_cases h : m + Finsupp.single i 1 ∈ P.support
    · have := v281426 p.1 h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      exact w722621 (p.2 _) (by simpa using w511838 (K := K) (c := m i + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega : 1 ≤ R)) o
    · rw [notMem_support_iff.1 h, zero_mul]; exact w031921 ((by omega : 1 ≤ R).trans (w180749 4 R))⟩
theorem w019502 {a b : ℕ} (p : a ≤ x) (q : b ≤ x) : a * b ≤ w857491 x := (Nat.mul_le_mul (by omega) (by omega)).trans (v032406 x)
variable {T : w385834 K} {α β : Type} [v405338 K α] [v405338 K β] {w : T.W} (a : α)
def w675108 (R : ℕ) (a : α) : Set (Polynomial K) := v657442 (v405338.e a) '' {P | v071449 R P}
theorem w095265 (P : MvPolynomial (v405338.ι K (α × K)) K) (t : K) : (v657442 (v405338.e a) P).eval t = w399838.ev (a, t) P :=
  (w992355 _ P t).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
variable {a} in
theorem w167747 {R' : ℕ} (l : R ≤ R') : w025910 (K := K) (w675108 R a) ⊆ w025910 (w675108 R' a) := fun _ ⟨f, ⟨P, p, e⟩, h⟩ => ⟨f, ⟨P, w172116 p l, e⟩, h⟩
variable [CharZero K]
theorem w272860 {b : β} (h : ∀ j, v405338.e (K := K) b j ∈ w025910 (w675108 R a)) : w816339 K R a b := fun j => by
  obtain ⟨_, ⟨P, p, rfl⟩, o, e⟩ := h j
  exact ⟨P, p, w095265 a P _ ▸ e, (not_forall.1 (mt (Polynomial.zero_of_eval_zero _) o)).imp fun t n => w095265 a P t ▸ n⟩
theorem w754396 (R : ℕ) : {z : K | w123946 R z}.ncard ≤ w857491^[3] R := by
  have f := v288669.fin (d := R) (finite_Icc (-R : ℤ) R)
  have t := w274578 (f.image (Polynomial.map (algebraMap ℤ K)))
  have := v032406 R
  have s : {z : K | w123946 R z} ⊆ w025910 (Polynomial.map (algebraMap ℤ K) '' v288669 R (Icc (-R : ℤ) R)) := fun z ⟨P, o, d, c, e⟩ =>
    ⟨_, ⟨P, ⟨d, fun i => abs_le.1 (c i)⟩, rfl⟩, (Polynomial.map_ne_zero_iff (algebraMap ℤ K).injective_int).2 o,
      (Polynomial.eval_map_algebraMap P z).trans e⟩
  refine (ncard_le_ncard s t.1).trans ((t.2 R (by
      rintro _ ⟨P, p, rfl⟩; exact Polynomial.natDegree_map_le.trans p.1)).trans (w019502 ((ncard_image_le f).trans
        ((w348167 (finite_Icc _ _) R).trans (v049081 (x := w857491 R) ?_ (by nlinarith)))) (w180749 2 R)))
  rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
  have : 2 * R ≤ w857491 R := by nlinarith
  omega
theorem w514435 (c : v811181 K α ≤ R) : (w675108 (K := K) R a).Finite ∧ (w025910 (K := K) (w675108 R a)).ncard ≤ w857491^[5] R := by
  obtain ⟨f, n⟩ := w038129 (σ := v405338.ι K α ⊕ Unit) (w230733 (K := K) R) R
  exact ⟨f.image _, ((w274578 (f.image _)).2 R (by rintro _ ⟨P, p, rfl⟩; exact (w669455 _ P).trans p.1)).trans (w019502
    ((ncard_image_le f).trans (n.trans (v049081 ((w754396 R).trans (Nat.le_add_right _ 2)) ((v049081 (x := R) (by omega)
      (by rw [Fintype.card_sum]; exact add_le_add c (by simp))).trans ((w180749 2 _).trans (Nat.le_add_right _ 2)))))) (w180749 4 R))⟩
theorem v122109 (o : One (T.r w)) (l : 45 ≤ x) (c : v811181 K α < x) (z : K) :
    (z ∈ w025910 (w675108 (ack 4 (ack 4 x)) a) ∨ ¬ {z' | Eqv T x w (a, z) w (a, z')}.Countable) ∧
      ∃ z' ∈ w025910 (w675108 (ack 4 (ack 4 x)) a), Eqv T x w (a, z) w (a, z') := by
  have e : w857491^[8] (w857491^[8] (w857491^[8] x)) ≤ ack 4 (ack 4 x) := (w098987 24 x).trans (ack_mono_right 4 (le_trans (by omega) (v799560 le_rfl)))
  have y := w180749 8 x
  by_cases h : z ∈ w025910 (w675108 (w857491^[8] x) a)
  · exact have := w167747 ((w180749 8 _).trans ((w180749 8 _).trans e)) h; ⟨.inl this, z, this, fun _ _ _ _ => .rfl⟩
  obtain ⟨f, n⟩ := w514435 a (c.le.trans y)
  obtain ⟨Y, w223984, y2, z', w501625, w822701⟩ := o.w938749 _ f z h
  have t : Y ⊆ {z' | Eqv T x w (a, z) w (a, z')} := fun z' m P Q p q => by
    have := w223984 z' m _ ⟨_, w789778 p q (by omega), rfl⟩
    rwa [w095265, w095265, w399838.ev, w399838.ev, map_sub, map_sub, ← o.sub, ← o.sub] at this
  refine ⟨.inr (mt (·.mono t) y2), z', w167747 e ?_, t w501625⟩
  generalize w857491^[8] x = s at *
  have u := w180749 8 s
  obtain ⟨m, b, rfl⟩ | ⟨_, ⟨P, p, rfl⟩, _, ⟨Q, q, rfl⟩, _, b, d⟩ := w822701
  · have := (b.trans n).trans (w761155 (show 5 ≤ 8 by omega) s)
    exact ⟨Polynomial.X - .C (m : K), ⟨_, w789778 (R := w857491^[8] s) (w913296 (by omega) (.inr ())) (w907492 (w511838 (c := m)
      (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp [v657442]⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩
  have r := w234773 (σ := v405338.ι K α ⊕ Unit) (by rw [Fintype.card_sum, Fintype.card_unit]; exact c.trans_le y) p q (by omega)
  refine ⟨_, ?_, d⟩
  obtain rfl | rfl := b
  · exact ⟨_, w172116 (w501259 r (by omega) _) (w761155 (show 4 ≤ 8 by omega) (w857491^[8] s)), by rw [w663618, map_mul]⟩
  · exact ⟨_, w789778 (R := w857491^[8] s) r (w907492 (w511838 (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp⟩
end w399838.w419881
