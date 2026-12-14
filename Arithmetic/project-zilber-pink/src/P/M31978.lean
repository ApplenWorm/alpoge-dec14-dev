import P.M24435
import P.M79974
import P.M06449
import P.M75234
import P.M64941

set_option autoImplicit false
set_option pp.maxSteps 200
noncomputable section
namespace w399838.K.w007812
open MvPolynomial Filter Topology SignType Set w060607

theorem w859880 {a b : ℝ} (h : a ≤ 0 ↔ b ≤ 0) (k : 0 ≤ a ↔ 0 ≤ b) : sign a = sign b := by
  rcases lt_trichotomy a 0 with c | c | c
  · rw [sign_neg c, sign_neg (lt_of_not_ge fun e => c.not_ge (k.2 e))]
  · rw [c, le_antisymm (h.1 c.le) (k.1 c.ge)]
  · rw [sign_pos c, sign_pos (lt_of_not_ge fun e => c.not_ge (h.2 e))]
theorem w741303 {a b c d : ℝ} (h : sign (a - b) = sign (c - d)) : a ≤ b ↔ c ≤ d := by
  rw [← sub_nonpos, ← sign_nonpos_iff, h, sign_nonpos_iff, sub_nonpos]
theorem v537254 : w419881.Core (K := ℝ) (K' := ℝ) (· ≤ ·) (· ≤ ·) := fun d S f ok b => by
  have l : d + 2 + 3 * (d * (d + 1)) ≤ ack 4 (ack 4 d) := by
    refine le_trans ?_ ((w650768 d).trans (ack_le_ack (by omega) (ack_le_ack (by omega) le_rfl)))
    rcases d with _ | d
    · decide
    · exact le_trans (by nlinarith [Nat.zero_le (d ^ 3), Nat.zero_le (d ^ 2)]) (v049081 (a := d + 1 + 2) (b := 3) le_rfl (by omega))
  obtain ⟨b', h⟩ := w296653 d (fun m => w419881.v510590 (d + 2 + 3 * m) S) (fun _ => w419881.w199528 f) (fun _ _ l _ a => w419881.up a (by omega))
    (fun k l => w419881.up (w419881.v284890 k) (by omega)) (fun m x a y b z c w e => w419881.up (w419881.v121055 (w419881.mul a b) (w419881.mul c e)) (by omega))
    (fun x a => w859880 (ok x (w419881.up a l) 0 w419881.v130047) (ok 0 w419881.v130047 x (w419881.up a l))) b
  refine ⟨b', forall_mem_image.2 fun P p => forall_mem_image.2 fun Q q => w741303 ?_⟩
  simpa using h (P - Q) (w419881.v288669.v121055 p q).1 fun k => w419881.up ((w419881.v288669.v121055 p q).2 k) (by omega)

theorem v291750 {α β : Type} {A : Set α} {f : α → Set β} {m n : ℕ} (h : A.encard ≤ m) (k : ∀ a ∈ A, (f a).encard ≤ n) :
    (⋃ a ∈ A, f a).encard ≤ (m * n : ℕ) := by
  refine le_trans ?_ ((mul_le_mul_left h (n : ℕ∞)).trans_eq (Nat.cast_mul m n).symm)
  have := finite_of_encard_le_coe h
  clear h
  induction A, this using Finite.induction_on with
  | empty => simp
  | insert i _ ih =>
    rw [biUnion_insert, encard_insert_of_notMem i, add_mul, one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (k _ (.inl rfl)) (ih fun a m => k a (.inr m)))
theorem w793848 {α β ι : Type} [Fintype ι] {A : Set α} {B : Set β} {m : ℕ} (f : β → ι → α) (h : A.encard ≤ m) (k : ∀ b ∈ B, ∀ i, f b i ∈ A)
    (i : InjOn f B) : B.encard ≤ (m ^ Fintype.card ι : ℕ) := by
  refine (encard_le_encard_of_injOn (t := univ.pi fun _ => A) (fun b m i _ => k b m i) i).trans ?_
  rw [encard_pi_eq_prod_encard, Finset.prod_const, Nat.cast_pow]
  exact pow_le_pow_left' h _
theorem w123075 {p : Polynomial ℝ} {n : ℕ} (z : p ≠ 0) (d : p.natDegree ≤ n) : {t | p.eval t = 0}.encard ≤ n :=
  (encard_le_encard (t := p.roots.toFinset) fun t m => by simpa [z] using m).trans (by
    rw [encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.2 ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans d)))
theorem w602679 (s : ℕ) : {z : ℝ | w123946 s z}.encard ≤ w857491^[3] s := by
  have a := w793848 (A := Icc (-s : ℤ) s) (B := {P : Polynomial ℤ | P ≠ 0 ∧ P.natDegree ≤ s ∧ ∀ i, |P.coeff i| ≤ s}) (m := w857491 s)
    (fun P (i : Fin (s + 1)) => P.coeff i) (by
      rw [← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, Int.card_Icc]
      exact Nat.cast_le.2 (le_trans (show _ ≤ 2 * (s + 2) by omega) ((Nat.mul_le_mul_right _ (by omega)).trans (v032406 s))))
    (fun P m i => abs_le.1 (m.2.2 i)) fun _ a _ b e =>
      (Polynomial.ext_iff_natDegree_le a.2.1 b.2.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩
  refine le_trans (encard_le_encard fun z (⟨P, h⟩ : w123946 s z) => mem_biUnion (x := P) (by exact ⟨h.1, h.2.1, h.2.2.1⟩)
    (by exact (Polynomial.eval_map_algebraMap P z).trans h.2.2.2)) ((v291750 a fun P m => w123075 ((Polynomial.map_ne_zero_iff
      (algebraMap ℤ ℝ).injective_int).2 m.1) (Polynomial.natDegree_map_le.trans m.2.1)).trans (Nat.cast_le.2 ?_))
  have := w962675 s
  exact v904578 (x := w857491 (w857491 s)) (v049081 (by omega) (by simp; omega)) (w180749 2 s)
variable {σ τ : Type} {R R' : ℕ} {x y z : σ → ℝ} {P Q : MvPolynomial σ ℝ} {c t : ℝ}
theorem w682903 (h : P.totalDegree ≤ R) {m : σ →₀ ℕ} (k : m ∈ P.support) (i : σ) : m i ≤ R :=
  (monomial_le_degreeOf i k).trans ((degreeOf_le_totalDegree P i).trans h)
theorem w151749 [Fintype σ] (n : Fintype.card σ ≤ R) : {P : MvPolynomial σ ℝ | v071449 R P}.encard ≤ w857491^[4] R := by
  classical
  refine (w793848 (fun P (m : σ → Fin (R + 1)) => P.coeff (Finsupp.equivFunOnFinite.symm fun i => m i)) (w602679 R) (fun P h _ => h.2 _)
    fun P a Q b e => MvPolynomial.ext _ _ fun m => ?_).trans (Nat.cast_le.2 ?_)
  · by_cases l : ∀ i, m i ≤ R
    · simpa using congrFun e fun i => ⟨m i, Nat.lt_succ_of_le (l i)⟩
    · rw [notMem_support_iff.1 fun k => l (w682903 a.1 k), notMem_support_iff.1 fun k => l (w682903 b.1 k)]
  · have := (w017750 n).trans (w180749 2 (w857491 R))
    exact v049081 (x := w857491^[3] R) (by omega) (this.trans (Nat.le_add_right _ _))

def E (R : ℕ) (x y : σ → ℝ) : Prop := ∀ P Q, v071449 R P → v071449 R Q → (eval x P ≤ eval x Q ↔ eval y P ≤ eval y Q)
theorem E.mono (h : E R' x y) (l : R ≤ R') : E R x y := fun P Q p q => h P Q (w172116 p l) (w172116 q l)
theorem E.symm (h : E R x y) : E R y x := fun P Q p q => (h P Q p q).symm
theorem E.trans (h : E R x y) (k : E R y z) : E R x z := fun P Q p q => (h P Q p q).trans (k P Q p q)
theorem E.eq (h : E R x y) (p : v071449 R P) (q : v071449 R Q) (e : eval x P = eval x Q) : eval y P = eval y Q :=
  le_antisymm ((h P Q p q).1 e.le) ((h Q P q p).1 e.ge)
theorem w106151 (p : v071449 R P) : v071449 R (0 : MvPolynomial τ ℝ) := ⟨R.zero_le, fun _ => w031921 (w008539 (p.2 0))⟩
theorem E.comp (h : E R x y) {f : τ → σ} (i : Function.Injective f) {x' y' : τ → ℝ} (a : ∀ j, x (f j) = x' j) (b : ∀ j, y (f j) = y' j) :
    E R x' y' := fun P Q p q => by
  have k : ∀ P : MvPolynomial τ ℝ, v071449 R P → v071449 R (rename f P) := fun P p => ⟨(totalDegree_rename_le _ _).trans p.1, fun m => by
    by_cases z : (rename f P).coeff m = 0
    · exact z ▸ w031921 (w008539 (p.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ z
      exact coeff_rename_mapDomain f i P u ▸ p.2 u⟩
  simpa only [eval_rename, show x ∘ f = x' from funext a, show y ∘ f = y' from funext b] using h _ _ (k P p) (k Q q)
theorem w789778 (p : v071449 R P) (q : v071449 R Q) (l : 2 ≤ R) : v071449 (w857491^[8] R) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le p.1 q.1).trans (w180749 8 R)), fun m => by
    simpa [sub_eq_add_neg] using w467931 (w758391 (p.2 m) (w180749 4 R)) (w722621 (w511838 (c := -1) (by simp; omega) (by omega)) (q.2 m) l)
      (l.trans (w180749 4 R))⟩
theorem w118672 (l : 2 ≤ R) (h : ∀ D, v071449 (w857491^[8] R) D → sign (eval x D) = sign (eval y D)) : E R x y := fun P Q p q =>
  w741303 (by simpa using h _ (w789778 p q l))
theorem v224196 (b : w524132 R) : 2 ≤ R := le_trans (by omega) b

theorem w717100 (l : 2 ≤ R) {u u' : ℝ} (h : (w857491^[10] R : ℕ) ≤ t) (a : t ^ w857491^[10] R ≤ u) (b : t ^ w857491^[10] R ≤ u') :
    E R (Sum.elim (fun _ : Unit => t) fun _ : Unit => u) (Sum.elim (fun _ => t) fun _ => u') := w118672 l fun D d => by
  rw [show w857491^[10] R = w857491 (w857491 (w857491^[8] R)) from rfl] at h a b
  have s2 := l.trans (w180749 8 R)
  generalize w857491^[8] R = s at *
  rcases eq_or_ne D 0 with rfl | z
  · simp
  obtain ⟨i, m, M⟩ := D.support.exists_max_image (fun m => toLex (m (.inr ()), m (.inl ()))) (support_nonempty.2 z)
  have w624511 := v032406 s
  have w886459 := v032406 (w857491 s)
  have t1 : 1 ≤ t := le_trans (by exact_mod_cast by nlinarith) h
  have A := fun m => w891315.w085240 s _ (w891315.w174985 Complex.ofRealHom (d.2 m))
  have k : ∀ u, t ^ w857491 (w857491 s) ≤ u → sign (eval (Sum.elim (fun _ : Unit => t) fun _ : Unit => u) D) = sign (D.coeff i) := fun u a => by
    have u1 : 1 ≤ u := (one_le_pow₀ t1).trans a
    rw [eval_eq']
    refine v202846 (M := s + 1) (B := t) m (fun j => Finset.prod_pos fun o _ => pow_pos (by rcases o with _ | _ <;> simp <;> linarith) _)
      (fun j n e => ?_) (fun j => by simpa using (A j).1) (by simpa using (A i).2.1 (by simpa using m)) (lt_of_lt_of_le ?_ h)
    · simp only [Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr, PUnit.default_eq_unit]
      rw [← mul_assoc, ← pow_succ']
      rcases Prod.Lex.toLex_le_toLex.1 (M j n) with o | o
      · have := w682903 d.1 n (.inl ())
        exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ t1 (by nlinarith)).trans a) (by positivity)).trans ((pow_succ' _ _).ge.trans
          ((pow_le_pow_right₀ u1 o).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ t1))))
      · rw [show j (.inr ()) = i (.inr ()) from o.1]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t1 (lt_of_le_of_ne o.2 fun w => e (Finsupp.ext fun
          | .inl _ => w
          | .inr _ => o.1))) (by positivity)
    · have := w919638 (σ := Unit ⊕ Unit) (by simpa using s2) d.1
      exact_mod_cast (Nat.mul_le_mul this (show (s + 1) * (s + 1) ≤ w857491 s by nlinarith)).trans_lt (by nlinarith)
  rw [k u a, k u' b]
theorem w617739 : w568767 := fun R b => ⟨fun S d f u l => by
    obtain ⟨u', s, a⟩ := (f.and_eventually (eventually_ge_atTop _)).exists
    refine d () u' () u ((w717100 (v224196 b) le_rfl a (le_trans ?_ l)).comp Sum.inr_injective (fun _ => rfl) fun _ => rfl) s
    exact_mod_cast (v049081 (x := w857491^[10] R) (by omega) (by omega)).trans (w461592 (k := 11) b), fun S d t l f u m => by
    obtain ⟨u', s, a⟩ := (f.and_eventually (eventually_ge_atTop _)).exists
    have k := w461592 (k := 10) b
    have h := (Nat.cast_le.2 k).trans l
    exact d () (t, u') () (t, u) (w717100 (v224196 b) h a ((pow_le_pow_right₀ (le_trans (by
      exact_mod_cast one_le_two.trans ((v224196 b).trans (w180749 10 R))) h) k).trans m)) s⟩
end w399838.K.w007812
