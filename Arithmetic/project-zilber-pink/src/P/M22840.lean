import P.M58883
import P.M19077
import P.M02019
import P.M14512

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w333915
open MvPolynomial Finset Filter Topology
variable {s a a' m r n d R : ℕ} {ζ : V s} {ρ : ℝ} {κ κ' : Type} {F : ℕ → ℕ} {S : Set (V a)}

def w100349 (ζ : V s) (κ : Type) : Set (MvPolynomial κ ℂ) := Set.range (Sum.elim (fun i => C (ζ i)) X)
section
variable {Q : MvPolynomial κ ℂ}
theorem w675108.X (i : κ) : w675108 (w100349 ζ κ) n (X i) := .gen ⟨.inr i, rfl⟩
theorem w675108.v957260 (h : w675108 (w100349 ζ κ) n Q) : Q.totalDegree ≤ 2 ^ n := by
  induction h with
  | gen h => obtain ⟨i | i, rfl⟩ := h <;> simp [Nat.one_le_two_pow]
  | one => simp
  | zero => simp
  | neg _ h => simpa using h
  | add _ _ h k => exact (totalDegree_add _ _).trans (max_le (by omega) (by omega))
  | mul _ _ h k => exact (totalDegree_mul _ _).trans (by omega)
theorem w675108.v282541 (h : w675108 (w100349 ζ κ) n Q) (o : κ) : w675108 (w100349 ζ κ) (2 * n) (pderiv o Q) := by
  classical
  induction h with
  | gen h =>
    obtain ⟨i | i, rfl⟩ := h
    · rw [Sum.elim_inl, pderiv_C]; exact .zero
    · rw [Sum.elim_inr, pderiv_X, Pi.single_apply]; split_ifs; exacts [.one, .zero]
  | one => rw [pderiv_one]; exact .zero
  | zero => rw [map_zero]; exact .zero
  | neg _ h => rw [map_neg]; exact h.neg
  | add _ _ h k => rw [map_add]; exact (h.add k).mono
  | mul p q h k => rw [pderiv_mul]; exact (h.mul q.mono).add (.mul p.mono k)
theorem v594492 {j : ℕ} (h : n ≤ A j R) : 2 ^ 2 ^ (n + 5) ≤ A (j + 1) R := (N.w641148 n).trans (w693945.w160126 ▸ ack_mono_right 6 h)
theorem v379739 {j k : ℕ} (h : n ≤ A j R) (l : k ≤ 32 * 2 ^ n) : k ≤ A (j + 1) R ∧ 2 ^ k ≤ A (j + 1) R :=
  have := (Nat.pow_le_pow_right two_pos (show k ≤ 2 ^ (n + 5) by rw [pow_add]; omega)).trans (v594492 h)
  ⟨k.lt_two_pow_self.le.trans this, this⟩
variable (L : w580223 ζ F)
include L
theorem w328156 (R : ℕ) : R ≤ F R := (w693945.v381367 le_rfl).trans (L.w779923.le R)
theorem w181648 (h : w675108 (w100349 ζ κ) n Q) (l : n ≤ A 8 R) : w417379 ζ (F R) Q := by
  obtain ⟨P, p, e⟩ := h.lift (U := Set.range X)
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨X i, ⟨i, rfl⟩, aeval_X _ i⟩)
  have := v379739 l (k := 2 ^ n) (by omega)
  exact ⟨P, ⟨p.v115716.1.trans (this.1.trans (L.w779923.le R)), fun m => (p.v115716.2 m).trans (Nat.cast_le.2 (this.2.trans (L.w779923.le R)))⟩, e.symm⟩
theorem w507637 (B : w524132 R) {Q : MvPolynomial (Option (Fin r)) ℂ} (h : w417379 ζ R Q) (l : r ≤ R) : w675108 (w100349 ζ _) (A 3 (F R)) Q := by
  obtain ⟨P, p, rfl⟩ := h
  have h0 := w328156 L R
  have h1 := L.up.1.trans (L.w779923.mono R.zero_le)
  have h2 : s + (R + 1) ≤ A 1 (F R) := (v379739 (j := 0) le_rfl (by have := (F R).lt_two_pow_self; change _ ≤ 32 * 2 ^ F R; omega)).1
  have h3 := w693945.w857491 (B.trans h0) (le_add_self.trans h2) h2
  have h4 := w693945.up (k := 1 + 1) h2
  exact ((w675108.w846178 p.1 p.2 (m := s + (R + 1)) (by simpa using l)).w460173
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ _) ℤ →ₐ[ℤ] MvPolynomial _ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨i, (aeval_X _ i).symm⟩)).mono
    (v379739 (j := 1 + 1) le_rfl (by have := (A (1 + 1) (F R)).lt_two_pow_self; omega)).1
end

variable {Q : MvPolynomial (Option (Fin r)) ℂ}
theorem w768148 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) (y : ℂ) : (v892529 Q p).eval y = eval (fun o => o.elim y p) Q := by
  unfold v892529
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem w528898 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : (v892529 Q p).derivative = v892529 (pderiv none Q) p := by
  unfold v892529
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp] <;> ring
theorem w744512 (h : Q ≠ 0) {x : V r} (hx : x ∈ w544874 ρ r) : ∃ x ∈ w544874 ρ r, v892529 Q x ≠ 0 := by_contra fun c => h (by
  refine w200661 (x := fun o => o.elim 0 x) ?_
  filter_upwards [(w611580.preimage (show Continuous fun (y : Option (Fin r) → ℂ) i => y (some i) by fun_prop)).mem_nhds hx] with y hy
  have := w768148 Q (fun i => y (some i)) (y none)
  rw [show v892529 Q (fun i => y (some i)) = 0 from by_contra fun e => c ⟨_, hy, e⟩, Polynomial.eval_zero] at this
  exact (congrArg (eval · Q) (funext fun o => by cases o <;> rfl)).trans this.symm)

def w964983 (S : Set (V a)) : Subalgebra ℂ (S → ℂ) where
  carrier := {f | ∃ F, AnalyticOnNhd ℂ F S ∧ f = fun x => F x.1}
  mul_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F * G, h.mul k, rfl⟩
  add_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F + G, h.add k, rfl⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticOnNhd_const, rfl⟩
theorem v202846 {x : V a} (hx : x ∈ w544874 ρ a) : IsDomain (w964983 (w544874 ρ a)) := by
  haveI : Nonempty (w544874 ρ a) := ⟨⟨x, hx⟩⟩
  haveI : NoZeroDivisors (w964983 (w544874 ρ a)) := ⟨by
    rintro ⟨_, F, h, rfl⟩ ⟨_, G, k, rfl⟩ e
    refine or_iff_not_imp_left.2 fun c => Subtype.ext (funext fun y => ?_)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => c (Subtype.ext e)
    exact w649117 w611580 w121712 x.2 (h x x.2).continuousAt hx k (fun y hy => congrFun (congrArg Subtype.val e) ⟨y, hy⟩) y y.2⟩
  exact NoZeroDivisors.to_isDomain _
def ev (x : S) : w964983 S →+* ℂ := (Pi.evalRingHom _ x).comp (w964983 S).val.toRingHom
def v795964 (γ : Fin r → w964983 S) : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (w964983 S) :=
  aeval fun o => o.elim Polynomial.X fun i => Polynomial.C (γ i)
theorem w976094 (γ : Fin r → w964983 S) (c : ℂ) : (v795964 γ).toRingHom (C c) = .C (algebraMap ℂ _ c) := by simp [v795964, Polynomial.algebraMap_apply]
theorem w794893 (γ : Fin r → w964983 S) : (v795964 γ).toRingHom (X none) = .X := by simp [v795964]
theorem w770363 (γ : Fin r → w964983 S) (i : Fin r) : (v795964 γ).toRingHom (X (some i)) = .C (γ i) := by simp [v795964]
theorem w529939 (γ : Fin r → w964983 S) (x : S) (Q : MvPolynomial (Option (Fin r)) ℂ) : (v795964 γ Q).map (ev x) = v892529 Q fun i => ev x (γ i) := by
  unfold v892529 v795964
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, Polynomial.map_C]; rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem w853709 (γ : Fin r → w964983 S) (x : S) (b : w964983 S) : ev x ((v795964 γ Q).eval b) = (v892529 Q fun i => ev x (γ i)).eval (ev x b) := by
  rw [← w529939, Polynomial.eval_map, Polynomial.eval₂_at_apply]
theorem w320139 {γ : Fin r → w964983 S} {b : w964983 S} {U : Set (w964983 S)} (h : w675108 (w100349 ζ _) n Q) (u : ∀ i, algebraMap ℂ _ (ζ i) ∈ U) (v : ∀ i, γ i ∈ U)
    (z : ∀ x, (v892529 Q fun i => ev x (γ i)).eval (ev x b) = 0) (x : S) (c : (v892529 Q fun i => ev x (γ i)) ≠ 0) : w851393 U (8 * 2 ^ n) b := by
  have := (h.w460173 (v795964 γ).toRingHom (W := w523471 U) (by
    rintro _ ⟨i | _ | i, rfl⟩
    exacts [.inr ⟨_, u i, (w976094 γ _).symm⟩, .inl (w794893 γ), .inr ⟨_, v i, (w770363 γ i).symm⟩])).v325187
  exact ⟨v795964 γ Q, fun e => c (by rw [← w529939, e, Polynomial.map_zero]), this.1.trans (by omega), this.2,
    Subtype.ext (funext fun x => (w853709 γ x b).trans (z x))⟩

theorem w066701 : w033972 := fun s ζ F R L B a m ρ g h Q la lm hg hh w412269 w277309 z ⟨x, hx, c⟩ => by
  classical
  haveI := v202846 hx
  let ξ : Fin a → w964983 (w544874 ρ a) := fun i => ⟨_, (· i), analyticOnNhd_pi_iff.1 analyticOnNhd_id i, rfl⟩
  let γ : Fin m → w964983 (w544874 ρ a) := fun i => ⟨_, (g · i), analyticOnNhd_pi_iff.1 hg i, rfl⟩
  let U := Set.range (Sum.elim (fun i => algebraMap ℂ _ (ζ i)) ξ)
  obtain ⟨p, p0, p1, p2, w042049⟩ := w851393.w719260 (U := U) (c := ⟨_, h, hh, rfl⟩) (univ.image γ) _ (forall_mem_image.2 fun i _ => by
      obtain ⟨P, a1, a2, a3⟩ := w412269 i
      obtain ⟨y, hy, c⟩ := w744512 a2 hx
      exact w320139 (γ := ξ) (w507637 L B a1 la) (fun i => ⟨.inl i, rfl⟩) (fun i => ⟨.inr i, rfl⟩)
        (fun x => (w768148 _ _ _).trans (a3 x x.2)) ⟨y, hy⟩ c)
    (w320139 (γ := γ) (w507637 L B w277309 lm) (fun i => .inl ⟨.inl i, rfl⟩) (fun i => .inr (mem_image_of_mem γ (mem_univ i)))
      (fun x => z x x.2) ⟨x, hx⟩ c)
  obtain ⟨P, a1, rfl⟩ := (w675108.w249014 p1 p2).lift (U := w100349 ζ _) (v795964 ξ).toRingHom (by
    rintro _ (rfl | ⟨_, ⟨i | i, rfl⟩, rfl⟩)
    exacts [⟨_, ⟨.inr none, rfl⟩, w794893 ξ⟩, ⟨_, ⟨.inl i, rfl⟩, w976094 ξ _⟩, ⟨_, ⟨.inr (some i), rfl⟩, w770363 ξ i⟩])
  have w747348 : (univ.image γ).card ≤ A 3 (F R) := card_image_le.trans (w693945.v381367 (by simpa using lm.trans (w328156 L R)))
  have w583709 := (w844177 _ _).trans ((ack_mono_right 6 (v379739 (j := 3) (R := F R) le_rfl (k := 8 * 2 ^ A 3 (F R) + 2 * (univ.image γ).card)
    (by have := (A 3 (F R)).lt_two_pow_self; omega)).1).trans_eq w693945.w160126.symm)
  refine ⟨P, w181648 (R := F R) L a1 (w693945.up (v379739 w583709 ?_).1), fun e => p0 (e ▸ map_zero _), fun x hx => ?_⟩
  · generalize (ack 5)^[_] _ = k
    have := k.lt_two_pow_self; omega
  · exact (w768148 _ _ _).symm.trans ((w853709 ξ ⟨x, hx⟩ ⟨_, h, hh, rfl⟩).symm.trans ((congrArg _ w042049).trans (map_zero _)))

theorem w607089 (L : w580223 ζ F) (B : w524132 R) {g : V a → V r} {h : V a → ℂ} (la : a ≤ R) (w797567 : r ≤ R) (hg : AnalyticOnNhd ℂ g (w544874 ρ a))
    (hh : AnalyticOnNhd ℂ h (w544874 ρ a)) (w412269 : ∀ i, w822690 ζ R (w544874 ρ a) (g · i)) (z : (w544874 ρ a).Nonempty → ∃ Q, w417379 ζ R Q ∧
      (∀ x ∈ w544874 ρ a, (v892529 Q (g x)).eval (h x) = 0) ∧ ∃ x ∈ w544874 ρ a, v892529 Q (g x) ≠ 0) : w822690 ζ (F (F R)) (w544874 ρ a) h := by
  rcases (w544874 ρ a).eq_empty_or_nonempty with e | e
  · exact ⟨1, w181648 L .one (Nat.zero_le _), one_ne_zero, by simp [e]⟩
  · obtain ⟨Q, a1, a2, a3⟩ := z e
    exact w066701 s ζ F R L B a r ρ g h Q la w797567 hg hh w412269 a1 a2 a3

theorem shift {S Y : Set (V r)} (o : IsOpen S) (u : Y ⊆ S) (y : Y.Nonempty) {f : V r → ℂ} (hf : ∀ x ∈ S, ContinuousAt f x)
    (h : w675108 (w100349 ζ _) n Q) (h0 : Q ≠ 0) (z : ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0) :
    ∃ P, w675108 (w100349 ζ _) (8 * 2 ^ (2 ^ n + 3 + n)) P ∧ (∀ p ∈ Y, (v892529 P p).eval (f p) = 0) ∧ ∃ p ∈ Y, v892529 P p ≠ 0 := by
  classical
  obtain ⟨w, w247127, w187560⟩ : ∃ w : Option (Fin r) → ℕ, (∀ i, w i ≤ 2 ^ n) ∧ eval (fun i => (w i : ℂ)) Q ≠ 0 := by_contra fun c =>
    h0 (eq_zero_of_eval_zero_at_prod_finset Q (fun _ => (range (2 ^ n + 1)).image Nat.cast) (fun i => by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q i).trans h.v957260)) fun v w573381 => by
      choose w w247127 w187560 using fun i => mem_image.1 (w573381 i)
      exact by_contra fun e => c ⟨w, fun i => Nat.lt_succ_iff.1 (mem_range.1 (w247127 i)), by rwa [funext w187560]⟩)
  let Φ : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Option (Fin r)) ℂ) := aeval fun o =>
    o.elim (.C (X none)) fun i => .C (X (some i)) + .X * ((w (some i) : Polynomial _) - .C (X (some i)))
  have e : ∀ (y : ℂ) (p : V r) (t : ℂ) P, ((Φ P).map (eval fun o => o.elim y p)).eval t =
      eval (fun o => o.elim y fun i => p i + t * (w (some i) - p i)) P := fun y p t P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [Φ, Polynomial.algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; cases i <;> simp [Φ]
  have g : ∀ o, ∀ {k}, w675108 (w523471 (w100349 ζ (Option (Fin r)))) k (.C (X o)) := fun o _ => .gen (.inr ⟨_, ⟨.inr o, rfl⟩, rfl⟩)
  have d := (h.map Φ.toRingHom (W := w523471 (w100349 ζ _)) (m := 2 ^ n + 3) (by
    rintro _ ⟨i | _ | i, rfl⟩
    · exact .gen (.inr ⟨_, ⟨.inl i, rfl⟩, by simp [Φ, Polynomial.algebraMap_apply]⟩)
    · simpa [Φ] using g none
    · simpa [Φ] using (g (some i)).add (.mul (.gen (.inl rfl)) (((w675108.v284890 _).mono (w247127 (some i))).v121055 (g (some i)))))).v325187
  have ex : ∃ k, ∃ p ∈ Y, v892529 ((Φ Q).coeff k) p ≠ 0 := by_contra fun c => w187560 (by
    obtain ⟨p, hp⟩ := y
    have := e (w none) p 1 Q
    rw [show (Φ Q).map _ = 0 from Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, ← w768148, show v892529 _ p = 0 from by_contra fun e => c ⟨k, p, hp, e⟩]; simp, Polynomial.eval_zero] at this
    exact (congrArg (eval · Q) (funext fun o => by cases o <;> simp)).trans this.symm)
  refine ⟨_, d.2 _, fun p hp => ?_, Nat.find_spec ex⟩
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (Option (Fin r)) ℂ), ∀ j, W.coeff j = (Φ Q).coeff (j + Nat.find ex) := by
    induction Nat.find ex with
    | zero => exact ⟨_, fun _ => rfl⟩
    | succ k ih => exact ih.elim fun W h => ⟨W.divX, fun j => by rw [Polynomial.coeff_divX, h, add_right_comm, add_assoc]⟩
  let l : ℂ → V r := fun t i => p i + t * (w (some i) - p i)
  have w702372 : l 0 = p := funext fun i => by simp [l]
  have l1 : Continuous l := by fun_prop
  have c1 : ContinuousAt (fun t => (W.map (eval fun o => o.elim (f (l t)) p)).eval t) 0 := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, ← w768148]
    exact tendsto_finset_sum _ fun j _ => ContinuousAt.mul
      ((Polynomial.continuous _).continuousAt.comp ((hf p (u hp)).comp_of_eq l1.continuousAt w702372)) (by fun_prop)
  have c2 := tendsto_nhds_unique (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds (x := (0 : ℂ)).congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((o.preimage l1).mem_nhds (show l 0 ∈ S from w702372 ▸ u hp))] with t t0 ht
    have := (e (f (l t)) p t Q).trans (z _ ht)
    rw [show (Φ Q).map _ = .X ^ Nat.find ex * W.map (eval fun o => o.elim (f (l t)) p) from Polynomial.ext fun k => by
      rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_map, Polynomial.coeff_map, hW]
      split_ifs with c
      · rw [Nat.sub_add_cancel c]
      · rw [← w768148, show v892529 _ p = 0 from by_contra fun e => Nat.find_min ex (not_le.1 c) ⟨p, hp, e⟩, Polynomial.eval_zero],
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ t0)).symm))
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hW, zero_add, w702372, ← w768148] at c2
  exact c2

theorem w003091 [Fintype κ] (u : κ → V a → ℂ) {φ : V a → V r} (lc : Fintype.card κ ≤ R) (la : a ≤ R) (w797567 : r ≤ R)
    (w464246 : ∀ i, AnalyticOnNhd ℂ (u i) (w544874 ρ a) ∧ w822690 ζ R (w544874 ρ a) (u i)) (pl : ∀ m (f : V a → V m), (∀ i, v921748 1 (w544874 ρ a) f (u i)) →
      ∀ j i, v921748 R (w544874 ρ a) f fun x => fderiv ℂ (u i) x (Pi.single j 1)) (e : ∀ k, ∃ i, ∀ x ∈ w544874 ρ a, φ x k = u i x) : w014574 ζ R ρ φ :=
  ⟨la, w797567, _, lc, fun x i => u ((Fintype.equivFin κ).symm i) x, .v376620 fun i => ⟨(w464246 _).1, fun j => pl _ _
    (fun i => .v850030 ⟨Fintype.equivFin κ i, by simp⟩) j _⟩, fun _ => (w464246 _).2, fun k => (e k).elim fun i e => ⟨Fintype.equivFin κ i, by simpa using e⟩⟩
theorem w570199 {f : V a → V m} {f' : V a → V r} {g : V a → ℂ} (n : w417231 R (w544874 ρ a) f) (h : ∀ i, v921748 1 (w544874 ρ a) f' (f · i))
    (k : v921748 1 (w544874 ρ a) f g) (j : Fin a) : v921748 (1 + R) (w544874 ρ a) f' fun x => fderiv ℂ g x (Pi.single j 1) :=
  ((k.w107538 w611580 n j).comp h).mono (mul_one _).le

theorem v387518 : w720146 := fun s ζ F R L B a r ρ φ H => by
  have l1 := w328156 L R
  have w079641 := l1.trans (w328156 L _)
  have w166225 := (w328156 L (F (F R))).trans (w328156 L _)
  have w285968 : ∀ k ≤ 32 * 2 ^ A 3 (F R), k ≤ F^[4] R := fun k h => ((w693945.up (v379739 le_rfl h).1).trans (L.w779923.le _)).trans w166225
  have w924829 : R < 2 ^ A 3 (F R) := (w693945.v381367 l1).trans_lt Nat.lt_two_pow_self
  have w568345 := (A 3 (F R)).lt_two_pow_self
  have w464246 := H.w464246
  have w412269 := H.w412269
  refine ⟨w464246, fun _ _ => H.mono, fun a' ρ' ψ K u => ?_, fun r' φ' K => ?_, fun r' w797567 h Q w877789 q => ?_⟩ <;>
    obtain ⟨la, w290326, m, lm, f, n, g, e⟩ := H
  · have w791590 := K.w464246
    have w721150 := K.w412269
    obtain ⟨la', -, m', w424811, f', n', g', e'⟩ := K
    have c := analyticOnNhd_pi_iff.1 (n.1.comp w791590 u)
    refine w003091 (Sum.elim (fun i w => f (ψ w) i) fun i w => f' w i) (w285968 _ (by simp; omega)) (w285968 _ (by omega)) (w285968 _ (by omega))
      ?_ (fun _ f₁ p j => ?_) fun k => (e k).elim fun i e => ⟨.inl i, fun x hx => e _ (u hx)⟩
    · rintro (i | i)
      · refine ⟨c i, w607089 L (B.trans w079641) (la'.trans w079641) (la.trans w079641) w791590 (c i)
          (fun i => (w721150 i).mono w079641 subset_rfl fun _ _ => rfl) fun y => ?_⟩
        obtain ⟨Q, a1, a2, a3⟩ := g i
        obtain ⟨P, w747348, w583709, _, ⟨x, hx, rfl⟩, w462446⟩ := shift w611580 u.image_subset (y.image ψ)
          (fun x hx => (analyticOnNhd_pi_iff.1 n.1 i x hx).continuousAt) (w507637 L B a1 la) a2 a3
        exact ⟨P, w181648 L w747348 (w693945.up (v379739 (v379739 (j := 3) le_rfl (by omega)).1 (Nat.mul_le_mul_right _ (by omega))).1), fun x hx => w583709 _ ⟨x, hx, rfl⟩, x, hx, w462446⟩
      · exact ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (w079641.trans w166225) subset_rfl fun _ _ => rfl⟩
    · rintro (i | i)
      · refine ((v921748.v078602 univ fun l _ => (w570199 n' (fun i => p (.inr i)) (.v850030 (e' l)) j).mul
          (((n.2 i l).pull u).comp fun i => p (.inl i))).mono (w285968 _ (by omega))).congr fun x hx => ?_
        have d1 := (n.1 _ (u hx)).differentiableAt
        have d2 := (w791590 x hx).differentiableAt
        refine (w334798 (d1.comp x d2) _ i).symm.trans ?_
        rw [fderiv_comp x d1 d2, ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ ψ x (Pi.single j 1)), map_sum,
          Finset.sum_apply]
        exact sum_congr rfl fun l _ => by rw [map_smul, w334798 d2]; rfl
      · exact (w570199 n' (fun i => p (.inr i)) (.v910903 i) j).mono (w285968 _ (by omega))
  · obtain ⟨-, w612951, m', w424811, f', n', g', e'⟩ := K
    refine w003091 (Sum.elim (fun i w => f w i) fun i w => f' w i) (w285968 _ (by simp; omega)) (w285968 _ (by omega)) (w285968 _ (by omega))
      ?_ (fun _ f₁ p j => ?_) (Fin.addCases (fun k => (e k).elim fun i e => ⟨.inl i, by simpa using e⟩)
        fun k => (e' k).elim fun i e => ⟨.inr i, by simpa using e⟩)
    · rintro (i | i)
      exacts [⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (w079641.trans w166225) subset_rfl fun _ _ => rfl⟩,
        ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (w079641.trans w166225) subset_rfl fun _ _ => rfl⟩]
    · rintro (i | i)
      exacts [(w570199 n (fun i => p (.inl i)) (.v910903 i) j).mono (w285968 _ (by omega)),
        (w570199 n' (fun i => p (.inr i)) (.v910903 i) j).mono (w285968 _ (by omega))]
  · let w : Fin r' → V a → Option (Fin r) → ℂ := fun i x o => o.elim (h x i) (φ x)
    have w373502 := analyticOnNhd_pi_iff.1 w877789
    have w661122 : ∀ i, ∀ x ∈ w544874 ρ a, ∀ o, AnalyticAt ℂ (w i · o) x := fun i x hx o => by
      cases o
      exacts [w373502 i x hx, analyticOnNhd_pi_iff.1 w464246 _ x hx]
    have q0 := fun i => w507637 L B (q i).1 w290326
    have w105579 : ∀ i, ∀ x ∈ w544874 ρ a, eval (w i x) (pderiv none (Q i)) ≠ 0 := fun i x hx => by
      have := ((q i).2 x hx).2
      rwa [w528898, w768148] at this
    have w075445 : ∀ i, AnalyticOnNhd ℂ (fun x => (eval (w i x) (pderiv none (Q i)))⁻¹) (w544874 ρ a) := fun i x hx =>
      (w239122 (w661122 i x hx) _).inv (w105579 i x hx)
    have w552813 : ∀ i, w822690 ζ (F (F R)) (w544874 ρ a) (h · i) := fun i => w607089 L B la w290326 w464246 (w373502 i) w412269 fun ⟨x, hx⟩ =>
      ⟨Q i, (q i).1, fun x hx => ((q i).2 x hx).1, x, hx, fun e => ((q i).2 x hx).2 (by rw [e]; simp)⟩
    have fd := fun i x hx P => w408502 (fun o => (w661122 i x hx o).differentiableAt.hasFDerivAt) P
    refine w003091 (Sum.elim (fun i x => f x i) (Sum.elim (fun i x => h x i) fun i x => (eval (w i x) (pderiv none (Q i)))⁻¹))
      (w285968 _ (by simp; omega)) (w285968 _ (by omega)) (w285968 _ (by omega)) ?_ (fun _ f₁ p j => ?_) fun k => ⟨.inr (.inl k), fun _ _ => rfl⟩
    · rintro (i | i | i)
      · exact ⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (w079641.trans w166225) subset_rfl fun _ _ => rfl⟩
      · exact ⟨w373502 i, (w552813 i).mono w166225 subset_rfl fun _ _ => rfl⟩
      · have w221971 : ∀ x y, (v892529 (X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1)
            fun k => w i x (_root_.finSuccEquiv r k)).eval y = y * eval (w i x) (pderiv none (Q i)) - 1 := fun x y => by
          rw [w768148, map_sub, map_mul, eval_X, eval_rename, map_one]
          exact congrArg (y * eval · _ - 1) (funext fun o => by simp)
        refine ⟨w075445 i, w607089 L (B.trans w079641) (g := fun x k => w i x (_root_.finSuccEquiv r k)) (la.trans w079641)
          ((w693945.up (v379739 (j := 3) le_rfl (by omega)).1).trans (L.w779923.le _)) (analyticOnNhd_pi_iff.2 fun k x hx => w661122 i x hx _) (w075445 i)
          (fun k => ?_) fun ⟨x, hx⟩ => ⟨X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1,
            w181648 L (((w675108.X none).mul (((q0 i).v282541 none).w460173
            (rename fun o => some ((_root_.finSuccEquiv r).symm o)).toRingHom ?_)).v121055 .one)
            (w693945.up (v379739 (j := 3) le_rfl (by omega)).1), fun x hx => (w221971 x _).trans
              (sub_eq_zero.2 (inv_mul_cancel₀ (w105579 i x hx))), x, hx, fun c => by
                have := (w221971 x 0).symm.trans (congrArg (Polynomial.eval 0) c)
                simp at this⟩⟩
        · cases _root_.finSuccEquiv r k
          exacts [w552813 i, (w412269 _).mono w079641 subset_rfl fun _ _ => rfl]
        · rintro _ ⟨i | i, rfl⟩
          exacts [⟨.inl i, by simp⟩, ⟨.inr (some ((_root_.finSuccEquiv r).symm i)), by simp⟩]
    · have w857491 : ∀ i o, v921748 1 (w544874 ρ a) f₁ (w i · o) := fun i o => by
        cases o
        exacts [p (.inr (.inl i)), (v921748.v850030 (e _)).comp fun i => p (.inl i)]
      have w594526 := fun l => w570199 n (fun i => p (.inl i)) (.v850030 (e l)) j
      have w353116 : ∀ i, v921748 (1 + (2 ^ A 3 (F R) * 1 + (1 + R))) (w544874 ρ a) f₁ fun x => fderiv ℂ (h · i) x (Pi.single j 1) := fun i =>
        ((p (.inr (.inr i))).mul (v921748.v078602 univ fun l _ => (v921748.w130823 ((w571804 _ (some l)).trans (q0 i).v957260) (w857491 i)).mul (w594526 l))).v480196.congr
          fun x hx => by
          have := congrArg (· (Pi.single j 1)) ((fd i x hx (Q i)).unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq
            (mem_of_superset (w611580.mem_nhds hx) fun y hy => (w768148 _ _ _).symm.trans ((q i).2 y hy).1)))
          simp only [Fintype.sum_option, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at this
          rw [← mul_neg]
          exact (eq_inv_mul_iff_mul_eq₀ (w105579 i x hx)).2 (eq_neg_of_add_eq_zero_left this)
      rintro (i | i | i)
      · exact (w570199 n (fun i => p (.inl i)) (.v910903 i) j).mono (w285968 _ (by omega))
      · exact (w353116 i).mono (w285968 _ (by omega))
      · refine ((((p (.inr (.inr i))).pow 2).v480196.mul (v921748.v078602 univ fun o _ =>
          (v921748.w130823 ((w571804 _ o).trans ((w571804 _ none).trans (q0 i).v957260)) (w857491 i)).mul
            (g' := fun x => fderiv ℂ (w i · o) x (Pi.single j 1)) (d' := 1 + (2 ^ A 3 (F R) * 1 + (1 + R))) ?_)).mono
              (w285968 _ (by omega))).congr fun x hx => ?_
        · cases o
          exacts [w353116 i, (w594526 _).mono (by omega)]
        · refine (congrArg (· (Pi.single j 1)) ((hasDerivAt_inv (w105579 i x hx)).comp_hasFDerivAt x (fd i x hx _)).fderiv).trans ?_
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, Sum.elim_inr, inv_pow]

end w399838.v999912.w333915
