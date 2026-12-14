import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.K.w007812
open Polynomial Filter Topology SignType Set
variable {p q : ℝ[X]} {x y u : ℝ}

theorem v807956 (h : p = 0 ∨ p.eval u ≠ 0) : ∀ᶠ x in 𝓝 u, sign (p.eval x) = sign (p.eval u) := by
  rcases h with rfl | h
  · simp
  rcases h.lt_or_gt with h | h
  · exact (p.continuous.continuousAt.eventually_lt continuousAt_const h).mono fun x k => by rw [sign_neg k, sign_neg h]
  · exact (continuousAt_const.eventually_lt p.continuous.continuousAt h).mono fun x k => by rw [sign_pos k, sign_pos h]
theorem v115716 {a b : ℝ} (h : sign a = sign b) : a = 0 ↔ b = 0 := by rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
theorem v201174 (h : ∀ k, sign (p.coeff k) = sign (q.coeff k)) : p.degree = q.degree :=
  congrArg Finset.max (Finset.ext fun k => by rw [mem_support_iff, mem_support_iff, Ne, v115716 (h k)])
theorem w346028 (h : ∀ k, sign (p.coeff k) = sign (q.coeff k)) : ∀ᶠ t in 𝓝 (0 : ℝ), sign (p.eval t) = sign (q.eval t) := by
  induction p using (InvImage.wf degree wellFounded_lt).induction generalizing q with | _ p ih
  by_cases z : p = 0
  · rw [z, degree_eq_bot.1 ((v201174 h).symm.trans (degree_eq_bot.2 z))]; simp
  by_cases c : p.coeff 0 = 0
  · refine (ih p.divX (degree_divX_lt z) (q := q.divX) fun k => by simpa only [coeff_divX] using h (k + 1)).mono fun t e => ?_
    rw [← divX_mul_X_add p, ← divX_mul_X_add q, c, (v115716 (h 0)).1 c]
    simp [sign_mul, e]
  · have c' := mt (v115716 (h 0)).2 c
    have := h 0
    simp only [coeff_zero_eq_eval_zero] at c c' this
    filter_upwards [v807956 (.inr c), v807956 (.inr c')] with t a b using a.trans (this.trans b.symm)
theorem w278090 (h : ∀ k, sign (p.coeff k) = sign (q.coeff k)) : ∀ᶠ t in atBot ⊔ atTop, sign (p.eval t) = sign (q.eval t) := by
  have e : ∀ t : ℝ, t ≠ 0 → ∀ r : ℝ[X], r.natDegree ≤ p.natDegree → r.eval t = (reflect p.natDegree r).eval t⁻¹ * t ^ p.natDegree :=
    fun t z r l => by
      let := invertibleOfNonzero z
      simpa using (eval₂_reflect_mul_pow (RingHom.id ℝ) t _ r l).symm
  filter_upwards [(tendsto_inv_atBot_zero.sup tendsto_inv_atTop_zero).eventually (w346028 (p := reflect p.natDegree p)
    (q := reflect p.natDegree q) fun k => by simpa only [coeff_reflect] using h _),
    eventually_sup.2 ⟨eventually_ne_atBot (0 : ℝ), eventually_ne_atTop 0⟩] with t a z
  rw [e t z p le_rfl, e t z q (natDegree_le_natDegree (v201174 h).ge), sign_mul, sign_mul, a]
theorem shift (h : ∀ k, sign ((derivative^[k] p).eval x) = sign ((derivative^[k] q).eval y)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), sign (p.eval (t + x)) = sign (q.eval (t + y)) := by
  have e : ∀ k (r : ℝ[X]) z, sign ((taylor z r).coeff k) = sign ((derivative^[k] r).eval z) := fun k r z => by
    rw [taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul, sign_mul,
      sign_pos (Nat.cast_pos.2 k.factorial_pos), one_mul]
  simpa only [taylor_eval] using w346028 (p := taylor x p) (q := taylor y q) fun k => by rw [e, e, h]
theorem w338738 (h : ∀ k, sign ((derivative^[k] p).eval x) = sign ((derivative^[k] p).eval y)) :
    ∀ z ∈ Icc x y, sign (p.eval z) = sign (p.eval x) := by
  induction p using (InvImage.wf degree wellFounded_lt).induction with | _ p ih
  by_cases c : p = 0
  · simp [c]
  intro z m
  have k := ih _ (degree_derivative_lt c) fun k => h (k + 1)
  have a := left_mem_Icc.2 (m.1.trans m.2)
  have b := right_mem_Icc.2 (m.1.trans m.2)
  rcases le_total 0 (p.derivative.eval x) with s | s
  · have := monotoneOn_of_deriv_nonneg (convex_Icc x y) p.continuous.continuousOn p.differentiable.differentiableOn fun t i => by
      rw [p.deriv, ← sign_nonneg_iff, k t (interior_subset i), sign_nonneg_iff]; exact s
    exact le_antisymm ((sign.mono (this m b m.2)).trans_eq (h 0).symm) (sign.mono (this a m m.1))
  · have := antitoneOn_of_deriv_nonpos (convex_Icc x y) p.continuous.continuousOn p.differentiable.differentiableOn fun t i => by
      rw [p.deriv, ← sign_nonpos_iff, k t (interior_subset i), sign_nonpos_iff]; exact s
    exact le_antisymm (sign.mono (this a m m.1)) ((h 0).trans_le (sign.mono (this m b m.2)))
theorem w480374 (h : ∀ k, sign ((derivative^[k] p).eval x) = sign ((derivative^[k] p).eval y)) (m : u ∈ uIcc x y) :
    sign (p.eval u) = sign (p.eval x) :=
  (mem_uIcc.1 m).elim (w338738 h u) fun m => (w338738 (fun k => (h k).symm) u m).trans (h 0).symm

variable {G : Set (ℝ[X] × ℝ[X])}
def S (G : Set (ℝ[X] × ℝ[X])) (b b' : ℝ) : Prop := ∀ g ∈ G, sign (g.1.eval b) = sign (g.2.eval b')
structure w889322 (G : Set (ℝ[X] × ℝ[X])) : Prop where
  fin : G.Finite
  co : ∀ g ∈ G, ∀ k, sign (g.1.coeff k) = sign (g.2.coeff k)
  w107538 : ∀ g ∈ G, g.1 ≠ 0 → (derivative g.1, derivative g.2) ∈ G
theorem w889322.v858917 (F : w889322 G) (k : ℕ) : ∀ g ∈ G, (derivative^[k] g.1, derivative^[k] g.2) ∈ G := by
  induction k with
  | zero => exact fun g m => m
  | succ k ih =>
    intro g m
    by_cases z : g.1 = 0
    · have := degree_eq_bot.1 ((v201174 (F.co g m)).symm.trans (degree_eq_bot.2 z))
      rwa [z, this, iterate_derivative_zero, ← show g = (0, 0) from Prod.ext z this]
    · exact ih _ (F.w107538 g m z)
theorem w889322.v467638 (F : w889322 G) : ∀ᶠ t in atBot ⊔ atTop, S G t t := (eventually_all_finite F.fin).2 fun g m => w278090 (F.co g m)
theorem w889322.w124419 (F : w889322 G) {C : Set ℝ} (c : IsPreconnected C) (z : ∀ y ∈ C, ∀ g ∈ G, g.1 ≠ 0 → g.1.eval y = 0 → ∃ y', S G y y')
    (e : (C ∩ {b | ∃ b', S G b b'}).Nonempty) : C ⊆ {b | ∃ b', S G b b'} := by
  refine c.subset_of_closure_inter_subset (isOpen_iff_mem_nhds.2 fun b ⟨b', h⟩ => ?_) e fun b ⟨h, m⟩ => of_not_not fun n => ?_
  · have := (eventually_all_finite F.fin).2 fun g m => shift fun k => h _ (F.v858917 k g m)
    exact (((continuous_sub_right b).tendsto' b 0 (sub_self b)).eventually this).mono fun x s =>
      ⟨x - b + b', fun g m => by simpa using s g m⟩
  · obtain ⟨x, ⟨x', s⟩, t⟩ := ((mem_closure_iff_frequently.1 h).and_eventually ((eventually_all_finite F.fin).2 fun g i =>
      v807956 (p := g.1) (or_iff_not_imp_left.2 fun a o => n (z b m g i a o)))).exists
    exact n ⟨x', fun g i => (t g i).symm.trans (s g i)⟩
theorem w889322.v187697 (F : w889322 G) (d : derivative p ≠ 0) (m : (p, q) ∈ G)
    (z : ∀ y, ∀ g ∈ G, g.1 ≠ 0 → g.1.eval y = 0 → g ≠ (p, q) → ∃ y', S G y y') (h : p.eval x ≠ 0) : ∃ x', S G x x' := by
  have p0 : p ≠ 0 := fun e => d (by rw [e, derivative_zero])
  have k : ∀ C : Set ℝ, IsPreconnected C → x ∈ C → (∀ y ∈ C, p.eval y ≠ 0) → (∃ y, y ∈ C ∧ ∃ y', S G y y') → ∃ x', S G x x' :=
    fun C c i n e => F.w124419 c (fun y j g a b o => z y g a b o fun w => n y j (by rwa [w] at o)) e i
  by_cases l : ∀ y ∈ Iic x, p.eval y ≠ 0
  · exact k _ isPreconnected_Iic self_mem_Iic l (((eventually_le_atBot x).and (eventually_sup.1 F.v467638).1).exists.imp
      fun y a => ⟨a.1, y, a.2⟩)
  by_cases r : ∀ y ∈ Ici x, p.eval y ≠ 0
  · exact k _ isPreconnected_Ici self_mem_Ici r (((eventually_ge_atTop x).and (eventually_sup.1 F.v467638).2).exists.imp
      fun y a => ⟨a.1, y, a.2⟩)
  push Not at l r
  obtain ⟨α, ⟨a1, a2⟩, a3⟩ := exists_max_image {y ∈ Iic x | p.eval y = 0} id ((finite_setOfPred_isRoot p0).subset fun _ a => a.2) l
  obtain ⟨β, ⟨w747348, w583709⟩, w462446⟩ := exists_min_image {y ∈ Ici x | p.eval y = 0} id ((finite_setOfPred_isRoot p0).subset fun _ a => a.2) r
  have i : x ∈ Ioo α β := ⟨lt_of_le_of_ne a1 fun e => h (e ▸ a2), lt_of_le_of_ne w747348 fun e => h (e ▸ w583709)⟩
  obtain ⟨c, c1, c2⟩ := exists_deriv_eq_zero (i.1.trans i.2) p.continuous.continuousOn (a2.trans w583709.symm)
  exact k _ isPreconnected_Ioo i (fun y j o => (le_total y x).elim (fun w => j.1.not_ge (a3 y ⟨w, o⟩)) fun w => j.2.not_ge (w462446 y ⟨w, o⟩))
    ⟨c, c1, z c _ (F.w107538 _ m p0) d (p.deriv ▸ c2) fun e => (degree_derivative_lt p0).ne (congrArg (·.1.degree) e)⟩
def w167535 (G : Set (ℝ[X] × ℝ[X])) : Prop := ∀ g ∈ G, ∀ h ∈ G, h.1 ≠ 0 → ∀ x x', h.1.eval x = 0 → h.2.eval x' = 0 → ∃ r ∈ G,
  r.1.degree < h.1.degree ∧ (sign (r.1.eval x) = sign (r.2.eval x') → sign (g.1.eval x) = sign (g.2.eval x'))
theorem w889322.w499190 (F : w889322 G) (R : w167535 G) (j : ℕ) : ∀ b, ∃ b', S {g ∈ G | g.1.degree < j} b b' := by
  have sub : ∀ j : ℕ, w889322 {g ∈ G | g.1.degree < j} := fun j => ⟨F.fin.subset fun _ a => a.1, fun g m => F.co g m.1,
    fun g m z => ⟨F.w107538 g m.1 z, (degree_derivative_lt z).trans m.2⟩⟩
  have all : ∀ j : ℕ, (∀ y, ∀ g ∈ G, g.1.degree < j → g.1 ≠ 0 → g.1.eval y = 0 → ∃ y', S G y y') →
      ∀ b, ∃ b', S {g ∈ G | g.1.degree < j} b b' := fun j h b => (sub j).w124419 isPreconnected_univ
    (fun y _ g m a o => (h y g m.1 m.2 a o).imp fun _ s g m => s g m.1) ((sub j).v467638.exists.imp fun t s => ⟨trivial, t, s⟩) trivial
  induction j with
  | zero => exact all 0 fun y g _ l z => (z (degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 l))).elim
  | succ j ih =>
    have up : ∀ h ∈ G, h.1.degree ≤ j → h.1 ≠ 0 → ∀ x x', h.1.eval x = 0 → h.2.eval x' = 0 → S {g ∈ G | g.1.degree < j} x x' →
        S G x x' := fun h m l z x x' a b s g i => (R g i h m z x x' a b).elim fun r w => w.2.2 (s r ⟨w.1, w.2.1.trans_le l⟩)
    have one : ∀ y, ∀ g ∈ {g ∈ G | g.1.degree < j}, g.1 ≠ 0 → g.1.eval y = 0 → ∃ y', S G y y' := fun y g m z o =>
      (ih y).imp fun y' s => up g m.1 m.2.le z y y' o ((v115716 (s g m)).1 o) s
    refine all _ fun u ⟨p, q⟩ m l z o => of_not_not fun n => ?_
    replace l : p.degree ≤ j := by rw [degree_eq_natDegree z] at l ⊢; exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast l)
    have d : derivative p ≠ 0 := fun e => z (by
      have := eq_C_of_derivative_eq_zero e
      rw [this] at o ⊢; simpa using o)
    have F' : w889322 (insert (p, q) {g ∈ G | g.1.degree < j}) := ⟨(sub j).fin.insert _, forall_mem_insert.2 ⟨F.co _ m, (sub j).co⟩,
      forall_mem_insert.2 ⟨fun z => .inr ⟨F.w107538 _ m z, (degree_derivative_lt z).trans_le l⟩, fun g i z => .inr ((sub j).w107538 g i z)⟩⟩
    have ev : ∀ᶠ x in 𝓝[≠] u, p.eval x ≠ 0 ∧ ∀ g ∈ {g ∈ G | g.1.degree < j}, sign (g.1.eval x) = sign (g.1.eval u) :=
      ((finite_setOfPred_isRoot z).eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite u)).and (((eventually_all_finite (sub j).fin).2 fun g i =>
        v807956 (or_iff_not_imp_left.2 fun a o => n (one u g i a o))).filter_mono nhdsWithin_le_nhds)
    have of := fun x => F'.v187697 (x := x) d (.inl rfl) fun y g i a o e => (one y g (i.resolve_left e) a o).imp fun y' s g i =>
      s g (i.elim (· ▸ m) And.left)
    obtain ⟨x, ⟨x1, w838305⟩, w862646⟩ := ((ev.filter_mono (nhdsLT_le_nhdsNE u)).and self_mem_nhdsWithin).exists
    obtain ⟨y, ⟨w223984, y2⟩, w501625⟩ := ((ev.filter_mono (nhdsGT_le_nhdsNE u)).and self_mem_nhdsWithin).exists
    obtain ⟨⟨x', w986635⟩, y', w419095⟩ := of x x1, of y w223984
    have ne : sign (q.eval x') ≠ sign (q.eval y') := fun e => x1 ((v115716 (w480374 (fun k => (F'.v858917 k _ (.inl rfl)).elim
      (fun w => by rw [show derivative^[k] p = p from congrArg Prod.fst w]; exact (w986635 _ (.inl rfl)).trans (e.trans (w419095 _ (.inl rfl)).symm))
      fun w => (w838305 _ w).trans (y2 _ w).symm) (mem_uIcc_of_le (le_of_lt w862646) (le_of_lt w501625)))).1 o)
    obtain ⟨u', u1, w780697⟩ := intermediate_value_uIcc (a := x') (b := y') q.continuous.continuousOn (show (0 : ℝ) ∈ _ from of_not_not fun w => by
      rcases lt_trichotomy (q.eval x') 0 with a | a | a
      · exact ne (by rw [sign_neg a, sign_neg (lt_of_not_ge fun b => w (mem_uIcc_of_le a.le b))])
      · exact w (a ▸ left_mem_uIcc)
      · exact ne (by rw [sign_pos a, sign_pos (lt_of_not_ge fun b => w (mem_uIcc_of_ge b a.le))]))
    refine n ⟨u', up _ m l z u u' o w780697 fun g i => (w838305 g i).symm.trans ((w986635 g (.inr i)).trans (w480374 (fun k => ?_) u1).symm)⟩
    have w := (sub j).v858917 k g i
    exact (w986635 _ (.inr w)).symm.trans ((w838305 _ w).trans ((y2 _ w).symm.trans (w419095 _ (.inr w))))

theorem w675756 {A : Type} [Semiring A] {U : Set A} (h : U.Finite) (d : ℕ) : {P : A[X] | P.natDegree ≤ d ∧ ∀ k, P.coeff k ∈ U}.Finite :=
  .of_finite_image (f := fun P (i : Fin (d + 1)) => P.coeff i) ((Finite.pi fun _ => h).subset
    (forall_mem_image.2 fun _ m i _ => m.2 i)) fun _ a _ b e =>
      (ext_iff_natDegree_le a.1 b.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩
theorem w296653 (d : ℕ) (W : ℕ → Set (ℝ × ℝ)) (fin : ∀ m, (W m).Finite) (mono : Monotone W) (nat : ∀ k ≤ d, (k : ℝ × ℝ) ∈ W 0)
    (cl : ∀ m, ∀ x ∈ W m, ∀ y ∈ W m, ∀ z ∈ W m, ∀ w ∈ W m, x * y - z * w ∈ W (m + 1))
    (sg : ∀ x ∈ W (d * (d + 1)), sign x.1 = sign x.2) (b : ℝ) : ∃ b', ∀ P : (ℝ × ℝ)[X], P.natDegree ≤ d → (∀ k, P.coeff k ∈ W 0) →
      sign (P.eval (b, b')).1 = sign (P.eval (b, b')).2 := by
  have z : ∀ m, 0 ∈ W m := fun m => mono m.zero_le (by simpa using nat 0 d.zero_le)
  have top : ∀ e, W ((d - e) * (d + 1)) ⊆ W (d * (d + 1)) := fun e => mono (Nat.mul_le_mul_right _ (Nat.sub_le d e))
  have up : ∀ e e' n, e' < e → e ≤ d → n ≤ d + 1 → W ((d - e) * (d + 1) + n) ⊆ W ((d - e') * (d + 1)) := fun e e' n a b c =>
    mono ((Nat.add_le_add_left c _).trans ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))
  have ev : ∀ (P : (ℝ × ℝ)[X]) x x', (P.map (.fst ℝ ℝ)).eval x = (P.eval (x, x')).1 ∧ (P.map (.snd ℝ ℝ)).eval x' = (P.eval (x, x')).2 :=
    fun P x x' => ⟨(eval_map _ _).trans (eval₂_at_apply (RingHom.fst ℝ ℝ) (x, x')),
      (eval_map _ _).trans (eval₂_at_apply (RingHom.snd ℝ ℝ) (x, x'))⟩
  let H := {P : (ℝ × ℝ)[X] | P.natDegree ≤ d ∧ ∀ k, P.coeff k ∈ W ((d - P.natDegree) * (d + 1))}
  have F : w889322 ((fun P => (P.map (.fst ℝ ℝ), P.map (.snd ℝ ℝ))) '' H) := by
    refine ⟨((w675756 (fin _) d).subset fun P m => ⟨m.1, fun k => top _ (m.2 k)⟩).image _, forall_mem_image.2 fun P m k => by
      simpa using sg _ (top _ (m.2 k)), forall_mem_image.2 fun P m _ => ⟨derivative P, ⟨((natDegree_derivative_le P).trans (Nat.sub_le _ _)).trans m.1,
        fun k => ?_⟩, by simp only [derivative_map]⟩⟩
    rw [coeff_derivative]
    rcases le_or_gt (k + 1) P.natDegree with l | l
    · refine up _ _ 1 (natDegree_derivative_lt (by omega)) m.1 (by omega) ?_
      simpa using cl _ _ (m.2 (k + 1)) _ (mono (Nat.zero_le _) (nat _ (l.trans m.1))) _ (z _) _ (z _)
    · rw [coeff_eq_zero_of_natDegree_lt l, zero_mul]; exact z _
  obtain ⟨b', h⟩ := F.w499190 (forall_mem_image.2 fun P m => forall_mem_image.2 fun Q n q0 x x' a a' => by
    have w575353 : Q.eval (x, x') = 0 := Prod.ext ((ev Q x x').1.symm.trans a) ((ev Q x x').2.symm.trans a')
    have s := sg _ (top _ (n.2 Q.natDegree))
    have c : (Q.coeff Q.natDegree).1 ≠ 0 := fun e => q0 (by
      rw [leadingCoeff_eq_zero.1 (Prod.ext e ((v115716 s).1 e) : Q.leadingCoeff = 0), Polynomial.map_zero])
    have dq : (Q.map (.fst ℝ ℝ)).degree = Q.natDegree := (degree_map_eq_of_leadingCoeff_ne_zero _ c).trans
      (degree_eq_natDegree fun e => q0 (by rw [e, Polynomial.map_zero]))
    have i0 : 0 < Q.natDegree := Nat.pos_of_ne_zero fun e => c (by
      rw [eq_C_of_natDegree_eq_zero e, eval_C] at w575353; rw [e, w575353]; rfl)
    rcases lt_or_ge P.natDegree Q.natDegree with l | l
    · exact ⟨_, ⟨P, m, rfl⟩, dq ▸ (degree_map_le.trans degree_le_natDegree).trans_lt (by exact_mod_cast l), id⟩
    have red : ∀ j μ (P : (ℝ × ℝ)[X]), (∀ k, Q.coeff k ∈ W μ) → (∀ k, P.coeff k ∈ W μ) → (∀ k, Q.natDegree + j ≤ k → P.coeff k = 0) →
        ∃ r : (ℝ × ℝ)[X], (∀ k, r.coeff k ∈ W (μ + j)) ∧ (∀ k, Q.natDegree ≤ k → r.coeff k = 0) ∧
          r.eval (x, x') = Q.coeff Q.natDegree ^ j * P.eval (x, x') := fun j => by
      induction j with
      | zero => exact fun μ P _ a b => ⟨P, a, b, by simp⟩
      | succ j ih =>
        intro μ P a b e
        obtain ⟨r, r1, r2, w080042⟩ := ih (μ + 1) (C (Q.coeff Q.natDegree) * P - C (P.coeff (Q.natDegree + j)) * (X ^ j * Q))
          (fun k => mono μ.le_succ (a k)) (fun k => by
            rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
            exact cl _ _ (a _) _ (b _) _ (b _) _ (by split_ifs; exacts [a _, z _])) fun k l => by
            rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega)]
            rcases l.eq_or_lt with rfl | l
            · rw [Nat.add_sub_cancel, mul_comm, sub_self]
            · rw [e k l, coeff_eq_zero_of_natDegree_lt (p := Q) (n := k - j) (by omega), mul_zero, mul_zero, sub_self]
        exact ⟨r, by rwa [add_comm j, ← add_assoc], r2, by simp [w080042, w575353, pow_succ, mul_assoc]⟩
    obtain ⟨r, r1, r2, w080042⟩ := red (d + 1) _ P n.2 (fun k => mono (Nat.mul_le_mul_right _ (by omega)) (m.2 k))
      fun k l => coeff_eq_zero_of_natDegree_lt (m.1.trans_lt (by omega))
    have w773159 : r.natDegree < Q.natDegree := (natDegree_le_iff_coeff_eq_zero.2 fun k l => r2 k (by omega)).trans_lt (Nat.sub_one_lt i0.ne')
    refine ⟨_, ⟨r, ⟨w773159.le.trans n.1, fun k => up _ _ _ w773159 n.1 le_rfl (r1 k)⟩, rfl⟩,
      dq ▸ (degree_map_le.trans degree_le_natDegree).trans_lt (by exact_mod_cast w773159), fun e => ?_⟩
    simp only [(ev _ x x').1, (ev _ x x').2, w080042, Prod.fst_mul, Prod.snd_mul, Prod.pow_fst, Prod.pow_snd, sign_mul, sign_pow, ← s] at e ⊢
    exact mul_left_cancel₀ (pow_ne_zero _ (sign_ne_zero.2 c)) e) (d + 1) b
  refine ⟨b', fun P l m => ?_⟩
  rw [← (ev P b b').1, ← (ev P b b').2]
  exact h _ ⟨⟨P, ⟨l, fun k => mono (Nat.zero_le _) (m k)⟩, rfl⟩,
    (degree_map_le.trans degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le l)⟩
theorem v202846 {ι : Type} {s : Finset ι} {c v : ι → ℝ} {M B : ℝ} {i : ι} (m : i ∈ s) (v0 : ∀ j, 0 < v j) (h : ∀ j ∈ s, j ≠ i → B * v j ≤ v i)
    (b : ∀ j, |c j| ≤ M) (l : 1 ≤ M * |c i|) (k : s.card * (M * M) < B) : sign (∑ j ∈ s, c j * v j) = sign (c i) := by
  classical
  have M0 := (abs_nonneg _).trans (b i)
  have w858269 : 0 < B := lt_of_le_of_lt (by positivity) k
  have : |∑ j ∈ s.erase i, c j * v j| < |c i| * v i := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M * (v i / B)) fun j n => ?_).trans
      (nsmul_le_nsmul_left (mul_nonneg M0 (div_pos (v0 i) w858269).le) Finset.card_erase_le))).trans_lt ?_
    · rw [abs_mul, abs_of_pos (v0 j)]
      exact mul_le_mul (b j) ((le_div_iff₀' w858269).2 (h j (Finset.mem_of_mem_erase n) (Finset.ne_of_mem_erase n))) (v0 j).le M0
    · have c0 : 0 < |c i| := abs_pos.2 fun e => by rw [e] at l; norm_num at l
      rw [nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ w858269, mul_right_comm |c i|]
      refine mul_lt_mul_of_pos_right (lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left k c0)) (v0 i)
      nlinarith [mul_le_mul_of_nonneg_left l (mul_nonneg s.card.cast_nonneg M0)]
  rw [← Finset.add_sum_erase _ _ m]
  have w := abs_lt.1 this
  rcases lt_trichotomy (c i) 0 with a | a | a
  · rw [abs_of_neg a] at w; rw [sign_neg a, sign_neg (by linarith [w.2])]
  · rw [a] at l; norm_num at l
  · rw [abs_of_pos a] at w; rw [sign_pos a, sign_pos (by linarith [w.1])]
end w399838.K.w007812
