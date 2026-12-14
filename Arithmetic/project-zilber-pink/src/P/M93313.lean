import P.M35156
import P.M28702
import P.M04418
import P.M43507
import P.M76950
import P.M58029
import P.M98241

set_option autoImplicit false
noncomputable section
namespace w175273.w574571
open Filter MvPolynomial Height w581521 w581521.Z.v080436 w581521.Z.w117227
open w810138 (w478944)
open w810138.F (v343061)
open w228282.w642562 (w870640 w022064 ht w337852 v019152 w175206 w958780 w606481 w552000)
open w228282.w642562.w231710 (w877789 w307508 w422056 w100778)
variable {κ : Type} [Fintype κ]

section
variable {k : w870640} [NumberField k] (x y : k)
theorem v597811 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem w296455 : w877789 (x * y) ≤ w877789 x + w877789 y := (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) v597811.le).trans_eq (add_div _ _ _)
theorem w510839 : w877789 (x / y) ≤ w877789 x + w877789 y := by
  rw [div_eq_mul_inv]
  exact (w296455 _ _).trans_eq (by simp only [w877789, logHeight₁_inv])
theorem w382738 : w877789 (x + y) ≤ Real.log 2 + w877789 x + w877789 y := (div_le_div_of_nonneg_right (logHeight₁_add_le x y) v597811.le).trans_eq (by
  rw [NumberField.totalWeight_eq_finrank, add_div, add_div, mul_div_cancel_left₀ _ v597811.ne']; rfl)
end
theorem w612622 (h0 : v019152) (P : MvPolynomial κ ℚ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : w870640) [NumberField k] (w : κ → k),
    w877789 (aeval w P) ≤ c * (ht w + 1) := by
  have l := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C q =>
    haveI : NumberField (⊥ : w870640) := {}
    refine ⟨w877789 (q : (⊥ : w870640)), w307508 _, fun k _ w => (w422056 h0 (by simp)).trans_le (le_mul_of_one_le_right (w307508 _) ?_)⟩
    linarith [w552000 w]
  | add p q hp hq =>
    obtain ⟨⟨c, c0, hp⟩, c', c1, hq⟩ := And.intro hp hq
    refine ⟨Real.log 2 + c + c', by linarith, fun k _ w => ?_⟩
    rw [map_add]
    nlinarith [w382738 (aeval w p) (aeval w q), hp k w, hq k w, w552000 w]
  | mul_X p i hp =>
    obtain ⟨c, c0, hp⟩ := hp
    refine ⟨c + 1, by linarith, fun k _ w => ?_⟩
    rw [map_mul, aeval_X]
    linarith [w296455 (aeval w p) (w i), hp k w, w100778 w i]
theorem w138556 (h0 : v019152) (A : ℕ → MvPolynomial κ ℚ) (n : ℕ) : ∃ c : ℝ, ∀ (k : w870640) [NumberField k] (w : κ → k) (x : k),
    aeval w (A n) ≠ 0 → ∑ i ∈ Finset.range (n + 1), aeval w (A i) * x ^ i = 0 → w877789 x ≤ c * (ht w + 1) := by
  choose c c0 hc using fun i => w612622 h0 (A i)
  cases n with
  | zero => exact ⟨0, fun k _ w x a b => (a (by simpa using b)).elim⟩
  | succ n =>
    refine ⟨n * Real.log 2 + ∑ i ∈ Finset.range (n + 1), (c i + c (n + 1)), fun k _ w x a b => ?_⟩
    have := div_le_div_of_nonneg_right (w228282.w642562.K.w525377 (x := x) (n := n) (c := fun i => aeval w (A i) / aeval w (A (n + 1))) (by
      rw [Finset.sum_range_succ] at b
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left b, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (v597811 (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ v597811.ne', Finset.sum_div] at this
    rw [add_mul, Finset.sum_mul]
    exact this.trans (add_le_add (le_mul_of_one_le_right (mul_nonneg n.cast_nonneg (Real.log_nonneg one_le_two))
      (by linarith [w552000 w])) (Finset.sum_le_sum fun i _ => (w510839 _ _).trans
        ((add_le_add (hc i k w) (hc _ k w)).trans_eq (add_mul _ _ _).symm)))

theorem w483594 (G : w228282.w486896) (k : w870640) [NumberField k] {t : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → σ t = t) : t ∈ k := by
  have al : ∀ a ∈ k, IsAlgebraic ℚ a := fun a m => IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : k))
  have a1 : IsAlgebraic k t := (G.f.w948529 k.toSubfield (w810138.w557246.w089290 _ al)).2.1 t
    ((Set.countable_singleton t).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have a2 : ∀ _ : Unit, IsAlgebraic ℚ t := fun _ => a1.restrictScalars ℚ
  have := w228282.w642562.w842983 k a2
  have a3 := w228282.w642562.w518627 (w810138.w557246.w329596 G.f.w464591) k a2 (c := 1) ((Set.ncard_le_ncard (t := {fun _ => t})
    (by rintro _ ⟨σ, s, e⟩; exact e.trans (funext fun _ => h σ s))).trans_eq (Set.ncard_singleton _))
  exact (IntermediateField.eq_of_le_of_finrank_le le_sup_left (a3.trans_eq (one_mul _))).ge (w228282.w642562.w471619 k _ ())

variable {D : w063846} (C : D.v410370) {M : ℕ} (M0 : 0 < M) (w654583 : 3 ∣ M)
include w654583 in
theorem w912113 : D.w499190 M ≤ D.w499190 3 := fun _ g => w784756 g fun i j => (Int.natCast_dvd_natCast.2 w654583).trans (w751940 g i j)
include M0 w654583
theorem v105279 {σ : ℂ ≃+* ℂ} (w209388 : σ (C.ζ 3) = C.ζ 3) (w966821 : σ (C.ζ M) = C.ζ M) {y y' : w295602 D.n ℝ} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (e : w022064 (C.θ M y') = fun i => σ (w022064 (C.θ M y) i)) : w022064 (C.θ 3 y') = fun i => σ (w022064 (C.θ 3 y) i) := by
  obtain ⟨x, u, a, b⟩ := (C.ex M σ M0 w654583 w966821).1 y m
  have c := (C.ex M σ M0 w654583 w966821).2 _ _ _ a b
  have B := (C.base M M0 w654583).1
  obtain ⟨γ, g, rfl⟩ := (B.sep x c.2.1 y' m').1 (w958780 (B.model.ne x c.2.1) (e.trans (w606481 c).symm))
  rw [w175206 (w031811 (w462446 C) (w912113 w654583 g) c.2.1), w606481 ((C.ex 3 σ three_pos dvd_rfl w209388).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1)]

theorem w243211 (a : w481439) (b : w037870) (w499190 : Z.w681056) : ∃ c : ℝ, ∀ y (k : w870640) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k) ξ,
    (∀ i, (η i : ℂ) = w022064 (C.θ M y) i) → w830832 C y k ξ → ht η ≤ c * (ht ξ + 1) := by
  classical
  by_contra h
  simp only [not_exists, not_forall] at h
  choose y k w086941 η ξ hη hξ h using fun m : ℕ => h m
  have B := (C.base M M0 w654583).1
  have m := fun m => (hξ m).1.1
  obtain ⟨⟨c₀, c₁, T⟩, n⟩ := Ultrafilter.eventually_exists_iff.1 (show ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      ∃ p : _ × _ × _, C.θ M (y j) p.1 ≠ 0 ∧ C.θ 3 (y j) p.2.1 ≠ 0 ∧ p.2.2 ∈ C.𝒯 M ∧ ∏ i ∈ p.2.2, C.θ M (y j) i ≠ 0 from
    .of_forall fun j =>
      let ⟨c₀, u⟩ := Function.ne_iff.1 (B.model.ne _ (m j))
      let ⟨c₁, v⟩ := Function.ne_iff.1 ((w462446 C).model.ne _ (m j))
      let ⟨T, w⟩ := B.model.w344779 _ (m j)
      ⟨(c₀, c₁, T), u, v, w⟩)
  obtain ⟨s, Q, hQ⟩ := w810138.v028199.w553333 {P : MvPolynomial (Fin (C.r M) ⊕ Fin (C.r 3)) ℂ | ∀ e, (∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧
    e ∘ .inl = v343061 (C.θ M) c₀ x ∧ e ∘ .inr = v343061 (C.θ 3) c₁ (H.v481252 D 1 x)) → eval e P = 0}
  obtain ⟨z, l⟩ := (a.k.w377134 _ (Subfield.closure (Set.range fun p : _ × _ => (Q p.1).coeff p.2)) (hyperfilter ℕ)
    (fun j => Sum.elim (v343061 (C.θ M) c₀ (y j)) (v343061 (C.θ 3) c₁ (y j))) (Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.countable_range _).le_aleph0 le_rfl)))).1
  have zc := (hQ z).1 fun i => (l _ fun d => Subfield.subset_closure ⟨(i, d), rfl⟩).2 (n.mono fun j u =>
    (hQ _).2 (fun P v => v _ ⟨_, m j, u.1, rfl, by rw [w129485]; rfl⟩) i)
  obtain ⟨p, p1, p2, w042049⟩ := w530983 B (c₀ := c₀) (w065886.map zc .inl fun e ⟨x, u1, w780697, w991243, _⟩ => ⟨x, u1, w780697, w991243⟩)
    ⟨T, n.exists.elim fun _ u => u.2.2.1, (w924825 l T .inl).2 (n.mono fun j u => Finset.prod_ne_zero_iff.2 fun i hi =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 u.2.2.2 i hi) u.1)⟩
  have w182631 := w638825 b.cone (b.w589918 D).choose w597340 (fun γ g => ⟨γ, w912113 w654583 g, by rw [one_mul, mul_one]⟩) C M0 w654583 zc p1 p2 w042049
  rw [w129485] at w182631
  have w682313 : C.θ 3 p c₁ ≠ 0 := fun e => by
    simpa [v343061, e] using (congrFun w182631 c₁).symm.trans ((w428646 l (.inr c₁)).2 (n.mono fun j u => div_self u.2.1))
  choose c hc using fun j => show ∃ c : ℝ, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), w877789 (η i (j, c₀)) ≤ c * (ht (ξ i) + 1) by
    obtain ⟨P, P0, e⟩ := (w499190 D C M 0 Fin.elim0 c₀ ⟨M0, ⟨1, by simpa using w654583, fun i => i.elim0⟩, fun i => i.elim0⟩ p p1 p2).2
      c₁ (.inl j) w682313
    choose A hA using fun i => (Algebra.adjoin_range_eq_range_aeval ℚ _).le (P.coeff i).2
    replace hA : ∀ i, aeval (z ∘ .inr) (A i) = P.coeff i := fun i => (congrArg (aeval · _) w182631).trans (hA i)
    have l' := fun R : MvPolynomial _ ℚ => w436465.1 l (map (algebraMap ℚ _) R)
    simp only [aeval_map_algebraMap] at l'
    obtain ⟨c, hc⟩ := w138556 a.h0 (fun i => rename (·, c₁) (A i)) P.natDegree
    have ev : ∀ i t, ((aeval (ξ i) (rename (·, c₁) (A t)) : k i) : ℂ) = aeval (v343061 (C.θ 3) c₁ (y i)) (A t) := fun i t => by
      rw [aeval_rename]
      exact (comp_aeval_apply _ (k i).val _).trans (congrArg (aeval · _) (funext fun u => (hξ i).2 _))
    refine ⟨c, ?_⟩
    filter_upwards [Ultrafilter.eventually_not.2 (mt (l' (rename .inr (A P.natDegree))).2 (by
      rw [aeval_rename, hA]; exact fun u => P0 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext u)))),
      (l' (∑ t ∈ Finset.range (P.natDegree + 1), rename .inr (A t) * X (.inl j) ^ t)).1 (by
        simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, hA]
        rw [Polynomial.aeval_eq_sum_range] at e
        exact (congrFun w042049 j).symm.subst (motive := fun u => ∑ t ∈ _, (P.coeff t : ℂ) * u ^ t = 0) e)] with i u v
    refine hc _ _ _ (fun w => u ?_) (Subtype.ext ?_)
    · rw [aeval_rename, Sum.elim_comp_inr, ← ev, w]
      rfl
    · simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_comp_inr, ← ev, Sum.elim_inl,
        show v343061 (C.θ M) c₀ (y i) j = w022064 (C.θ M (y i)) (j, c₀) from rfl] at v
      push_cast
      simpa only [hη, aeval_rename] using v
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ e : Fin (C.r M) × Fin (C.r M), (c e.1 + c e.2))
  obtain ⟨i, u, v, w⟩ := ((eventually_all.2 hc).and (n.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop N)))).exists
  refine h i (le_trans ?_ (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.2 w)) (by linarith [w552000 (ξ i)])))
  rw [w228282.w642562.w231710.w711638, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [show η i e = η i (e.1, c₀) / η i (e.2, c₀) from Subtype.ext (by
    push_cast; rw [hη, hη, hη]; exact (div_div_div_cancel_right₀ v.1 _ _).symm), add_mul]
  exact (w510839 _ _).trans (add_le_add (u _) (u _))

omit M0 w654583 in
theorem w038708 (a : w481439) (b : w037870) (w499190 : Z.w681056) (w187008 : Z.w098449) : w235611 := fun D C M M0 w654583 => by
  obtain ⟨c, hc⟩ := w243211 C M0 w654583 a b w499190
  obtain ⟨N, w314287, hN⟩ := w187008 D C M M0 w654583
  haveI : NumberField (⊥ : w870640) := {}
  have := w228282.w642562.w842983 ⊥ (η := ![C.ζ 3, C.ζ M]) (Fin.forall_fin_two.2 ⟨(C.base 3 three_pos dvd_rfl).2, (C.base M M0 w654583).2⟩)
  obtain ⟨N', w966260, w402393⟩ := w228282.w642562.v930162.w402393 (⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ![C.ζ 3, C.ζ M]))
  refine ⟨c, N * N', Nat.mul_pos w314287 w966260, fun y m k _ η w209388 w966821 hη => ⟨?_, fun y' m' O v ⟨σ, s, e⟩ => ⟨⟨σ, s, v105279 C M0 w654583
    (w402393 O σ (w167232 O (dvd_mul_left _ _) v) s _ (w228282.w642562.w471619 _ _ 0))
    (w402393 O σ (w167232 O (dvd_mul_left _ _) v) s _ (w228282.w642562.w471619 _ _ 1)) m m' e⟩, ?_⟩⟩⟩
  · have u : ∀ i, w022064 (C.θ 3 y) i ∈ k := fun i => w483594 a.G k fun σ s => (congrFun (v105279 C M0 w654583 (s _ w209388) (s _ w966821) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    have w : w830832 C y k fun i => ⟨_, u i⟩ := ⟨⟨m, inferInstance, w209388, fun i j => u (i, j)⟩, fun _ => rfl⟩
    exact ⟨_, w, hc y k η _ hη w⟩
  rintro nb ⟨γ, g, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := w372730 O ((C.base M M0 w654583).1.model.ne x m)
  refine ⟨γ, hN x m γ g O t (w167232 O (dvd_mul_right _ _) v) nb t1 (fun u => ?_) fun i => ⟨t2 i, ?_⟩, x, rfl, rfl⟩
  · simpa [w022064, u, t1] using congrFun e (t, t)
  · rw [show v343061 (C.θ M) t (v089970 γ x) i = _ from congrFun e (i, t)]
    exact s _ (hη (i, t) ▸ IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)

end w175273.w574571
