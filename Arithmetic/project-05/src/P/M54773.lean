module

public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial

namespace w386212

def w778835 (c : ℚ) : ℚ[X] →+* ℚ[X] := (aeval (C c * X ^ 3)).toRingHom

theorem w808797 (c : ℚ) (q : ℚ[X]) (R : w260135) :
    (R.map (w778835 c)).eval q = aevalAeval (C c * X ^ 3) q R := by
  induction R using Polynomial.induction_on with
  | C r => rw [Polynomial.map_C, eval_C, aevalAeval_C]; rfl
  | add p r hp hr => simp only [Polynomial.map_add, eval_add, map_add, hp, hr]
  | monomial n r hr =>
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul, eval_pow, eval_X, map_mul, map_pow,
      aevalAeval_Y, Polynomial.map_C, eval_C, aevalAeval_C]
    rfl

theorem w287895 (c s : ℚ) (r : ℚ[X]) : (w778835 c r).eval s = r.eval (c * s ^ 3) := by
  change eval s (aeval (C c * X ^ 3) r) = _
  rw [← comp_eq_aeval]
  simp

theorem w210445 (c s θ : ℚ) (R : w260135) :
    (R.map (w778835 c)).evalEval s θ = R.evalEval (c * s ^ 3) θ := by
  induction R using Polynomial.induction_on with
  | C r => rw [Polynomial.map_C, evalEval_C, evalEval_C, w287895]
  | add p r hp hr => simp only [Polynomial.map_add, evalEval_add, hp, hr]
  | monomial n r hr =>
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, evalEval_mul, evalEval_mul, evalEval_pow,
      evalEval_pow, evalEval_X, evalEval_X, Polynomial.map_C, evalEval_C, evalEval_C, w287895]

theorem w435120 (x y : ℚ) (G : w260135) : G.evalEval x y = (G.map (evalRingHom x)).eval y := by
  induction G using Polynomial.induction_on with
  | C r => simp [evalEval_C]
  | add p r hp hr => simp [Polynomial.map_add, hp, hr]
  | monomial n r _ => simp [evalEval_C]

theorem w845008 {G : w260135} (hG : G ≠ 0) : {z : ℚ × ℚ | ev G z ≠ 0}.Infinite := by
  obtain ⟨x, hx⟩ : ∃ x : ℚ, G.leadingCoeff.eval x ≠ 0 := by
    by_contra! h
    exact leadingCoeff_ne_zero.mpr hG (Polynomial.funext fun x => by simpa using h x)
  have hP : G.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply hx
    simpa [coeff_map] using congrArg (coeff · G.natDegree) h0
  refine ((finite_setOfPred_isRoot hP).infinite_compl.image
    (f := Prod.mk x) fun y _ y' _ h => (Prod.mk.inj h).2).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  simpa [ev, w435120] using hy

theorem w180948 {f G : w260135} (hG : G ≠ 0) (hf : Function.Injective (ev f))
    (h : (ev f '' {z | ev G z = 0})ᶜ.Finite) : False := by
  refine ((w845008 hG).image hf.injOn).mono ?_ h
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  exact hz (hf hwz ▸ hw)

theorem w188078 {H : w260135} (hH : H ≠ 0) {z : ℚ × ℚ} (hz : ev H z = 0) :
    ∃ G ∈ (UniqueFactorizationMonoid.factors H).toFinset, ev G z = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hH
  rw [← hu, ev, evalEval_mul, evalEval_multiset_prod, mul_eq_zero, Multiset.prod_eq_zero_iff] at hz
  rcases hz with hz | hz
  · obtain ⟨G, hG, w137131⟩ := Multiset.mem_map.mp hz
    exact ⟨G, Multiset.mem_toFinset.mpr hG, w137131⟩
  · exact absurd hz (u.isUnit.map (evalEvalRingHom z.1 z.2)).ne_zero

theorem w328237 {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) {r : ℚ}
    (h : (p : ℚ) = p' * r ^ 3) : p = p' := by
  by_contra w713276
  have : Fact p.Prime := ⟨hp⟩
  have : Fact p'.Prime := ⟨hp'⟩
  have hr : r ≠ 0 := by
    rintro rfl
    simp [hp.ne_zero] at h
  have h' := congrArg (padicValRat p) h
  rw [padicValRat.self hp.one_lt,
    padicValRat.mul (by exact_mod_cast hp'.ne_zero) (pow_ne_zero 3 hr), padicValRat.pow,
    padicValRat.of_nat, padicValNat_primes w713276] at h'
  omega

end w386212

open w386212 in
theorem w916766 : w386212 := by
  intro w051453 w830589 w041943 f H a b hab hH w866755 hbij
  classical
  set S := (UniqueFactorizationMonoid.factors H).toFinset
  have hirr : ∀ G ∈ S, Irreducible G := fun G hG =>
    UniqueFactorizationMonoid.irreducible_of_factor G (Multiset.mem_toFinset.mp hG)
  set T := S.filter fun G => ¬ (ev f '' {z | ev G z = 0}).Finite with w954161
  have hT : ∀ G ∈ T, ∃ R : w260135, R.Monic ∧ Irreducible R ∧ 2 ≤ R.natDegree ∧
      {z | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0}.Finite := by
    intro G hG
    rw [Finset.mem_filter] at hG
    rcases w830589 f G a b (hirr G hG.1) hab with h | h | h
    · exact absurd h hG.2
    · exact (w180948 (hirr G hG.1).ne_zero hbij.1 h).elim
    · exact h
  choose! R w907243 w384496 w528665 w897961 using hT
  obtain ⟨p, hp, w718960⟩ : ∃ p : ℕ, p.Prime ∧
      ∀ G ∈ T, ∀ q : ℚ[X], aevalAeval (C (p : ℚ) * X ^ 3) q (R G) ≠ 0 := by
    have hfin : {p : ℕ | p.Prime ∧
        ∃ G ∈ T, ∃ q : ℚ[X], aevalAeval (C (p : ℚ) * X ^ 3) q (R G) = 0}.Finite := by
      refine (T.finite_toSet.biUnion fun G hG => (Set.Subsingleton.finite ?_ :
        {p : ℕ | p.Prime ∧ ∃ q : ℚ[X], aevalAeval (C (p : ℚ) * X ^ 3) q (R G) = 0}.Finite)).subset
        ?_
      · rintro p ⟨hp, q, hq⟩ p' ⟨hp', q', hq'⟩
        obtain ⟨r, hr⟩ := w041943 (R G) p p' q q' (w907243 G hG) (w384496 G hG) (w528665 G hG)
          (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp'.ne_zero) hq hq'
        exact w328237 hp hp' hr
      · rintro p ⟨hp, G, hG, q, hq⟩
        exact Set.mem_biUnion (Finset.mem_coe.mpr hG) ⟨hp, q, hq⟩
    obtain ⟨p, hp, hpn⟩ := (Nat.infinite_setOfPred_prime.sdiff hfin).nonempty
    exact ⟨p, hp, fun G hG q hq => hpn ⟨hp, G, hG, q, hq⟩⟩
  set c : ℚ := (p : ℚ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set R' := ∏ G ∈ T, (R G).map (w778835 c) with w670018
  have w189581 : R'.Monic := monic_prod_of_monic _ _ fun G hG => (w907243 G hG).map _
  have w954308 : ∀ q : ℚ[X], R'.eval q ≠ 0 := by
    intro q
    rw [w670018, eval_prod, Finset.prod_ne_zero_iff]
    intro G hG
    rw [w808797]
    exact w718960 G hG q
  have w313712 : {s : ℚ | c * s ^ 3 = 1}.Finite := by
    refine Set.Subsingleton.finite fun s hs s' hs' => (Odd.pow_injective ⟨1, rfl⟩ ?_ : s = s')
    exact mul_left_cancel₀ hc (hs.trans hs'.symm)
  set A := {s : ℚ | ∀ θ, R'.evalEval s θ ≠ 0} \ {s | c * s ^ 3 = 1}
  have hA : A.Infinite := (w051453 R' w189581 w954308).sdiff w313712
  let e := Equiv.ofBijective _ hbij
  let t : ℚ → ℚ := fun s => (a - b * (c * s ^ 3)) / (1 - c * s ^ 3)
  let Φ : ℚ → ℚ × ℚ := fun s => e.symm (t s)
  have hΦ : ∀ s, ev f (Φ s) = t s := fun s => e.apply_symm_apply _
  have hden : ∀ s ∈ A, 1 - c * s ^ 3 ≠ 0 := fun s hs => sub_ne_zero.mpr (Ne.symm hs.2)
  have ht : Set.InjOn t A := by
    intro s hs s' hs' h
    simp only [t] at h
    rw [div_eq_div_iff (hden s hs) (hden s' hs')] at h
    have h3 : (a - b) * (c * s ^ 3 - c * s' ^ 3) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h3 with h3 | h3
    · exact absurd (sub_eq_zero.mp h3) hab
    · exact Odd.pow_injective ⟨1, rfl⟩ (mul_left_cancel₀ hc (sub_eq_zero.mp h3))
  have w734572 : Set.InjOn Φ A := fun s hs s' hs' h => ht hs hs' (by rw [← hΦ, ← hΦ, h])
  have hrel : ∀ s ∈ A, c * s ^ 3 * (ev f (Φ s) - b) = ev f (Φ s) - a := by
    intro s hs
    have := hden s hs
    rw [hΦ]
    simp only [t]
    field_simp
    ring
  have w502249 : ∀ s ∈ A, (ev f (Φ s) - a) / (ev f (Φ s) - b) = c * s ^ 3 := by
    intro s hs
    have hb : ev f (Φ s) - b ≠ 0 := by
      intro h0
      have := hrel s hs
      rw [h0, mul_zero] at this
      exact hab (by linarith [sub_eq_zero.mp h0])
    rw [div_eq_iff hb, hrel s hs]
  set F := {z : ℚ × ℚ | ev H z ≠ 0 ∧ ∃ s : ℚ, c * s ^ 3 * (ev f z - b) = ev f z - a}
  have hF : (A ∩ Φ ⁻¹' F).Finite :=
    Set.Finite.of_finite_image ((w866755 c hc).subset (Set.image_subset_iff.mpr fun _ h => h.2))
      (w734572.mono Set.inter_subset_left)
  obtain ⟨G, w707638, hG⟩ : ∃ G ∈ S, {s | s ∈ A \ Φ ⁻¹' F ∧ ev G (Φ s) = 0}.Infinite := by
    by_contra hcon
    simp only [not_exists, not_and, Set.not_infinite] at hcon
    refine hA ((hF.union (S.finite_toSet.biUnion hcon)).subset ?_)
    intro s hs
    by_cases hsF : Φ s ∈ F
    · exact Or.inl ⟨hs, hsF⟩
    · have w152520 : ev H (Φ s) = 0 := by
        by_contra h0
        exact hsF ⟨h0, s, hrel s hs⟩
      obtain ⟨G, hG, w137131⟩ := w188078 hH w152520
      exact Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hG) ⟨⟨hs, hsF⟩, w137131⟩)
  have hsub : {s | s ∈ A \ Φ ⁻¹' F ∧ ev G (Φ s) = 0} ⊆ A := fun s hs => hs.1.1
  by_cases w232560 : G ∈ T
  ·
    refine hG (Set.Finite.of_finite_image ((w897961 G w232560).subset ?_) (w734572.mono hsub))
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hs.2, fun θ => ?_⟩
    rw [w502249 s hs.1.1, ← w210445]
    have := hs.1.1.1 θ
    rw [w670018, evalEval_prod, Finset.prod_ne_zero_iff] at this
    exact this G w232560
  ·
    rw [w954161, Finset.mem_filter, not_and, not_not] at w232560
    refine hG (Set.Finite.of_finite_image ((w232560 w707638).subset ?_) (ht.mono hsub))
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨Φ s, hs.2, hΦ s⟩

end w439130.v648205.w308999
