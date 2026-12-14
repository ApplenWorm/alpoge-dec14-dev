module
public import P.M44629
public import P.M42832

@[expose] public section

noncomputable section
namespace w387988.w530595.v801307
open Polynomial IntermediateField w387988.w897473 w387988.w530595 w387988.w530595.w093950

namespace w072280

theorem w853986 {L : Type} [Field L] [Algebra ℚ L] (A : ℚ[X][X]) (B : ℚ[X]) (a b : ℚ) :
    (A.map (mapRingHom (algebraMap ℚ L))).evalEval (a : L) (b : L) / (B.map (algebraMap ℚ L)).eval (a : L) =
      algebraMap ℚ L (A.evalEval a b / B.eval a) := by
  rw [← eq_ratCast (algebraMap ℚ L) a, ← eq_ratCast (algebraMap ℚ L) b, w973709, eval_map, eval₂_at_apply,
    map_div₀]

theorem w464067 (w045661 : w910153) {K : Type} [Field K] [Algebra ℚ K] {P : ℚ[X][X]} {x y : K}
    {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic) (hm : w887255 P x y) (h0 : P.evalEval x₀ y₀ = 0)
    (h1 : (derivative P).evalEval x₀ y₀ ≠ 0) (hK : w030724 ℚ K) (hb : w863326 ι x y x₀ y₀)
    (hg : w236986 ℚ K = 1) (j : ℕ) : ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, w240716 ι j f := by
  obtain ⟨V, hV, hf⟩ := w045661 K P x y x₀ y₀ ι hP hm h0 h1 hK hb j
  exact ⟨V, by omega, hf⟩

end w072280

open w072280 in
theorem w976453 (branch : w152914) (w045661 : w910153) (w301892 : w583915)
    (fraction : w172633) (line : w816580) : w072280 := by
  intro K _ _ P x y x₀ y₀ n J T hP hm hg w795580 h0 h1 hT
  obtain ⟨hK, ι, hb⟩ := branch K P x y x₀ y₀ hP hm h0 h1
  rcases w301892 K ι hK (w464067 w045661 hP hm h0 h1 hK hb hg) with
    ⟨s, -, -, hs⟩ | ⟨u, v, c, hu, w573381, w074567, w672386, hc3, hcs, huv⟩
  · have := line K s hK hs
    omega
  have hu3 : w240716 ι 3 u := ⟨by have := hu.1; push_cast at this ⊢; omega, hu.2⟩
  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := fraction K P x y _ n hP hm hK w795580 (w624136 hb hu3)
  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := fraction K P x y _ n hP hm hK w795580 (w624136 hb w573381)
  have hn : 1 ≤ n := hm.natDegree_pos.trans_le w795580.1
  have hN : (n + 2) ^ 3 + (n + 2) ^ 3 + 3 ≤ (n + 2) ^ 4 := by
    have w353514 : 3 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : 3 * (n + 2) ^ 3 ≤ (n + 2) ^ 4 := by
      rw [show (n + 2) ^ 4 = (n + 2) * (n + 2) ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  set B := B₁ * B₂ * (X - C x₀) ^ 3 with w332491
  set A := A₁ * C B₂ with w948971
  set A' := A₂ * C B₁ with w518302
  have hfA : w868847 (fun _ => True) P.natDegree ((n + 2) ^ 4) A B :=
    w927491 hA₁ hA₂.2.2.1 hA₂.2.2.2.1 hN
  have w619321 : w868847 (fun _ => True) P.natDegree ((n + 2) ^ 4) A' B := by
    have h := w927491 (x₀ := x₀) hA₂ hA₁.2.2.1 hA₁.2.2.2.1 hN
    rwa [mul_comm B₂ B₁] at h
  have hB0 : B ≠ 0 := hfA.2.2.1
  have hAx : aevalAeval x y A = aevalAeval x y (C B) * u := by
    rw [w948971, map_mul, ← hB₁, aevalAeval_C, aevalAeval_C, w332491]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have w769954 : aevalAeval x y A' = aevalAeval x y (C B) * v := by
    rw [w518302, map_mul, ← hB₂, aevalAeval_C, aevalAeval_C, w332491]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have w491196 : ∀ r : ℚ, (aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K).toRingHom (C (C r)) = algebraMap ℚ K r := fun r => by
    simp
  have hQ : aevalAeval x y (w630483 A A' B c) = 0 := by
    have h := w893165 _ w491196 hc3 hAx w769954
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, huv, sub_self, mul_zero]
  have w157548 := w332404 hP hm hQ
  obtain ⟨e, he, w728137⟩ := w574149 w672386 hc3 hcs
  set f := algebraMap ℚ (AlgebraicClosure ℚ)
  let E : Finset ℚ := (T.image Prod.fst).filter (fun r => B.eval r = 0)
  refine ⟨A.map (mapRingHom f), A'.map (mapRingHom f), B.map f, e, E, w798119 hfA, w798119 w619321, ?_,
    he, fun _ => trivial, ?_, ?_⟩
  · intro c' h
    have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hB0
    have hc' : c' = f ((A.coeff 0).coeff B.natDegree / B.leadingCoeff) := by
      have h' := congrArg (fun p : (AlgebraicClosure ℚ)[X][X] => (p.coeff 0).coeff B.natDegree) h
      simp only [coeff_map, coe_mapRingHom, coeff_C_zero, coeff_C_mul] at h'
      rw [map_div₀, h', ← leadingCoeff, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hlc)]
    set q := (A.coeff 0).coeff B.natDegree / B.leadingCoeff
    have w665042 : A = C (C q * B) := by
      apply Polynomial.map_injective (mapRingHom f) (Polynomial.map_injective f f.injective)
      rw [h, hc']
      simp [Polynomial.map_mul]
    have w434634 : aeval x B ≠ 0 := fun h0 => hm.transcendental ⟨B, hB0, h0⟩
    have hu' : u = algebraMap ℚ K q := by
      have h' := hAx
      rw [w665042, aevalAeval_C, aevalAeval_C, map_mul, aeval_C, mul_comm] at h'
      exact (mul_left_cancel₀ w434634 h').symm
    have hC : algebraMap ℚ (LaurentSeries ℚ) q = HahnSeries.C q :=
      DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries ℚ)) (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) q
    rw [hu', AlgHom.commutes, hC, HahnSeries.order_C] at w074567
    omega
  · calc E.card ≤ B.roots.toFinset.card := Finset.card_le_card fun r hr => by
          have hr' := (Finset.mem_filter.1 hr).2
          simpa [Multiset.mem_toFinset, mem_roots hB0] using hr'
      _ ≤ B.roots.card := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := card_roots' B
      _ ≤ (n + 2) ^ 4 := hfA.2.2.2.1
  · intro z hz w332046
    have w552476 : B.eval z.1 ≠ 0 := fun h => w332046 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨?_, ?_⟩
    · rw [← eq_ratCast f, eval_map, eval₂_at_apply]
      exact (map_ne_zero f).2 w552476
    · rw [w853986, w853986, ← w728137, eval_map, eval₂_at_apply, ← map_pow]
      congr 1
      have w000881 : ∀ r : ℚ, evalEvalRingHom z.1 z.2 (C (C r)) = algebraMap ℚ ℚ r := fun r => by simp
      have hCB : evalEvalRingHom z.1 z.2 (C B) = B.eval z.1 := by simp
      have w057364 : ∀ D : ℚ[X][X], evalEvalRingHom z.1 z.2 D =
          evalEvalRingHom z.1 z.2 (C B) * (D.evalEval z.1 z.2 / B.eval z.1) := fun D => by
        rw [hCB, coe_evalEvalRingHom, mul_div_cancel₀ _ w552476]
      have h := w893165 _ w000881 hc3 (w057364 A) (w057364 A')
      rw [← modByMonic_add_div (w630483 A A' B c) P, w157548, zero_add, map_mul, coe_evalEvalRingHom,
        (hT z hz).2.2, zero_mul, evalEval_C] at h
      have h3 := (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 3 w552476)
      rw [sub_eq_zero] at h3
      rw [h3, coe_aeval_eq_eval]

end w387988.w530595.v801307
