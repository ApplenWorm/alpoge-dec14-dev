import P.M79426
import P.M37943
import P.M74127

set_option autoImplicit false
noncomputable section
namespace w581521.H.E
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w617739 w364621 v132272 w849500 w383030 v166931 w046834 v163401 v132842 w892296)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w810138.w527224.R (w252309 w242273 w766869)

theorem w365333 (p1 : w810138.w250134.w047994) (h3 : w810138.w250134.w478572) (f2 : w230523.w367924) (w222759 : w878357) : w837616 := by
  rintro D C ζ w882505 m n ⟨ce, w596958⟩
  obtain ⟨c, hC⟩ := w222759 D C
  obtain ⟨e, he⟩ := w252309 m ce (|c| * (C.r 3 + 1))
  refine ⟨e, fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ w463224 hX hY w775528 W hW p hp ⟨q, a, q0, w087246, ha⟩ => ?_⟩
  obtain ⟨⟨hz, hr⟩, φ, f1, w189500⟩ := w775528.w715738 p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, w892296]
  have w573381 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [w810138.w250134.v939105 φ (natCast_mem _ N) (w775528.bas.2 i), w810138.w250134.v009364, w189500]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, w560602⟩ := h3 _ L T w463224.basis _ (w463224.hs i).1
      have w531508 := w766869 φ (w463224.hs i).w564880 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, w573381] at w531508
      have := w810138.w994896.w680485 a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (w560602 _ _ (one_le_pow₀ one_le_two) (w463224.hs i) k)).1) _ w531508
      exact ⟨this.1, this.2.trans (a2 ▸ w242273 w463224 i)⟩
  obtain ⟨k, w456038, w475049, w303567⟩ := w810138.w994896.w429451 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast w463224.pos.ne')
  have w824431 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (w303567 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have w660186 : C.w231743 k x := ⟨hτ, w456038, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ w824431 _) w882505.2, fun c c₁ => by
    have := div_mem (w824431 (I.u false c)) (w824431 (I.u false c₁))
    rwa [hr c, hr c₁, v343061, v343061, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.v489348 k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← v343061, ← hr c, mul_assoc]
    refine ⟨w303567 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have w743629 : ∀ x ∈ w377109 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [w810138.w250134.w273828 _ hx, w810138.w250134.w273828 _ hx]; rfl
    have w747348 := (w463224.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [w743629 _ (w810138.w250134.w113124 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [w743629 _ (w463224.hs _).w564880, w573381] at w747348
    have w583709 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (w747348.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, w570428⟩ := he X Y _ W hX hY hW (by simpa using w475049)
  refine ⟨(w596958 _ k _ w660186 ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨w512593, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (v381367 C).model.w344779 x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (w835386 t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (w570428.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) w512593 (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((v381367 C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)

end w581521.H.E
