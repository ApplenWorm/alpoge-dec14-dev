module
public import P.M95130
public import P.M16620

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w196375 (P : ℚ[X]) (e H : ℕ) : Prop :=
  P.natDegree ≤ e ∧ ∀ i, ∃ z : ℤ, |z| ≤ (H : ℤ) ∧ (z : ℚ) = P.coeff i

def w367886 (P : ℚ[X]) (e H : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ H ∧ w196375 (Polynomial.C (m : ℚ) * P) e H

private theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem w196375.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : w196375 P e H) (he : e ≤ e') (hH : H ≤ H') :
    w196375 P e' H' := by
  refine ⟨h.1.trans he, fun i => ?_⟩
  obtain ⟨z, hz, hq⟩ := h.2 i
  exact ⟨z, hz.trans (by exact_mod_cast hH), hq⟩

theorem w367886.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : w367886 P e H) (he : e ≤ e') (hH : H ≤ H') :
    w367886 P e' H' := by
  obtain ⟨m, hm0, w701725, hz⟩ := h
  exact ⟨m, hm0, w701725.trans hH, hz.mono he hH⟩

theorem w196375.w671067 {P : ℚ[X]} {e H : ℕ} (h : w196375 P e H) (hH : 1 ≤ H) : w367886 P e H :=
  ⟨1, one_pos, hH, by simpa using h⟩

theorem w876849 (f : ℤ[X]) {H : ℕ} (h : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    w196375 (f.map (Int.castRingHom ℚ)) f.natDegree H :=
  ⟨natDegree_map_le, fun i => ⟨f.coeff i, h i, by simp⟩⟩

theorem w429269 {F : Type} [Field F] [NumberField F] {δ δ' B : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ δ')
    (h : w643302 F δ B) : w643302 F δ' B := by
  intro y hy0 hy1
  have hy := h y hy0 hy1
  have hn : 0 ≤ w647290 y + B := by
    by_contra hneg
    have : (1 + δ) * (w647290 y + B) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith [w552000 y]
  exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) hn)

theorem w818579 {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (hC : C ≤ C')
    (h : w958199 F f ε C) : w958199 F f ε C' :=
  fun x hx => (h x hx).trans (by linarith)

theorem w800978 {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε ε' C : ℝ} (hε : ε ≤ ε')
    (h : w958199 F f ε C) : w958199 F f ε' C := by
  intro x hx
  exact (mul_le_mul_of_nonneg_right (by linarith) (w552000 x)).trans (h x hx)

theorem w323470 {f : ℚ[X]} (hf : f.Separable) :
    w303577 f ≤ f.natDegree := by
  classical
  have hP0 : f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have w181343 : {z : ℂ | aeval z f = 0} = ↑(f.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  have hcard : {z : ℂ | aeval z f = 0}.ncard = f.natDegree := by
    rw [w181343, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hf.map),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rw [w303577, ← hcard]
  exact Set.ncard_le_ncard (fun z hz => hz.1) (w181343 ▸ Finset.finite_toSet _)

theorem w367886.w712286 {P : ℚ[X]} {e H : ℕ} (h : w367886 P e H) :
    ∃ n : ℕ, 0 < n ∧ n ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x P) ≤ 1 := by
  obtain ⟨m, hm0, w701725, w795580, hcoeff⟩ := h
  refine ⟨m, hm0, w701725, fun F _ _ x v hm hx => ?_⟩
  have hvm : v.valuation F (m : F) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F), v.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hm
  have hint : aeval x (Polynomial.C (m : ℚ) * P) ∈ (v.valuation F).integer := by
    rw [aeval_eq_sum_range]
    refine Subring.sum_mem _ fun i _ => ?_
    obtain ⟨z, -, hz⟩ := hcoeff i
    rw [← hz, algebra_compatible_smul F, map_intCast, smul_eq_mul]
    refine Subring.mul_mem _ ?_ (Subring.pow_mem _ hx _)
    rw [Valuation.mem_integer_iff, ← map_intCast (algebraMap (𝓞 F) F)]
    exact v.valuation_le_one _
  rw [Valuation.mem_integer_iff, map_mul, aeval_C, map_natCast, map_mul, hvm, one_mul] at hint
  exact hint

end w387988
