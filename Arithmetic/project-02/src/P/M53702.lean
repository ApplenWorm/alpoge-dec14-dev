import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206


namespace w700651
section w820043
variable {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)

def w807671 (c : K) (hc : w096939 j c) : w801563 j := ⟨j c, Algebra.subset_adjoin ⟨c, hc, rfl⟩⟩

lemma w070414 {a b : K} (ha : w096939 j a) (hb : w096939 j b) : w096939 j (a + b) :=
  fun P h1 h2 => add_mem (ha P h1 h2) (hb P h1 h2)

lemma w972215 {a b : K} (ha : w096939 j a) (hb : w096939 j b) : w096939 j (a * b) :=
  fun P h1 h2 => mul_mem (ha P h1 h2) (hb P h1 h2)

lemma w130500 (a : k) : w096939 j (algebraMap k K a) := fun _ h1 _ => h1 a

lemma w521853 : w096939 j 1 := by simpa using w130500 j (1 : k)

lemma w617807 {a : K} (ha : w096939 j a) : w096939 j (-a) := fun P h1 h2 => neg_mem (ha P h1 h2)

lemma w882310 {a b : K} (ha : w096939 j a) (hb : w096939 j b) :
    w807671 j (a * b) (w972215 j ha hb) = w807671 j a ha * w807671 j b hb := Subtype.ext (map_mul j a b)

lemma w508151 {a b : K} (ha : w096939 j a) (hb : w096939 j b) :
    w807671 j (a + b) (w070414 j ha hb) = w807671 j a ha + w807671 j b hb := Subtype.ext (map_add j a b)

lemma w764435 (a : k) : w807671 j (algebraMap k K a) (w130500 j a) = algebraMap k (w801563 j)
    a :=
  Subtype.ext (j.commutes a)

lemma w855040 {a b : K} (h : a = b) (ha : w096939 j a) (hb : w096939 j b) : w807671 j a ha = w807671 j b hb
    := by
  subst h; rfl

def Val (χ : w801563 j →+* ℂ) (f : K) (w : ℂ) : Prop :=
  ∃ (c : K) (hc : w096939 j c) (hcf : w096939 j (c * f)), χ (w807671 j c hc) ≠ 0 ∧
    χ (w807671 j (c * f) hcf) = w * χ (w807671 j c hc)

variable {j} {χ : w801563 j →+* ℂ} {σ : k →+* ℂ}

lemma Val.v633342 {f : K} {w w' : ℂ} (h : Val j χ f w) (h' : Val j χ f w') : w = w' := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := h
  obtain ⟨c', hc', w896288, w697155, hw'⟩ := h'
  have e1 := w882310 j hcf hc'
  have e2 := w882310 j w896288 hc
  have w694113 : w807671 j (c * f * c') (w972215 j hcf hc') = w807671 j (c' * f * c) (w972215 j w896288 hc) :=
    w855040 j (by ring) _ _
  rw [e1, e2] at w694113
  have w033666 := congrArg χ w694113
  rw [map_mul, map_mul, hw, hw'] at w033666
  have : (w - w') * (χ (w807671 j c hc) * χ (w807671 j c' hc')) = 0 := by linear_combination w033666
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hc0 w697155)

lemma Val.w606910 {f : K} (hf : w096939 j f) : Val j χ f (χ (w807671 j f hf)) := by
  refine ⟨1, w521853 j, by simpa using hf, ?_, ?_⟩
  · rw [w855040 j (map_one (algebraMap k K)).symm (w521853 j) (w130500 j 1), w764435];
      simp
  · rw [w855040 j (map_one (algebraMap k K)).symm (w521853 j) (w130500 j 1), w764435]
    simp only [map_one, mul_one]; exact congrArg χ (w855040 j (one_mul f) _ _)

lemma Val.add {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f + g) (w + v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, w697155, w573381⟩ := hg
  have h1 : w096939 j (c * c' * (f + g)) := by
    convert w070414 j (w972215 j hcf hc') (w972215 j hcg hc) using 1; ring
  refine ⟨c * c', w972215 j hc hc', h1,
    by rw [w882310 j hc hc', map_mul]; exact mul_ne_zero hc0 w697155, ?_⟩
  rw [w855040 j (show c * c' * (f + g) = c * f * c' + c' * g * c by ring) h1
    (w070414 j (w972215 j hcf hc') (w972215 j hcg hc)), w508151 j (w972215 j hcf hc')
        (w972215 j hcg hc),
    w882310 j hcf hc', w882310 j hcg hc, w882310 j hc hc']
  simp only [map_add, map_mul, hw, w573381]; ring

lemma Val.mul {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f * g) (w * v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, w697155, w573381⟩ := hg
  have h1 : w096939 j (c * c' * (f * g)) := by
    convert w972215 j hcf hcg using 1; ring
  refine ⟨c * c', w972215 j hc hc', h1,
    by rw [w882310 j hc hc', map_mul]; exact mul_ne_zero hc0 w697155, ?_⟩
  rw [w855040 j (show c * c' * (f * g) = c * f * (c' * g) by ring) h1 (w972215 j hcf hcg),
      w882310 j hcf hcg,
    w882310 j hc hc']
  simp only [map_mul, hw, w573381]; ring

lemma Val.const (hχ : χ.comp (algebraMap k (w801563 j)) = σ) (a : k) :
    Val j χ (algebraMap k K a) (σ a) := by
  have := Val.w606910 (χ := χ) (w130500 j a)
  rwa [w764435, ← RingHom.comp_apply, hχ] at this

end w820043
end w700651

namespace w700651
section w223590
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {χ : w801563 j →+* ℂ} {σ : k →+* ℂ}

lemma Val.v122109 (hχ : χ.comp (algebraMap k (w801563 j)) = σ) : Val j χ 1 1 := by
  simpa using Val.const hχ 1

lemma Val.v665726 (hχ : χ.comp (algebraMap k (w801563 j)) = σ) : Val j χ 0 0 := by
  simpa using Val.const hχ 0

lemma Val.v480196 (hχ : χ.comp (algebraMap k (w801563 j)) = σ) {f : K} {w : ℂ} (h : Val j χ f w) :
    Val j χ (-f) (-w) := by
  simpa using (Val.const hχ (-1)).mul h

lemma Val.pow {f : K} {w : ℂ} (hχ : χ.comp (algebraMap k (w801563 j)) = σ) (h : Val j χ f w) (n
    : ℕ) :
    Val j χ (f ^ n) (w ^ n) := by
  induction n with
  | zero => simpa using Val.v122109 hχ
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma Val.v308409 {f : K} {w : ℂ} (hf : f ≠ 0) (h : Val j χ f w) (hw : w ≠ 0) : Val j χ f⁻¹ w⁻¹ := by
  obtain ⟨c, hc, hcf, hc0, hw'⟩ := h
  have hb : w096939 j (c * f * f⁻¹) := by rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one]
  refine ⟨c * f, hcf, hb, by rw [hw']; exact mul_ne_zero hw hc0, ?_⟩
  rw [w855040 j (show c * f * f⁻¹ = c by rw [mul_assoc, mul_inv_cancel₀ hf, mul_one]) hb hc, hw']
  field_simp

lemma Val.w191680 (hχ : χ.comp (algebraMap k (w801563 j)) = σ) {f : K} {w v : ℂ} (hf : f
    ≠ 0)
    (h : Val j χ f w) (h' : Val j χ f⁻¹ v) : w ≠ 0 := by
  have := h.mul h'
  rw [mul_inv_cancel₀ hf] at this
  have e := this.v633342 (Val.v122109 hχ)
  intro hw; rw [hw, zero_mul] at e; exact zero_ne_one e

lemma Val.v185148 (hχ : χ.comp (algebraMap k (w801563 j)) = σ) {x : K} {z : ℂ} (hx : Val j χ x z)
    (P : k[X]) : Val j χ (aeval x P) ((P.map σ).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [← C_mul_X_pow_eq_monomial] using (Val.const hχ a).mul (hx.pow hχ n)

lemma Val.w450079 (hχ : χ.comp (algebraMap k (w801563 j)) = σ) {x φ : K} {z T : ℂ} (hx : Val j χ
    x z)
    (hφ : Val j χ φ T) (Q : k[X][X]) :
    Val j χ (Q.eval₂ (aeval x).toRingHom φ) ((Q.map (mapRingHom σ)).evalEval z T) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa [evalEval_add] using hp.add hq
  | monomial n a =>
    have := (Val.v185148 hχ hx a).mul (hφ.pow hχ n)
    simpa [← C_mul_X_pow_eq_monomial, evalEval] using this

end w223590
end w700651

namespace w700651
section Int
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {φ : K}

lemma v830809 (P : ValuationSubring K) (h1 : ∀ a, algebraMap k K a ∈ P) (hφ : φ ∈ P) {f : K}
    (hf : IsIntegral (Algebra.adjoin k {φ}) f) : f ∈ P := by
  let S : Subalgebra k K := { P.toSubring with algebraMap_mem' := h1 }
  have hle : Algebra.adjoin k {φ} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ)
  obtain ⟨p, hm, hp⟩ := hf
  let ι : Algebra.adjoin k {φ} →+* P :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' :=
        rfl,
      map_add' := fun _ _ => rfl }
  have : IsIntegral P f := ⟨p.map ι, hm.map ι, by rw [eval₂_map]; exact hp⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := P) (K := K)).1 this
  rw [← hy]; exact y.2

lemma w829794 (hφ : w096939 j φ) {f : K} (hf : IsIntegral (Algebra.adjoin k {φ}) f) :
    w096939 j f :=
  fun P h1 h2 => v830809 P h1 (hφ P h1 h2) hf

lemma w059761 (w472461 : (j φ).order < 0) {f : K} (hf : w096939 j f) :
    IsIntegral (Algebra.adjoin k {φ}) f := by
  by_contra h
  have hR : f ∉ (integralClosure (Algebra.adjoin k {φ}) K).toSubring := h
  obtain ⟨V, w410659, w118556⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hR
  refine w118556 (hf V (fun a => w410659 ?_) ⟨φ, w410659 ?_, w472461⟩)
  · rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k {φ}) K a]
    exact Subalgebra.algebraMap_mem _ _
  · exact (isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ})))

lemma w113243 (hφ : w096939 j φ)
    (w005232 : ∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f))
    {c : K} (hc0 : c ≠ 0) : ∃ P : k[X], P ≠ 0 ∧ ∃ c', w096939 j c' ∧ c * c' = aeval φ P := by
  obtain ⟨d, hd, w579870, hint⟩ := w005232 c⁻¹
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
  obtain ⟨P, rfl⟩ := hd
  refine ⟨P, fun h => w579870 (by simp [h]), _, w829794 hφ hint, ?_⟩
  field_simp
  rfl

lemma w019728 {σ : k →+* ℂ} (hφ : w096939 j φ)
    (w328243 : ∀ f : K, ∃ c, c ≠ 0 ∧ w096939 j c ∧ w096939 j (c * f))
    (w157548 : ∀ c : K, c ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c', w096939 j c' ∧ c * c' = aeval φ P) (f : K) :
    ∃ E : Finset ℂ, ∀ χ : w801563 j →+* ℂ, χ.comp (algebraMap k (w801563 j)) = σ →
      χ (w807671 j φ hφ) ∉ E → ∃ w, Val j χ f w := by
  obtain ⟨c, hc0, hc, hcf⟩ := w328243 f
  obtain ⟨P, hP, c', hc', hcc⟩ := w157548 c hc0
  classical
  refine ⟨(P.map σ).roots.toFinset, fun χ hχ hT => ?_⟩
  have w368970 : w096939 j (aeval φ P) := hcc ▸ w972215 j hc hc'
  have e1 := (Val.w606910 (χ := χ) w368970).v633342 (Val.v185148 hχ (Val.w606910 hφ) P)
  have e2 : χ (w807671 j c hc) * χ (w807671 j c' hc') = χ (w807671 j (aeval φ P) w368970) := by
    rw [← map_mul, ← w882310]; exact congrArg χ (w855040 j hcc _ _)
  have w713276 : χ (w807671 j (aeval φ P) w368970) ≠ 0 := by
    rw [e1]; intro h0
    apply hT
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero_iff σ.injective |>.2 hP)]
    exact h0
  refine ⟨χ (w807671 j (c * f) hcf) / χ (w807671 j c hc), c, hc, hcf, ?_, ?_⟩
  · intro h0; rw [h0, zero_mul] at e2; exact w713276 e2.symm
  · have : χ (w807671 j c hc) ≠ 0 := by intro h0; rw [h0, zero_mul] at e2; exact w713276 e2.symm
    field_simp

end Int
end w700651


namespace w700651
section Chain
variable {k : Type} [Field k]

def w287158 (Q : k[X][X]) : k[X][X] := ∑ i ∈ Q.support, monomial i (derivative (Q.coeff i))

lemma w376114 (Q : k[X][X]) (i : ℕ) : (w287158 Q).coeff i = derivative (Q.coeff i) := by
  classical
  simp only [w287158, finsetSum_coeff, coeff_monomial]
  by_cases h : i ∈ Q.support
  · rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (fun h' => absurd h h'), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (e : b = i) => h (e ▸ hb))),
      notMem_support_iff.1 h,
      derivative_zero]

lemma w434513 (p q : k[X][X]) : w287158 (p + q) = w287158 p + w287158 q := by ext1 i; simp [w376114]

lemma w989381 (n : ℕ) (a : k[X]) : w287158 (monomial n a) = monomial n (derivative a) := by
  ext1 i; simp only [w376114, coeff_monomial]; split_ifs <;> simp

lemma v113546 (D : Derivation k k⸨X⸩ k⸨X⸩) (u v : k⸨X⸩) (Q : k[X][X]) :
    D (Q.eval₂ (aeval u).toRingHom v) = (w287158 Q).eval₂ (aeval u).toRingHom v * D u +
      (derivative Q).eval₂ (aeval u).toRingHom v * D v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, map_add, hp, hq, w434513, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [eval₂_monomial, w989381, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, smul_eq_mul, map_mul,
      map_natCast, nsmul_eq_mul]
    ring

lemma map_eval₂ {L : Type} [CommRing L] [Algebra k L] {K : Type} [Field K] [Algebra k K] (j : K
    →ₐ[k] L) (x φ : K) (Q : k[X][X]) :
    j (Q.eval₂ (aeval x).toRingHom φ) = Q.eval₂ (aeval (j x)).toRingHom (j φ) := by
  have h : (j : K →+* L).comp (aeval x).toRingHom = (aeval (j x)).toRingHom :=
    RingHom.ext fun p : k[X] => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact (aeval_algHom_apply j x p).symm
  calc j (Q.eval₂ (aeval x).toRingHom φ) = (j : K →+* L) (Q.eval₂ (aeval x).toRingHom φ) := rfl
    _ = Q.eval₂ ((j : K →+* L).comp (aeval x).toRingHom) (j φ) := hom_eval₂ _ _ _ _
    _ = _ := by rw [h]

end Chain

section Rel
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev w206100 (x ψ : K) (Q : k[X][X]) : K := Q.eval₂ (aeval x).toRingHom ψ

lemma w176250 (x ψ : K) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ w206100 x ψ Q = 0 := by
  set d := finrank k⟮x⟯ K
  have hli : ¬ LinearIndependent k⟮x⟯ (fun i : Fin (d + 1) => ψ ^ (i : ℕ)) := by
    intro h; have := h.fintype_card_le_finrank; simp [d] at this
  obtain ⟨g, hg, i0, w802658⟩ := Fintype.not_linearIndependent_iff.1 hli
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (g i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g i : K)).1 (g i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  let c : Fin (d + 1) → k[X] := fun i => r i * ∏ l ∈ Finset.univ.erase i, s l
  let Q : k[X][X] := ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)
  have hS : ∏ l, aeval x (s l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hs l
  have hc : ∀ i, aeval x (c i) = (g i : K) * ∏ l, aeval x (s l) := by
    intro i
    simp only [c, map_mul, map_prod, hrs i, ← Finset.mul_prod_erase Finset.univ (fun l => aeval x
        (s l))
      (Finset.mem_univ i)]
    field_simp [hs i]
  have hcoeff : Q.coeff i0 = c i0 := by
    simp only [Q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i0 (fun b _ hb => if_neg (fun e => hb (Fin.ext e))) (by simp), if_pos
        rfl]
  refine ⟨Q, fun h0 => ?_, ?_, ?_⟩
  · have : aeval x (c i0) = 0 := by rw [← hcoeff, h0, coeff_zero, map_zero]
    rw [hc] at this
    rcases mul_eq_zero.1 this with h | h
    · exact w802658 (by exact_mod_cast h)
    · exact hS h
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  · simp only [w206100, Q, eval₂_finsetSum, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hc]
    have h2 : ∑ i, (g i : K) * ψ ^ (i : ℕ) = 0 := by
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at hg; exact hg
    calc ∑ i, ((g i : K) * ∏ l, aeval x (s l)) * ψ ^ (i : ℕ)
        = (∑ i, (g i : K) * ψ ^ (i : ℕ)) * ∏ l, aeval x (s l) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h2, zero_mul]

lemma w364160 [CharZero k] (x ψ : K) (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ w206100 x ψ Q = 0 ∧
      w206100 x ψ (derivative Q) ≠ 0 := by
  classical
  have hex : ∃ m, ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ w206100 x ψ Q = 0 := by
    obtain ⟨Q, hQ, -, he⟩ := w176250 (k := k) x ψ
    exact ⟨_, Q, hQ, rfl, he⟩
  obtain ⟨Q, hQ, w795580, he⟩ := Nat.find_spec hex
  obtain ⟨Q', hQ', w237745, w681963⟩ := w176250 (k := k) x ψ
  refine ⟨Q, hQ, ?_, he, fun hd => ?_⟩
  · rw [w795580]; exact (Nat.find_min' hex ⟨Q', hQ', rfl, w681963⟩).trans w237745
  · have hn : Q.natDegree ≠ 0 := by
      intro h0
      rw [eq_C_of_natDegree_eq_zero h0] at he hQ
      simp only [w206100, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
      have := (transcendental_iff_injective.1 hx) (he.trans (map_zero (aeval x)).symm)
      exact hQ (by rw [this, C_0])
    have hD : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
    have := natDegree_derivative_lt hn
    rw [w795580] at this
    exact absurd (Nat.find_min hex this) (not_not.2 ⟨_, hD, rfl, hd⟩)

end Rel
end w700651

namespace w700651
section Deriv
variable {k : Type} [Field k]

lemma w413921 : LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp

lemma v341076 [CharZero k] (f : k⸨X⸩) (h : f.order < 0) : LaurentSeries.derivative k f
    ≠ 0 := by
  intro h0
  have hf : f ≠ 0 := by intro e; rw [e, HahnSeries.order_zero] at h; exact lt_irrefl _ h
  have hc : f.coeff f.order ≠ 0 := fun e => hf (HahnSeries.coeff_order_eq_zero.1 e)
  have := congrArg (fun g : k⸨X⸩ => g.coeff (f.order - 1)) h0
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_zero,
    Nat.cast_one, sub_add_cancel, Ring.choose_one_right, zsmul_eq_mul] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (Int.cast_eq_zero.1 h1) (ne_of_lt h)
  · exact hc h1

variable {K : Type} [Field K] [Algebra k K]

lemma w345374 [CharZero k] (D : Derivation k k⸨X⸩ k⸨X⸩) (hD : ∀ f, D f = LaurentSeries.derivative
    k f)
    (j : K →ₐ[k] k⸨X⸩) (x φ : K) (a : k) (w537968 : j x = algebraMap k _ a + HahnSeries.single 1 1)
    (hφ : (j φ).order < 0) (Φ : k[X][X]) (h0 : w206100 x φ Φ = 0) (hT : w206100 x φ (derivative Φ) ≠ 0) :
    w206100 x φ (w287158 Φ) ≠ 0 ∧ j (-(w206100 x φ (derivative Φ)) / w206100 x φ (w287158 Φ)) * D (j φ) = 1 := by
  have hc := v113546 D (j x) (j φ) Φ
  rw [← map_eval₂, ← map_eval₂, ← map_eval₂] at hc
  simp only [w206100] at h0 hT
  rw [h0, map_zero, map_zero, w537968, map_add, D.map_algebraMap, zero_add, hD, w413921,
      mul_one] at hc
  have w217055 : D (j φ) ≠ 0 := by rw [hD]; exact v341076 _ hφ
  have w415066 : j (w206100 x φ (derivative Φ)) ≠ 0 := by
    intro e; exact hT ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  have hdx : w206100 x φ (w287158 Φ) ≠ 0 := by
    intro e
    simp only [w206100] at e
    rw [e, map_zero, zero_add] at hc
    exact mul_ne_zero w415066 w217055 hc.symm
  refine ⟨hdx, ?_⟩
  have w224812 : j (w206100 x φ (w287158 Φ)) ≠ 0 := by
    intro e; exact hdx ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  rw [map_div₀, map_neg]
  simp only [w206100] at w224812 w415066 ⊢
  field_simp
  linear_combination hc

end Deriv
end w700651

namespace w700651
section Count
open scoped ENNReal

lemma v655071 {ι S : Type} (F : ι → ℝ≥0∞) (h : S → ℝ≥0∞) (pr : ι → S) (ρ : ι → ℂ) (q : S → ℂ[X]) (d
    : ℕ)
    (hq : ∀ s, q s ≠ 0 ∧ (q s).natDegree ≤ d) (w432456 : ∀ i, (q (pr i)).IsRoot (ρ i))
    (hinj : ∀ i i', pr i = pr i' → ρ i = ρ i' → i = i') (hF : ∀ i, F i ≤ h (pr i)) :
    ∑' i, F i ≤ d * ∑' s, h s := by
  classical
  let e : ι → Σ s : S, (q s).roots.toFinset := fun i =>
    ⟨pr i, ρ i, by rw [Multiset.mem_toFinset, mem_roots (hq _).1]; exact w432456 i⟩
  have he : Function.Injective e := by
    intro i i' hii'
    exact hinj i i' (congrArg Sigma.fst hii')
      (congrArg (fun p : Σ s : S, (q s).roots.toFinset => (p.2 : ℂ)) hii')
  calc ∑' i, F i ≤ ∑' i, h (pr i) := ENNReal.tsum_le_tsum hF
    _ = ∑' i, (fun p : Σ s : S, (q s).roots.toFinset => h p.1) (e i) := rfl
    _ ≤ ∑' p : Σ s : S, (q s).roots.toFinset, h p.1 :=
      ENNReal.tsum_comp_le_tsum_of_injective he (fun p => h p.1)
    _ = ∑' s, ∑' _ : (q s).roots.toFinset, h s := ENNReal.tsum_sigma' _
    _ ≤ ∑' s, (d : ℝ≥0∞) * h s := by
      refine ENNReal.tsum_le_tsum fun s => ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
      rw [Fintype.card_coe]
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hq s).2)
    _ = d * ∑' s, h s := ENNReal.tsum_mul_left

lemma w972500 (P w G A B : ℂ) (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖P / w * (-A / B)‖ₑ ^ (2 : ℝ) = ‖P‖ₑ ^ 2 / ‖G‖ₑ * ‖A / B‖ₑ ^ 2 := by
  rw [ENNReal.rpow_two, ← hw, enorm_pow, neg_div, mul_neg, enorm_neg, enorm_mul, div_eq_mul_inv P,
    enorm_mul, enorm_inv hw0, mul_pow, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv (‖P‖ₑ ^ 2)]

end Count
end w700651

namespace w700651
section Rep
variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma rep (x α : K) [FiniteDimensional k⟮x⟯ K] (hα : k⟮x⟯⟮α⟯ = ⊤) (g : K) :
    ∃ (Q : k[X][X]) (B : k[X]), aeval x B ≠ 0 ∧ g * aeval x B = w206100 x α Q := by
  have hint : IsIntegral k⟮x⟯ α := .of_finite _ _
  have hg : g ∈ Algebra.adjoin k⟮x⟯ {α} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hα]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (P.coeff i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (P.coeff i : K)).1 (P.coeff
        i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  set N := P.natDegree + 1
  refine ⟨∑ i ∈ Finset.range N, monomial i (r i * ∏ l ∈ (Finset.range N).erase i, s l),
    ∏ l ∈ Finset.range N, s l, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => hs l,
        ?_⟩
  have h1 : (aeval α P : K) = ∑ i ∈ Finset.range N, (P.coeff i : K) * α ^ i := by
    rw [aeval_eq_sum_range]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, N]
  simp only [AlgHom.toRingHom_eq_coe, w206100, eval₂_finsetSum, eval₂_monomial, RingHom.coe_coe,
    map_mul, map_prod, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hrs i, ← Finset.mul_prod_erase (Finset.range N) (fun l => aeval x (s l)) hi]
  field_simp [hs i]

end Rep
end w700651

namespace w700651
section w725573
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {σ : k →+* ℂ} {φ : K}

lemma Val.v078602 {χ : w801563 j →+* ℂ} (hχ : χ.comp (algebraMap k (w801563 j)) = σ) {ι : Type}
    (s : Finset ι) (f : ι → K) (w : ι → ℂ) (h : ∀ i ∈ s, Val j χ (f i) (w i)) :
    Val j χ (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Val.v665726 hχ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma w083519 (hφ : w096939 j φ) (w472461 : (j φ).order < 0)
    (hfin : Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)) :
    ∃ (n : ℕ) (gen : Fin n → K), (∀ l, w096939 j (gen l)) ∧
      ∀ f, w096939 j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Algebra.adjoin k {φ})
    (M := integralClosure (Algebra.adjoin k {φ}) K)
  refine ⟨n, fun l => (s l : K), fun l => w829794 hφ (s l).2, fun f hf => ?_⟩
  have hm : (⟨f, w059761 w472461 hf⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
      Submodule.span (Algebra.adjoin k {φ}) (Set.range s) := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
  have hc' : ∀ l, ∃ P : k[X], ((c l : Algebra.adjoin k {φ}) : K) = aeval φ P := by
    intro l
    have : ((c l : Algebra.adjoin k {φ}) : K) ∈ (aeval (R := k) φ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (c l).2
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  choose P hP using hc'
  refine ⟨P, ?_⟩
  have := congrArg Subtype.val hc
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hP l, Algebra.smul_def]
  rfl

lemma w813811 (hφ : w096939 j φ) {n : ℕ} (gen : Fin n → K)
    (hgen : ∀ f, w096939 j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l)
    (hPL : ∀ y, y ∈ w801563 j ↔ ∃ f, w096939 j f ∧ j f = y)
    {χ₁ χ₂ : w801563 j →+* ℂ} (h₁ : χ₁.comp (algebraMap k (w801563 j)) = σ)
    (h₂ : χ₂.comp (algebraMap k (w801563 j)) = σ) (hT : χ₁ (w807671 j φ hφ) = χ₂ (w807671 j φ hφ))
    (v : Fin n → ℂ) (hv₁ : ∀ l, Val j χ₁ (gen l) (v l)) (hv₂ : ∀ l, Val j χ₂ (gen l) (v l)) : χ₁ =
        χ₂ := by
  ext ⟨y, hy⟩
  obtain ⟨f, hf, rfl⟩ := (hPL y).1 hy
  obtain ⟨P, hPf⟩ := hgen f hf
  have key : ∀ χ : w801563 j →+* ℂ, χ.comp (algebraMap k (w801563 j)) = σ →
      (∀ l, Val j χ (gen l) (v l)) →
      χ (w807671 j f hf) = ∑ l, ((P l).map σ).eval (χ (w807671 j φ hφ)) * v l := by
    intro χ hχ w573381
    have h := Val.v078602 hχ Finset.univ (fun l => aeval φ (P l) * gen l) _
      (fun l _ => (Val.v185148 hχ (Val.w606910 hφ) (P l)).mul (w573381 l))
    rw [← hPf] at h
    exact (Val.w606910 hf).v633342 h
  show χ₁ (w807671 j f hf) = χ₂ (w807671 j f hf)
  rw [key χ₁ h₁ hv₁, key χ₂ h₂ hv₂, hT]

end w725573
end w700651

namespace w700651
section Point
open scoped ENNReal
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {σ : k →+* ℂ}

lemma w896951 (z r : ℂ) (P : ℂ[X][X]) : P.evalEval z r = (P.map (evalRingHom z)).eval
    r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval]

variable (j σ) in
def w767388 (φ : K) (hφ : w096939 j φ) (T : ℂ) (g : K) : Prop :=
  ∀ χ : w801563 j →+* ℂ, χ.comp (algebraMap k (w801563 j)) = σ → χ (w807671 j φ hφ) = T → ∃ w,
      Val j χ g w

lemma v705769 (x y φ c f α : K) (hφ : w096939 j φ) (hc : w096939 j c) (hcf : w096939 j (c * f))
    (G p : k[X]) (Φ w705434 : k[X][X]) (i0 w109557 : ℕ) {n : ℕ} (gen : Fin n → K) (w775350 : Fin n → k[X][X])
    (w269095 : Fin n → k[X]) (w986095 : y ^ 2 = aeval x G) (hy0 : y ≠ 0) (w404670 : w206100 x φ (derivative Φ) ≠ 0)
    (w981147 : w206100 x φ (w287158 Φ) ≠ 0) (hc0 : c ≠ 0)
    (hf : f = aeval x p / y * (-(w206100 x φ (derivative Φ)) / w206100 x φ (w287158 Φ)))
    (hΦ : w206100 x φ Φ = 0) (w312784 : w206100 x α w705434 = 0) (w308868 : w705434.natDegree ≤ w109557)
    (w802658 : aeval x (w705434.coeff i0) ≠ 0) (hB0 : ∀ l, aeval x (w269095 l) ≠ 0)
    (hrep : ∀ l, gen l * aeval x (w269095 l) = w206100 x α (w775350 l))
    (hgen : ∀ f, w096939 j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l) (w815993 : ∀ l, w096939
        j (gen l))
    (hPL : ∀ y, y ∈ w801563 j ↔ ∃ f, w096939 j f ∧ j f = y) (T : ℂ)
    (w507285 : w767388 j σ φ hφ T x) (gy : w767388 j σ φ hφ T y) (w474672 : w767388 j σ φ hφ T y⁻¹)
    (w674759 : w767388 j σ φ hφ T (w206100 x φ (derivative Φ))⁻¹) (w236851 : w767388 j σ φ hφ T (w206100 x φ (w287158 Φ))⁻¹)
    (gc : w767388 j σ φ hφ T c⁻¹) (w903241 : w767388 j σ φ hφ T α) (w430843 : w767388 j σ φ hφ T (aeval x (w705434.coeff
        i0))⁻¹)
    (w889255 : ∀ l, w767388 j σ φ hφ T (aeval x (w269095 l))⁻¹) :
    ∑' χ : {χ : w801563 j →+* ℂ // χ.comp (algebraMap k (w801563 j)) = σ ∧ χ (w807671 j φ hφ) =
        T},
      ‖χ.1 (w807671 j (c * f) hcf) / χ.1 (w807671 j c hc)‖ₑ ^ (2 : ℝ) ≤
    w109557 * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
        (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((w287158 Φ).map (mapRingHom
            σ)).evalEval z T ≠ 0},
      ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
        ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
          ((w287158 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
  classical
  let ι := {χ : w801563 j →+* ℂ // χ.comp (algebraMap k (w801563 j)) = σ ∧ χ (w807671 j φ hφ) = T}
  choose w733844 hz using fun χ : ι => w507285 χ.1 χ.2.1 χ.2.2
  choose w961203 hwy using fun χ : ι => gy χ.1 χ.2.1 χ.2.2
  choose w227984 w541102 using fun χ : ι => w474672 χ.1 χ.2.1 χ.2.2
  choose w909964 w738511 using fun χ : ι => w674759 χ.1 χ.2.1 χ.2.2
  choose w255788 w036750 using fun χ : ι => w236851 χ.1 χ.2.1 χ.2.2
  choose w127315 hwc using fun χ : ι => gc χ.1 χ.2.1 χ.2.2
  choose rα w468997 using fun χ : ι => w903241 χ.1 χ.2.1 χ.2.2
  choose w619114 hwq using fun χ : ι => w430843 χ.1 χ.2.1 χ.2.2
  choose w812121 hwB using fun (χ : ι) l => w889255 l χ.1 χ.2.1 χ.2.2
  have w692752 : ∀ χ : ι, Val j χ.1 φ T := fun χ => by
    have := Val.w606910 (χ := χ.1) hφ; rwa [χ.2.2] at this
  have w027037 : ∀ χ : ι, (Φ.map (mapRingHom σ)).evalEval (w733844 χ) T = 0 := fun χ => by
    have h := Val.w450079 χ.2.1 (hz χ) (w692752 χ) Φ
    rw [show Φ.eval₂ (aeval x).toRingHom φ = 0 from hΦ] at h
    exact h.v633342 (Val.v665726 χ.2.1)
  have w270907 : ∀ χ : ι, (derivative (Φ.map (mapRingHom σ))).evalEval (w733844 χ) T ≠ 0 := fun χ => by
    rw [derivative_map]
    exact Val.w191680 χ.2.1 w404670 (Val.w450079 χ.2.1 (hz χ) (w692752 χ) _) (w738511 χ)
  have w658518 : ∀ χ : ι, ((w287158 Φ).map (mapRingHom σ)).evalEval (w733844 χ) T ≠ 0 := fun χ =>
    Val.w191680 χ.2.1 w981147 (Val.w450079 χ.2.1 (hz χ) (w692752 χ) _) (w036750 χ)
  have hw0 : ∀ χ : ι, w961203 χ ≠ 0 := fun χ => Val.w191680 χ.2.1 hy0 (hwy χ) (w541102 χ)
  have hwG : ∀ χ : ι, w961203 χ ^ 2 = (G.map σ).eval (w733844 χ) := fun χ => by
    have h := (hwy χ).pow χ.2.1 2
    rw [w986095] at h
    exact h.v633342 (Val.v185148 χ.2.1 (hz χ) G)
  have hvf : ∀ χ : ι, Val j χ.1 f ((p.map σ).eval (w733844 χ) / w961203 χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (w733844 χ) T) /
        ((w287158 Φ).map (mapRingHom σ)).evalEval (w733844 χ) T)) := fun χ => by
    have h1 := Val.w450079 χ.2.1 (hz χ) (w692752 χ) (derivative Φ)
    have h2 := Val.w450079 χ.2.1 (hz χ) (w692752 χ) (w287158 Φ)
    have h3 := (Val.v185148 χ.2.1 (hz χ) p).mul ((hwy χ).v308409 hy0 (hw0 χ))
    have h4 := (h1.v480196 χ.2.1).mul (h2.v308409 w981147 (w658518 χ))
    rw [hf, derivative_map, div_eq_mul_inv, div_eq_mul_inv _ (w206100 x φ (w287158 Φ)), div_eq_mul_inv,
      div_eq_mul_inv (-_)]
    exact h3.mul h4
  have w502249 : ∀ χ : ι, χ.1 (w807671 j (c * f) hcf) / χ.1 (w807671 j c hc) = (p.map σ).eval (w733844 χ) / w961203 χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (w733844 χ) T) /
        ((w287158 Φ).map (mapRingHom σ)).evalEval (w733844 χ) T) := fun χ => by
    have hc1 := Val.w191680 χ.2.1 hc0 (Val.w606910 hc) (hwc χ)
    have e := (Val.w606910 (χ := χ.1) hcf).v633342 ((Val.w606910 hc).mul (hvf χ))
    rw [e]; field_simp
  let S := {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
    (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((w287158 Φ).map (mapRingHom σ)).evalEval z
        T ≠ 0}
  let w495851 : ℂ → ℂ[X] := fun z => (w705434.map (mapRingHom σ)).map (evalRingHom z)
  have hPz : ∀ χ : ι, w495851 (w733844 χ) ≠ 0 := fun χ => by
    intro h0
    have h := congrArg (fun P : ℂ[X] => P.coeff i0) h0
    simp only [w495851, coeff_map, coeff_zero, coe_evalRingHom, coe_mapRingHom] at h
    exact Val.w191680 χ.2.1 w802658 (Val.v185148 χ.2.1 (hz χ) _) (hwq χ) h
  refine v655071 (ι := ι) (S := S) _ _ (fun χ => ⟨w733844 χ, w027037 χ, w270907 χ, w658518 χ⟩) rα
    (fun z => if w495851 z.1 ≠ 0 then w495851 z.1 else 1) w109557 (fun z => ?_) (fun χ => ?_) (fun χ χ' h1 h2 =>
        ?_)
    (fun χ => ?_)
  · split_ifs with h
    · exact ⟨h, (natDegree_map_le).trans ((natDegree_map_le).trans w308868)⟩
    · exact ⟨one_ne_zero, by simp⟩
  · simp only [if_pos (hPz χ)]
    have h := Val.w450079 χ.2.1 (hz χ) (w468997 χ) w705434
    rw [show w705434.eval₂ (aeval x).toRingHom α = 0 from w312784] at h
    have := h.v633342 (Val.v665726 χ.2.1)
    show ((w705434.map (mapRingHom σ)).map (evalRingHom (w733844 χ))).eval (rα χ) = 0
    rw [← w896951]
    exact this
  · have hz' : w733844 χ = w733844 χ' := congrArg Subtype.val h1
    have w573381 : ∀ (ξ : ι), w733844 ξ = w733844 χ → rα ξ = rα χ → ∀ l, Val j ξ.1 (gen l)
        (((w775350 l).map (mapRingHom σ)).evalEval (w733844 χ) (rα χ) / ((w269095 l).map σ).eval (w733844 χ)) := by
      intro ξ e1 e2 l
      have hb := Val.w191680 ξ.2.1 (hB0 l) (Val.v185148 ξ.2.1 (hz ξ) (w269095 l)) (hwB ξ l)
      have h := (Val.w606910 (χ := ξ.1) (w815993 l)).mul (Val.v185148 ξ.2.1 (hz ξ) (w269095 l))
      rw [hrep l] at h
      have e := h.v633342 (Val.w450079 ξ.2.1 (hz ξ) (w468997 ξ) (w775350 l))
      rw [← e1, ← e2, ← e]
      field_simp
      exact Val.w606910 (w815993 l)
    exact Subtype.ext (w813811 hφ gen hgen hPL χ.2.1 χ'.2.1 (χ.2.2.trans χ'.2.2.symm) _
      (w573381 χ rfl rfl) (w573381 χ' hz'.symm h2.symm))
  · rw [w502249 χ, w972500 _ _ _ _ _ (hwG χ) (hw0 χ)]

end Point
end w700651

theorem w700651 : w619607 := by
  intro w512925 w032096 k K _ _ _ g G p x y a b j σ hgen hat hy w749115
  have : CharZero k := RingHom.charZero σ
  have w537968 := hat.1
  have w253186 : Function.Injective j := (j : K →+* k⸨X⸩).injective
  have w030912 : x ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    have h1 := congrArg (fun s : k⸨X⸩ => s.coeff 1) w537968
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at h1
  obtain ⟨w309116, w762994, -⟩ := hgen.2 x w030912
  have := w762994
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, w537968, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  by_cases hη : aeval x p / y = 0
  · refine ⟨0, 0, 1, one_ne_zero, by simp [hη], ?_⟩
    simp
  have hy0 : y ≠ 0 := fun h => hη (by simp [h])
  obtain ⟨φ, hφ, w472461⟩ := w512925.w370232 k K g j hgen ht
  obtain ⟨D, hD⟩ := w512925.leibniz k
  obtain ⟨Φ, -, w469143, hΦ, w538297⟩ := w700651.w364160 x φ w309116
  obtain ⟨w609280, w365541⟩ := w700651.w345374 D hD j x φ a w537968 w472461 Φ hΦ w538297
  obtain ⟨-, -, w328243⟩ := w512925.w658876 k K g j hgen ht
  have w427851 : ∀ f : K, ∃ c, c ≠ 0 ∧ w096939 j c ∧ w096939 j (c * f) := fun f => by
    obtain ⟨c, h1, h2, h3⟩ := w328243 f; exact ⟨c, h1, h2, h3⟩
  set f := aeval x p / y * (-(w700651.w206100 x φ (derivative Φ)) /
    w700651.w206100 x φ (w700651.w287158 Φ)) with hf
  obtain ⟨c, hc0, hc, hcf⟩ := w427851 f
  have w566483 : φ ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at w472461
    exact lt_irrefl 0 w472461
  obtain ⟨w806320, w486224, -⟩ := hgen.2 φ w566483
  obtain ⟨w261794, -, w005232, -, -⟩ := w512925.closure k K φ w806320 w486224
  have w157548 : ∀ c' : K, c' ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c'', w096939 j c'' ∧ c' * c'' = aeval φ P :=
    fun c' h => w700651.w113243 hφ w005232 h
  obtain ⟨n, gen, w815993, w728969⟩ := w700651.w083519 hφ w472461 w261794
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k⟮x⟯ K
  choose w775350 w269095 hB0 hrep using fun l => w700651.rep x α hα (gen l)
  obtain ⟨w705434, w562132, w599811, w312784⟩ := w700651.w176250 (k := k) x α
  obtain ⟨i0, w802658⟩ : ∃ i, w705434.coeff i ≠ 0 := by
    by_contra h; push Not at h; exact w562132 (Polynomial.ext fun i => by simp [h i])
  have w069362 : aeval x (w705434.coeff i0) ≠ 0 := fun h =>
    w802658 ((transcendental_iff_injective.1 w309116) (h.trans (map_zero (aeval x)).symm))
  have hPL := (w512925.w160900 k K g j hgen ht).1
  choose E hE using fun g' : K => w700651.w019728 (σ := σ) hφ w427851 w157548 g'
  have good : ∀ g' T, T ∉ E g' → w700651.w767388 j σ φ hφ T g' :=
    fun g' T hT χ hχ w609005 => hE g' χ hχ (w609005 ▸ hT)
  classical
  let w613948 : Finset ℂ := E x ∪ E y ∪ E y⁻¹ ∪ E (w700651.w206100 x φ (derivative Φ))⁻¹ ∪
    E (w700651.w206100 x φ (w700651.w287158 Φ))⁻¹ ∪ E c⁻¹ ∪ E α ∪ E (aeval x (w705434.coeff i0))⁻¹ ∪
    Finset.univ.biUnion (fun l => E (aeval x (w269095 l))⁻¹)
  refine ⟨w700651.w807671 j φ hφ, w700651.w807671 j (c * f) hcf, w700651.w807671 j c hc, ?_,
      ?_, ?_⟩
  · intro h; apply hc0; apply w253186; rw [map_zero]; exact congrArg Subtype.val h
  · show j c * j (aeval x p / y) = j (c * f) * LaurentSeries.derivative k (j φ) ^ 1
    rw [pow_one, ← hD, map_mul, hf, map_mul, mul_assoc, mul_assoc, w365541, mul_one]
  · simp only [Nat.cast_one, div_one]
    set d := finrank k⟮x⟯ K
    have hΨ : ∀ i, ((w700651.w287158 Φ).map (mapRingHom σ)).coeff i =
        derivative ((Φ.map (mapRingHom σ)).coeff i) := fun i => by
      simp [coeff_map, w700651.w376114, derivative_map]
    have hmeas : Measurable fun z : ℂ => ‖(p.map σ).eval z‖ₑ ^ 2 / ‖(G.map σ).eval z‖ₑ := by
        fun_prop
    have hCA := w032096 (Φ.map (mapRingHom σ)) ((w700651.w287158 Φ).map (mapRingHom σ)) _ hΨ hmeas
    have w532567 : MeasureTheory.volume (w613948 : Set ℂ) = 0 := w613948.finite_toSet.measure_zero _
    calc _ ≤ ∫⁻ T, (d : ℝ≥0∞) * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((w700651.w287158 Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((w700651.w287158 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 w532567] with T hT
          simp only [w613948, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
            Finset.coe_univ, Set.mem_univ, Finset.mem_coe, not_or, not_exists] at hT
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, w911673⟩, h7⟩, w376869⟩, w004267⟩ := hT
          exact w700651.v705769 x y φ c f α hφ hc hcf G p Φ w705434 i0 d gen w775350 w269095 hy hy0 w538297
              w609280 hc0
            hf hΦ w312784 w599811 w069362 hB0 hrep w728969 w815993 hPL T (good _ _ h1) (good _ _ h2) (good _ _ h3)
            (good _ _ h4) (good _ _ h5) (good _ _ w911673) (good _ _ h7) (good _ _ w376869)
            (fun l => good _ _ (w004267 l trivial))
      _ = d * ∫⁻ T, ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((w700651.w287158 Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((w700651.w287158 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 :=
          MeasureTheory.lintegral_const_mul' _ _ (by simp)
      _ ≤ d * ((Φ.map (mapRingHom σ)).natDegree * v296260 (p.map σ) (G.map σ)) := by
          gcongr; exact hCA
      _ ≤ d * (d * v296260 (p.map σ) (G.map σ)) := by
          gcongr; exact_mod_cast (natDegree_map_le).trans w469143
      _ = (d : ℝ≥0∞) ^ 2 * v296260 (p.map σ) (G.map σ) := by ring
      _ ≤ 1 := w749115

end w439130.w705092.w113691
