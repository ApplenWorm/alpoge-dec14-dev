import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w403364

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def v807956 (T : Subalgebra R K) (x : K) (hx : x ∈ T) : Subalgebra R K where
  carrier := {f | ∃ n : ℕ, x ^ n * f ∈ T}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show x ^ (n + m) * (a * b) = (x ^ n * a) * (x ^ m * b) by ring]
    exact T.mul_mem hn hm
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show x ^ (n + m) * (a + b) = x ^ m * (x ^ n * a) + x ^ n * (x ^ m * b) by ring]
    exact T.add_mem (T.mul_mem (T.pow_mem hx m) hn) (T.mul_mem (T.pow_mem hx n) hm)
  algebraMap_mem' r := ⟨0, by simp [T.algebraMap_mem r]⟩

lemma v049081 {T : Subalgebra R K} {x : K} (hx : x ∈ T) {f : K} {n N : ℕ} (hn : n ≤ N)
    (h : x ^ n * f ∈ T) : x ^ N * f ∈ T := by
  rw [show x ^ N * f = x ^ (N - n) * (x ^ n * f) by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]]
  exact T.mul_mem (T.pow_mem hx _) h

lemma w772659 (t : K) : t ∈ v911682 R t :=
  isIntegral_algebraMap (R := Algebra.adjoin R {t})
    (x := (⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩ : Algebra.adjoin R {t}))

lemma w657277 (x : K) (hx0 : x ≠ 0) {b : K} (hb : b ∈ v911682 R x⁻¹) :
    ∃ N : ℕ, x ^ N * b ∈ v911682 R x := by
  set P := Algebra.adjoin R {x}
  set P' := Algebra.adjoin R {x⁻¹}
  have hxP : x ∈ P := Algebra.subset_adjoin (Set.mem_singleton x)
  have hP' : P' ≤ v807956 P x hxP := Algebra.adjoin_le (by
    rintro _ rfl
    exact ⟨1, by simp [hx0, P.one_mem]⟩)
  have hb' : IsIntegral P' b := hb
  obtain ⟨p, w527694, hpb⟩ := hb'
  have hc : ∀ i, ∃ N : ℕ, x ^ N * (p.coeff i : K) ∈ P := fun i => hP' (p.coeff i).2
  choose Nf w945698 using hc
  set N := ∑ i ∈ Finset.range (p.natDegree + 1), Nf i
  have hN : ∀ i, x ^ N * (p.coeff i : K) ∈ P := by
    intro i
    by_cases hi : i ≤ p.natDegree
    · exact v049081 hxP (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))) (w945698 i)
    · rw [p.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [P.zero_mem]
  refine ⟨N, ?_⟩
  set q : Polynomial K := (p.map (algebraMap P' K)).scaleRoots (x ^ N)
  have w795580 : (p.map (algebraMap P' K)).natDegree = p.natDegree := w527694.natDegree_map _
  have hq : q ∈ Polynomial.lifts (algebraMap P K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, w795580]
    suffices h : (p.coeff i : K) * (x ^ N) ^ (p.natDegree - i) ∈ P from ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy i p.natDegree with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hk, show (p.coeff i : K) * (x ^ N) ^ (k + 1) = (x ^ N * p.coeff i) * (x ^ N) ^ k by
        ring]
      exact P.mul_mem (hN i) (P.pow_mem (P.pow_mem hxP N) k)
    · subst h
      simp [w527694.coeff_natDegree, P.one_mem]
    · rw [p.coeff_eq_zero_of_natDegree_lt h]
      simp [P.zero_mem]
  have hqm : q.Monic := (Polynomial.monic_scaleRoots_iff _).2 (w527694.map _)
  obtain ⟨q', w100917, -, w102487⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hq hqm
  have hint : IsIntegral P (x ^ N * b) := by
    refine ⟨q', w102487, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, w100917, Polynomial.scaleRoots_eval_mul,
      Polynomial.eval_map, hpb, mul_zero]
  exact hint

lemma v041526 (x : K) (hx0 : x ≠ 0) (f : K) :
    f ∈ v911682 R x ⊔ v911682 R x⁻¹ ↔ ∃ n : ℕ, x ^ n * f ∈ v911682 R x := by
  constructor
  · intro hf
    have hle : v911682 R x ⊔ v911682 R x⁻¹ ≤ v807956 (v911682 R x) x (w772659 x) :=
      sup_le (fun g hg => ⟨0, by simpa using hg⟩) (fun g hg => w657277 x hx0 hg)
    exact hle hf
  · rintro ⟨n, hn⟩
    have hf : f = x⁻¹ ^ n * (x ^ n * f) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx0, one_pow, one_mul]
    rw [hf]
    exact Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (le_sup_right (a := v911682 R x) (w772659 x⁻¹)) n)
      (le_sup_left (b := v911682 R x⁻¹) hn)

lemma w063177 (A C : Subalgebra R K) (h : A ≤ C) (x : K) (hx0 : x ≠ 0) (hx : x ∈ A)
    (hinv : x⁻¹ ∈ C) (hmem : ∀ f ∈ C, ∃ n : ℕ, x ^ n * f ∈ A) :
    AlgebraicGeometry.IsOpenImmersion (spec (Subalgebra.inclusion h).toRingHom) := by
  let _ : Algebra A C := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsLocalization.Away (⟨x, hx⟩ : A) C := by
    show IsLocalization (Submonoid.powers _) C
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (IsUnit.of_mul_eq_one (⟨x⁻¹, hinv⟩ : C)
        (Subtype.ext (mul_inv_cancel₀ hx0))).pow n
    · intro z
      obtain ⟨n, hn⟩ := hmem z z.2
      refine ⟨(⟨x ^ n * z, hn⟩, ⟨⟨x, hx⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      simp [RingHom.algebraMap_toAlgebra, mul_comm]
    · intro a b hab
      exact ⟨1, by rw [Subalgebra.inclusion_injective h hab]⟩
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization (⟨x, hx⟩ : A)

end w403364

theorem w403364 : v036195 := by
  intro R K _ _ _ φ hφ
  refine ⟨w439130.w285463.w403364.v041526 (R := R) φ hφ, ?_, ?_⟩
  · exact w439130.w285463.w403364.w063177 _ _ _ φ hφ
      (w439130.w285463.w403364.w772659 (R := R) φ)
      (le_sup_right (a := v911682 R φ) (w439130.w285463.w403364.w772659 (R := R) φ⁻¹))
      (fun f hf => (w439130.w285463.w403364.v041526 (R := R) φ hφ f).1 hf)
  · refine w439130.w285463.w403364.w063177 _ _ _ φ⁻¹ (inv_ne_zero hφ)
      (w439130.w285463.w403364.w772659 (R := R) φ⁻¹) ?_ ?_
    · rw [inv_inv]
      exact le_sup_left (b := v911682 R φ⁻¹) (w439130.w285463.w403364.w772659 (R := R) φ)
    · intro f hf
      have key := (w439130.w285463.w403364.v041526 (R := R) φ⁻¹ (inv_ne_zero hφ) f).1
      rw [inv_inv, sup_comm] at key
      exact key hf

end w439130.w285463
