module
public import P.M04861
public import P.M77372
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w736352
open MvPolynomial w473788
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}

private theorem w465852 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w075495 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem w420331 {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (t : Fin (r + 1) → T) (c : Fin (r + 1) → E)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := w075495 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have w990265 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [w990265, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem w713358 {R K σ : Type} [CommSemiring R] [Field K] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ a, algebraMap R K a ∈ O) {z : σ → K} (hz : ∀ l, z l ∈ O) (p : MvPolynomial σ R) :
    aeval z p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hR a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hz i)

def w753220 (G : ω.w606158) {E : Type} [Field E] [Algebra k E] (Q : MvPolynomial (Fin (r + 1)) E)
    (c : Fin (r + 1) → E) (j : Fin G.n) : MvPolynomial (Fin (r + 1)) E :=
  bind₁ (fun l => (aeval (Sum.elim X fun m => C (c m)) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q

private theorem w722355 (G : ω.w606158) {E T : Type} [Field E] [Algebra k E] [CommRing T]
    [Algebra k T] [Algebra E T] [IsScalarTower k E T] (Q : MvPolynomial (Fin (r + 1)) E) (c : Fin (r + 1) → E)
    (j : Fin G.n) (t : Fin (r + 1) → T) :
    aeval t (w753220 G Q c j) =
      aeval (fun l => aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) (G.law j l)) Q := by
  rw [w753220, aeval_bind₁]
  simp only [w420331]

private theorem w234314 (G : ω.w606158) (hρ : v178736 ρ) {E K : Type} [Field E] [IsAlgClosed E]
    [Field K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.v294081 K}
    {ξ : Fin (r + 1) → K} (hP : P.v753664 ξ) {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (w938824 : ξ o = 1)
    (S : G.v294081 E → Prop) (Q : MvPolynomial (Fin (r + 1)) E)
    (h : ∀ (p : G.v294081 E) (x : Fin (r + 1) → E), P.w440010 E p → p.v753664 x →
      ∃ (s : G.v294081 E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.v753664 c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ (n : ℕ) (b : Fin n → MvPolynomial (Fin (r + 1)) E) (s : Fin n → G.v294081 E) (c : Fin n → Fin (r + 1) → E)
      (j : Fin n → Fin G.n), (∀ i, S (s i) ∧ (s i).v753664 (c i)) ∧
      ∑ i, aeval ξ (b i) * aeval (fun l => aeval (Sum.elim ξ fun m => IsScalarTower.toAlgHom k E K (c i m))
        (G.law (j i) l)) Q = 1 := by
  classical
  let F : {t : G.v294081 E × (Fin (r + 1) → E) × Fin G.n // S t.1 ∧ t.1.v753664 t.2.1} →
      MvPolynomial (Fin (r + 1)) E := fun t => w753220 G Q t.1.2.1 t.1.2.2
  have htop : RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K) ⊔ Ideal.span (Set.range F) = ⊤ := by
    by_contra w713276
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ w713276
    obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
    have hx : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := fun q hq =>
      (mem_vanishingIdeal_singleton_iff x q).1 (hle (Ideal.mem_sup_left (RingHom.mem_ker.2 hq)))
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [w938824])
      simpa [sub_eq_zero] using this
    have w987718 : ∀ i, aeval x (ρ i) = 0 := fun i => by
      have := hx (map (algebraMap k E) (ρ i))
        (by rw [aeval_map_algebraMap]; exact v294081.v753664.v754373 hρ hP i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := v294081.w345183 (ω := ω) hρ w987718 ⟨o, ho, by rw [hxo]; exact one_ne_zero⟩
    obtain ⟨s, c, j, hs, hc, hQ⟩ := h p x ((v294081.w486827 hP hp w938824 hxo).2 hx) hp
    apply hQ
    have hmem : F ⟨(s, c, j), hs, hc⟩ ∈ vanishingIdeal E {x} :=
      hle (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩))
    rw [mem_vanishingIdeal_singleton_iff, w722355] at hmem
    simpa using hmem
  have h1 : (1 : MvPolynomial (Fin (r + 1)) E) ∈
      RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K) ⊔ Ideal.span (Set.range F) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨a, ha, z, hz, w852336⟩ := Submodule.mem_sup.1 h1
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose t ht using fun i => (g i).2
  refine ⟨n, f, fun i => (t i).1.1, fun i => (t i).1.2.1, fun i => (t i).1.2.2, fun i => (t i).2, ?_⟩
  have := congrArg (aeval ξ) w852336
  rw [map_add, RingHom.mem_ker.1 ha, zero_add, map_sum, map_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, map_mul, ← ht i, w722355]

private theorem w597793 (G : ω.w606158) (hρ : v178736 ρ) {E K : Type} [Field E] [IsAlgClosed E]
    [Field K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.v294081 K}
    {ξ : Fin (r + 1) → K} (hP : P.v753664 ξ) {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (w938824 : ξ o ≠ 0)
    (S : G.v294081 E → Prop) (Q : MvPolynomial (Fin (r + 1)) E) {e : ℕ} (hQ : Q.IsHomogeneous e) (he : 0 < e)
    (h : ∀ (p : G.v294081 E) (x : Fin (r + 1) → E), P.w440010 E p → p.v753664 x →
      ∃ (s : G.v294081 E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.v753664 c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ w046264 : List (G.v294081 E × (Fin (r + 1) → K)),
      (∀ t ∈ w046264, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).v753664 t.2 ∧ aeval t.2 Q ≠ 0) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, ξ l / ξ o ∈ O) →
        ∃ t ∈ w046264, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O := by
  classical
  obtain ⟨w005195, hP', w068797, w681107⟩ : ∃ w005195 : Fin (r + 1) → K, P.v753664 w005195 ∧ w005195 o = 1 ∧ ∀ l, w005195 l = ξ l / ξ o :=
    ⟨(ξ o)⁻¹ • ξ, hP.smul (inv_ne_zero w938824), by simp [w938824], fun l => by simp [div_eq_inv_mul]⟩
  obtain ⟨n, b, s, c, j, w890153, hsum⟩ := w234314 G hρ hP' ho w068797 S Q h
  obtain ⟨y, hy⟩ : ∃ y : Fin n → Fin (r + 1) → K, ∀ i, y i =
      fun l => aeval (Sum.elim w005195 fun m => IsScalarTower.toAlgHom k E K (c i m)) (G.law (j i) l) :=
    ⟨_, fun _ => rfl⟩
  simp only [← hy] at hsum
  have hmem : ∀ i, aeval (y i) Q ≠ 0 → (s i, y i) ∈
      (List.ofFn fun i => (s i, y i)).filter fun t => aeval t.2 Q ≠ 0 := fun i h0 =>
    List.mem_filter.2 ⟨List.mem_ofFn.2 ⟨i, rfl⟩, by simpa using h0⟩
  refine ⟨(List.ofFn fun i => (s i, y i)).filter fun t => aeval t.2 Q ≠ 0, ?_, ?_⟩
  · intro t ht
    obtain ⟨hti, w717004⟩ := List.mem_filter.1 ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hti
    have hQi : aeval (y i) Q ≠ 0 := by simpa using w717004
    refine ⟨(w890153 i).1, ?_, hQi⟩
    obtain ⟨l, hl⟩ : ∃ l, y i l ≠ 0 := by
      by_contra w264725
      push_neg at w264725
      apply hQi
      have hy0 : y i = (0 : K) • y i := by
        funext l
        simp [w264725 l]
      rw [hy0, w465852 hQ, zero_pow he.ne', zero_mul]
    have w428092 := w606158.w508735 G hρ (IsScalarTower.toAlgHom k E K) (w890153 i).2
    rw [hy i] at hl ⊢
    exact G.sound K P _ w005195 _ hP' w428092 (j i) l hl
  · intro O hO w509855
    have w257862 : ∀ a : k, algebraMap k K a ∈ O := fun a => by
      rw [IsScalarTower.algebraMap_apply k E K]
      exact hO _
    have w598112 : ∀ i l, y i l ∈ O := fun i l => by
      rw [hy i]
      refine w713358 O w257862 (fun m => ?_) _
      cases m with
      | inl m => simpa [w681107] using w509855 m
      | inr m => simpa using hO (c i m)
    have hbO : ∀ i, aeval w005195 (b i) ∈ O := fun i =>
      w713358 O hO (fun l => by simpa [w681107] using w509855 l) _
    have w960047 : ∀ i, aeval (y i) Q ∈ O := fun i => w713358 O hO (w598112 i) _
    by_contra hno
    push_neg at hno
    have hlt : ∀ i, O.valuation (aeval (y i) Q) < 1 := by
      intro i
      by_cases h0 : aeval (y i) Q = 0
      · rw [h0, map_zero]
        exact zero_lt_one
      · have hnot := hno (s i, y i) (hmem i h0) (w598112 i)
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (w960047 i)) fun h1 => hnot ?_
        rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
    have w573381 := congrArg O.valuation hsum
    rw [map_one] at w573381
    refine (ne_of_lt ?_) w573381
    refine O.valuation.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hbO i))) (hlt i)

theorem w575774 (G : ω.w606158) (hρ : v178736 ρ) {E K : Type} [Field E] [IsAlgClosed E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.v294081 K} {ξ : Fin (r + 1) → K}
    (hP : P.v753664 ξ) (S : G.v294081 E → Prop) (Q : MvPolynomial (Fin (r + 1)) E) {e : ℕ} (hQ : Q.IsHomogeneous e)
    (he : 0 < e)
    (h : ∀ (p : G.v294081 E) (x : Fin (r + 1) → E), P.w440010 E p → p.v753664 x →
      ∃ (s : G.v294081 E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.v753664 c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ w046264 : List (G.v294081 E × (Fin (r + 1) → K)),
      (∀ t ∈ w046264, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).v753664 t.2 ∧ aeval t.2 Q ≠ 0) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → w737083 ω.Λ O ξ →
        ∃ t ∈ w046264, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O := by
  classical
  have key : ∀ o : Fin (r + 1), ∃ w046264 : List (G.v294081 E × (Fin (r + 1) → K)),
      (∀ t ∈ w046264, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).v753664 t.2 ∧ aeval t.2 Q ≠ 0) ∧
      (ω.Λ o = ∅ → ξ o ≠ 0 → ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, ξ l / ξ o ∈ O) →
        ∃ t ∈ w046264, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O) := by
    intro o
    by_cases ho : ω.Λ o = ∅ ∧ ξ o ≠ 0
    · obtain ⟨w046264, h1, h2⟩ := w597793 G hρ hP ho.1 ho.2 S Q hQ he h
      exact ⟨w046264, h1, fun _ _ => h2⟩
    · exact ⟨[], by simp, fun h1 h2 => (ho ⟨h1, h2⟩).elim⟩
  choose w046264 w068228 using key
  refine ⟨(List.finRange (r + 1)).flatMap w046264, fun t ht => ?_, fun O hO hI => ?_⟩
  · obtain ⟨o, -, hto⟩ := List.mem_flatMap.1 ht
    exact (w068228 o).1 t hto
  · obtain ⟨o, ho, w938824, hl⟩ := hI
    obtain ⟨t, ht, w686547⟩ := (w068228 o).2 ho w938824 O hO hl
    exact ⟨t, List.mem_flatMap.2 ⟨o, List.mem_finRange o, ht⟩, w686547⟩

end w736352
end w387988.w430892
