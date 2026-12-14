module

public import P.M94041

@[expose] public section

noncomputable section

namespace w439130.V.w052580.w033809

open MvPolynomial Encodable w439130.V.w618655

abbrev w066001 (p : v107705) : MvPolynomial ℕ ℤ := p.val X

section Laws

variable (hL : w173926)
include hL

lemma w088399 (p q : v107705) : w066001 (p ++ q) = w066001 p + w066001 q :=
  (hL p q).1

lemma w520828 (p q : v107705) : w066001 (p.v121055 q) = w066001 p - w066001 q :=
  (hL p q).2.1

lemma w261197 (p q : v107705) : w066001 (p.mul q) = w066001 p * w066001 q :=
  (hL p q).2.2.1

lemma w991038 (p : v107705) (l : ℕ) :
    w066001 (p.v187407 l) = pderiv l (w066001 p) :=
  (hL p p).2.2.2.1 l

lemma w975827 (p : v107705) : p.v450230 = true ↔ w066001 p = 0 :=
  (hL p p).2.2.2.2.1

lemma w748205 {R : Type} [CommRing R] (x : ℕ → R) (p : v107705) :
    p.val x = aeval x (w066001 p) :=
  (hL p p).2.2.2.2.2.1 R x

lemma v281767 (f : MvPolynomial ℕ ℤ) :
    ∃ r : v107705, w066001 r = f ∧ ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support := by
  obtain ⟨r, h1, -, h3⟩ := (hL [] []).2.2.2.2.2.2 f
  exact ⟨r, h1, h3⟩

lemma w748166 (f : MvPolynomial ℕ ℤ) (B : ℕ) (L : List ℕ)
    (hf : ∀ i ∈ f.vars, i < B ∨ i ∈ L) : ∃ r : v107705, w066001 r = f ∧ r.w692196 B L = true := by
  classical
  obtain ⟨r, hr, hm⟩ := v281767 hL f
  refine ⟨r, hr, ?_⟩
  simp only [v107705.w692196, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  intro m w670618 i hi
  refine hf i ((mem_vars_iff_mem_support i).2 ⟨_, hm m w670618, ?_⟩)
  simpa [Multiset.toFinsupp_support] using hi

end Laws

section Reduction

lemma w309600 {K : Type} [Field K] (N L : ℕ) (ξ : ℕ → K)
    (W : MvPolynomial ℕ ℤ) (D p : Fin L → MvPolynomial ℕ ℤ)
    (hD : ∀ d, D d ∈ supported ℤ (Set.Iio N)) (hp : ∀ d, p d ∈ supported ℤ (Set.Iio (N + 1)))
    (w258240 : ∀ d, aeval ξ (D d) ≠ 0) (hW : aeval ξ W = 0)
    (hξ : ∀ d : Fin L, aeval ξ (D d) * ξ (N + 1 + d) = aeval ξ (p d))
    (w441061 : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ξ f = 0 → W ∣ f)
    (q : MvPolynomial ℕ ℤ) (hq : q ∈ supported ℤ (Set.Iio (N + 1 + L))) (w190203 : aeval ξ q = 0) :
    ∃ E : MvPolynomial ℕ ℤ, E ∈ supported ℤ (Set.Iio N) ∧ aeval ξ E ≠ 0 ∧
      E * q ∈ Ideal.span (Set.range
        (Fin.cons W fun d : Fin L => D d * X (N + 1 + d) - p d :
          Fin (L + 1) → MvPolynomial ℕ ℤ)) := by
  classical
  set I := Ideal.span (Set.range
    (Fin.cons W fun d : Fin L => D d * X (N + 1 + d) - p d : Fin (L + 1) → MvPolynomial ℕ ℤ))
  set Δ := ∏ d, D d with hΔ
  have hmem : ∀ d : Fin L, D d * X (N + 1 + d) - p d ∈ I := fun d =>
    Ideal.subset_span ⟨d.succ, by simp⟩
  have w694585 : W ∈ I := Ideal.subset_span ⟨0, by simp⟩
  have hsub : supported ℤ (Set.Iio N) ≤ supported ℤ (Set.Iio (N + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ N))
  have w777573 : Δ ∈ supported ℤ (Set.Iio N) := Subalgebra.prod_mem _ fun d _ => hD d
  have key : ∀ q ∈ supported ℤ (Set.Iio (N + 1 + L)), ∃ k : ℕ,
      ∃ r ∈ supported ℤ (Set.Iio (N + 1)), Δ ^ k * q - r ∈ I := by
    intro q hq
    rw [supported_eq_adjoin_X] at hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      by_cases w187204 : t < N + 1
      · exact ⟨0, X t, X_mem_supported.2 w187204, by simp⟩
      · have ht' : t - (N + 1) < L := by simp only [Set.mem_Iio] at ht; omega
        set d : Fin L := ⟨t - (N + 1), ht'⟩
        have htd : N + 1 + (d : ℕ) = t := by simp [d]; omega
        refine ⟨1, (∏ e ∈ Finset.univ.erase d, D e) * p d,
          Subalgebra.mul_mem _ (hsub (Subalgebra.prod_mem _ fun e _ => hD e)) (hp d), ?_⟩
        have : Δ ^ 1 * X t - (∏ e ∈ Finset.univ.erase d, D e) * p d =
            (∏ e ∈ Finset.univ.erase d, D e) * (D d * X (N + 1 + d) - p d) := by
          rw [htd, pow_one, hΔ, ← Finset.prod_erase_mul _ _ (Finset.mem_univ d)]
          ring
        rw [this]
        exact I.mul_mem_left _ (hmem d)
    | algebraMap z => exact ⟨0, algebraMap ℤ _ z, Subalgebra.algebraMap_mem _ z, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨w456038, r1, hr1, h1⟩ := hx
      obtain ⟨w475049, r2, w367731, h2⟩ := hy
      refine ⟨w456038 + w475049, Δ ^ w475049 * r1 + Δ ^ w456038 * r2, Subalgebra.add_mem _
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hsub w777573) _) hr1)
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hsub w777573) _) w367731), ?_⟩
      have : Δ ^ (w456038 + w475049) * (x + y) - (Δ ^ w475049 * r1 + Δ ^ w456038 * r2) =
          Δ ^ w475049 * (Δ ^ w456038 * x - r1) + Δ ^ w456038 * (Δ ^ w475049 * y - r2) := by ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
    | mul x y _ _ hx hy =>
      obtain ⟨w456038, r1, hr1, h1⟩ := hx
      obtain ⟨w475049, r2, w367731, h2⟩ := hy
      refine ⟨w456038 + w475049, r1 * r2, Subalgebra.mul_mem _ hr1 w367731, ?_⟩
      have : Δ ^ (w456038 + w475049) * (x * y) - r1 * r2 =
          (Δ ^ w475049 * y) * (Δ ^ w456038 * x - r1) + r1 * (Δ ^ w475049 * y - r2) := by ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h2)
  have w759481 : I ≤ RingHom.ker (aeval ξ : MvPolynomial ℕ ℤ →ₐ[ℤ] K).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun d => ?_) i
    · simpa using hW
    · simp [hξ d]
  obtain ⟨k, r, hr, w370123⟩ := key q hq
  have hr0 : aeval ξ r = 0 := by
    have h1 := w759481 w370123
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
      map_pow, w190203, mul_zero, zero_sub, neg_eq_zero] at h1
    exact h1
  obtain ⟨g, hg⟩ := w441061 r hr hr0
  refine ⟨Δ ^ k, Subalgebra.pow_mem _ w777573 k, ?_, ?_⟩
  · rw [map_pow, hΔ, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun d _ => w258240 d)
  · have : Δ ^ k * q = (Δ ^ k * q - r) + W * g := by rw [← hg]; ring
    rw [this]
    exact I.add_mem w370123 (I.mul_mem_right _ w694585)

end Reduction

section w610532

variable {K : Type} [Field K] [CharZero K]

lemma w876982 {ι : Type} (w : ι → K) {c : K} (hc : c ∈ gen w) :
    ∃ s r : MvPolynomial ι ℤ, aeval w s ≠ 0 ∧ aeval w s * c = aeval w r := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, X i, by simp, by simp⟩
  | algebraMap q =>
    refine ⟨C (q.den : ℤ), C q.num, by simp [q.den_nz], ?_⟩
    simp only [map_natCast, map_intCast, eq_intCast]
    rw [show algebraMap ℚ K q = (q : K) from rfl, Rat.cast_def]
    have : (q.den : K) ≠ 0 := by exact_mod_cast q.den_nz
    field_simp
  | add x y _ _ hx hy =>
    obtain ⟨s1, r1, hs1, h1⟩ := hx
    obtain ⟨s2, r2, w344415, h2⟩ := hy
    refine ⟨s1 * s2, s2 * r1 + s1 * r2, by simp [hs1, w344415], ?_⟩
    simp only [map_mul, map_add, ← h1, ← h2]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨s1, r1, hs1, h1⟩ := hx
    obtain ⟨s2, r2, w344415, h2⟩ := hy
    refine ⟨s1 * s2, r1 * r2, by simp [hs1, w344415], ?_⟩
    simp only [map_mul, ← h1, ← h2]
    ring
  | inv x _ hx =>
    obtain ⟨s, r, hs, h⟩ := hx
    by_cases hx0 : x = 0
    · exact ⟨1, 0, by simp, by simp [hx0]⟩
    · have hr : aeval w r ≠ 0 := by rw [← h]; exact mul_ne_zero hs hx0
      refine ⟨r, s, hr, ?_⟩
      rw [← h]
      field_simp

lemma w440555 {ι : Type} (w : ι → K) (S : Finset K) (hS : ∀ c ∈ S, c ∈ gen w) :
    ∃ s : MvPolynomial ι ℤ, aeval w s ≠ 0 ∧ ∀ c ∈ S, ∃ r : MvPolynomial ι ℤ,
      aeval w s * c = aeval w r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert c S w234599 ih =>
    obtain ⟨s, hs, h⟩ := ih fun c' hc' => hS c' (Finset.mem_insert_of_mem hc')
    obtain ⟨s', r', hs', h'⟩ := w876982 w (hS c (Finset.mem_insert_self c S))
    refine ⟨s * s', by simp [hs, hs'], fun c'' w120835 => ?_⟩
    rcases Finset.mem_insert.1 w120835 with rfl | w120835
    · exact ⟨s * r', by simp only [map_mul, ← h']; ring⟩
    · obtain ⟨r, hr⟩ := h c'' w120835
      exact ⟨s' * r, by simp only [map_mul, ← hr]; ring⟩

lemma w374898 {a : ℕ} {σ : Type} (y : Fin a → K) (z : σ → K)
    (F : MvPolynomial σ (gen y)) (s : MvPolynomial (Fin a) ℤ)
    (hs : ∀ m, ∃ r : MvPolynomial (Fin a) ℤ, aeval y s * (F.coeff m : K) = aeval y r) :
    ∃ G : MvPolynomial (Fin a ⊕ σ) ℤ, aeval (Sum.elim y z) G = aeval y s * aeval z F := by
  classical
  choose r hr using hs
  refine ⟨∑ m ∈ F.support, rename Sum.inl (r m) * rename Sum.inr (monomial m 1), ?_⟩
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, map_mul, aeval_rename, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_monomial, ← hr, map_one, one_mul]
  rw [mul_assoc]
  rfl

lemma w073522 {a J : ℕ} (y : Fin a → K) (x z : Fin J → K)
    (hxz : ∀ j, x j * z j = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e : MvPolynomial (Fin a) ℤ, aeval y e ≠ 0 ∧ ∃ g : MvPolynomial (Fin a ⊕ Fin J) ℤ,
      g ∈ Ideal.span (X '' Set.range Sum.inr) ∧ aeval (Sum.elim y z) g = aeval y e := by
  classical
  set A : Subalgebra (gen y) K := Algebra.adjoin (gen y) (Set.range z)
  let w470140 : Fin J → A.toSubring := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have htop : Ideal.span (Set.range w470140) = ⊤ := by
    by_contra w713276
    obtain ⟨O, w287946, hn⟩ := Ideal.image_subset_nonunits_valuationSubring _ w713276
    obtain ⟨j, hj⟩ := hcov O fun c hc => w287946 (A.algebraMap_mem ⟨c, hc⟩)
    have w490566 : z j ∈ O.nonunits := hn ⟨w470140 j, Ideal.subset_span ⟨j, rfl⟩, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff] at w490566
    have w538510 : O.valuation (x j) ≤ 1 := (O.valuation_le_one_iff _).2 hj
    have h1 : O.valuation (x j * z j) = 1 := by rw [hxz j, map_one]
    rw [map_mul] at h1
    have : O.valuation (x j) * O.valuation (z j) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' w538510) w490566
    exact absurd h1 this.ne
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1
    ((Ideal.eq_top_iff_one _).1 htop)
  have w982931 : ∑ j, (c j : K) * z j = 1 := by
    have := congrArg Subtype.val hc
    simpa [w470140] using this
  have hF : ∀ j, ∃ F : MvPolynomial (Fin J) (gen y), aeval z F = (c j : K) := by
    intro j
    have : (c j : K) ∈ Algebra.adjoin (gen y) (Set.range z) := (c j).2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨F, hF⟩ := this
    exact ⟨F, hF⟩
  choose F hF using hF
  set S : Finset K := Finset.univ.biUnion fun j => (F j).support.image fun m => ((F j).coeff m : K)
  obtain ⟨s, hs, hsS⟩ := w440555 y S (by
    intro c hc
    simp only [S, Finset.mem_biUnion, Finset.mem_image] at hc
    obtain ⟨j, -, m, -, rfl⟩ := hc
    exact ((F j).coeff m).2)
  have hG : ∀ j, ∃ G : MvPolynomial (Fin a ⊕ Fin J) ℤ,
      aeval (Sum.elim y z) G = aeval y s * aeval z (F j) := by
    intro j
    refine w374898 y z (F j) s fun m => ?_
    by_cases hm : m ∈ (F j).support
    · exact hsS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    · exact ⟨0, by simp [notMem_support_iff.1 hm]⟩
  choose G hG using hG
  refine ⟨s, hs, ∑ j, X (Sum.inr j) * G j, ?_, ?_⟩
  · exact Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Sum.inr j, ⟨j, rfl⟩, rfl⟩)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inr, hG, hF]
    calc ∑ j, z j * (aeval y s * (c j : K)) = aeval y s * ∑ j, (c j : K) * z j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = aeval y s := by rw [w982931, mul_one]

end w610532

end w439130.V.w052580.w033809
