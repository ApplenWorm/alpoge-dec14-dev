module
public import P.M53251

@[expose] public section

namespace w439130.v447140.w851393
open MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

private theorem w611992 (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (w439130.v447140.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, w439130.v447140.wt]

private theorem w324784 {w : Fin 2 → ℕ} {d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous w Ψ d) : (w454857 p Ψ).IsWeightedHomogeneous w d := by
  intro m hm
  rw [w454857, coeff_map] at hm
  exact hΨ fun h0 => hm (by rw [h0, map_zero])

private theorem w814287 {w : Fin 2 → ℕ} {φ : w669257 p} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem w766588 {w : Fin 2 → ℕ} {φ : w669257 p} {n : ℕ} (c : w646443 p)
    (h : φ.IsWeightedHomogeneous w n) : (C c * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

private theorem w571069 {a b δ : ℕ} {f : w669257 p} (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) δ) :
    C (a : w646443 p) * (X 0 * pderiv 0 f) + C (b : w646443 p) * (X 1 * pderiv 1 f) = C (δ : w646443 p) * f := by
  have h := hf.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, w439130.v447140.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  simp only [map_natCast]
  linear_combination h

private theorem w591855 {n : ℕ} (h0 : 0 < n) (h : n < p) : (n : w646443 p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (w646443 p) p]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

private theorem w153238 {c : w646443 p} (hc : c ≠ 0) {π f : w669257 p} (h : π ∣ C c * f) : π ∣ f := by
  have e : f = C c⁻¹ * (C c * f) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [e]
  exact dvd_mul_of_dvd_right h _

private theorem w315569 : Prime (X 0 : w669257 p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (w646443 p))
  rw [← finSuccEquiv_X_zero (R := w646443 p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (w646443 p) 1).toMulEquiv).mp h

private theorem w546866 {x y : w669257 p}
    (h : ∀ π : w669257 p, Prime π → π ∣ x → π ∣ y → False) : IsRelPrime x y := by
  intro d hdx hdy
  by_contra hd
  by_cases w579870 : d = 0
  · subst w579870
    exact h _ w315569 (by rw [zero_dvd_iff.1 hdx]; exact dvd_zero _)
      (by rw [zero_dvd_iff.1 hdy]; exact dvd_zero _)
  · obtain ⟨π, hπ, w842573⟩ := WfDvdMonoid.exists_irreducible_factor hd w579870
    exact h π (UniqueFactorizationMonoid.irreducible_iff_prime.1 hπ) (w842573.trans hdx) (w842573.trans hdy)

private theorem w113817 {q : w669257 p} (i : Fin 2) (h : q ∣ pderiv i q) : pderiv i q = 0 := by
  by_contra w579870
  have w190203 : q ≠ 0 := by
    rintro rfl
    exact w579870 (by simp)
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact w579870 hr
  obtain ⟨m, hm⟩ := ne_zero_iff.1 w579870
  have hm1 : m i + 1 ≤ degreeOf i q := by
    rw [coeff_pderiv] at hm
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    exact h3
  have hi : 0 < degreeOf i q := by omega
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' w272399
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp w272399
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  have h1 := degreeOf_mul_eq (n := i) w190203 hr0
  rw [← hr] at h1
  omega

private theorem w510874 {f π : w669257 p} (hf : Squarefree f) (hlt : ∀ m ∈ f.support, ∀ i, m i < p)
    (hπ : Prime π) (h : π ∣ f) (w264725 : ∀ i, π ∣ pderiv i f) : False := by
  obtain ⟨g, rfl⟩ := h
  have hg : ¬ π ∣ g := fun hg => hπ.not_unit (hf π (mul_dvd_mul_left π hg))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (mul_zero π)
  have w452736 := hπ.ne_zero
  have hd : ∀ i, pderiv i π = 0 := by
    intro i
    apply w113817 i
    have hi := w264725 i
    simp only [Derivation.leibniz, smul_eq_mul] at hi
    have : π ∣ g * pderiv i π := (dvd_add_right (dvd_mul_right π _)).1 hi
    exact (hπ.dvd_or_dvd this).resolve_left hg
  have w354342 : ∀ n ∈ π.support, ∀ i, n i = 0 := by
    intro n hn i
    by_contra hni
    have hle : n i ≤ degreeOf i π := monomial_le_degreeOf i hn
    have w795580 : degreeOf i (π * g) = degreeOf i π + degreeOf i g := degreeOf_mul_eq w452736 hg0
    have w030175 : degreeOf i (π * g) < p :=
      (degreeOf_lt_iff (Fact.out : p.Prime).pos).2 fun m hm => hlt m hm i
    have hc : (pderiv i π).coeff (n - Finsupp.single i 1) = 0 := by rw [hd i]; simp
    have hn' : n - Finsupp.single i 1 + Finsupp.single i 1 = n := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [coeff_pderiv, hn'] at hc
    rcases mul_eq_zero.1 hc with h2 | h2
    · exact mem_support_iff.1 hn h2
    · have e : (n - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = n i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have h3 : ((n i : ℕ) : w646443 p) = 0 := by
        rw [← e]
        push_cast
        exact h2
      rw [CharP.cast_eq_zero_iff (w646443 p) p] at h3
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hni) h3
      omega
  have hc : π = C (π.coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · by_contra hc
      apply hm
      ext j
      show (0 : ℕ) = m j
      exact (w354342 m (mem_support_iff.2 hc) j).symm
  have h0 : π.coeff 0 ≠ 0 := fun h0 => w452736 (by rw [hc, h0, map_zero])
  apply hπ.not_unit
  rw [hc]
  exact (Ne.isUnit h0).map C

private theorem w741332 {ℓ f π : w669257 p} (hℓ : ℓ ≠ 0)
    (w795580 : ℓ.totalDegree ≤ 1) (hπ : Prime π) (w876775 : π ∣ ℓ) (w119866 : π ∣ f) : ℓ ∣ f := by
  obtain ⟨u, hu⟩ := w876775
  obtain ⟨g, hg⟩ := w119866
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hℓ hu
  have w237745 := totalDegree_mul_of_isDomain hπ.ne_zero hu0
  rw [← hu] at w237745
  have w842573 : π.totalDegree ≠ 0 := by
    intro h0
    have hc := totalDegree_eq_zero_iff_eq_C.1 h0
    have hc0 : π.coeff 0 ≠ 0 := fun h => hπ.ne_zero (by rw [hc, h, map_zero])
    apply hπ.not_unit
    rw [hc]
    exact (Ne.isUnit hc0).map C
  have hc := totalDegree_eq_zero_iff_eq_C.1 (show u.totalDegree = 0 by omega)
  have hc0 : u.coeff 0 ≠ 0 := fun h => hu0 (by rw [hc, h, map_zero])
  obtain ⟨c, hc', hcu⟩ : ∃ c, c ≠ 0 ∧ u = C c := ⟨_, hc0, hc⟩
  subst hcu
  refine ⟨C c⁻¹ * g, ?_⟩
  rw [hg, hu, mul_assoc, ← mul_assoc (C c), ← C_mul, mul_inv_cancel₀ hc', C_1, one_mul]

private theorem w051238 {f : w669257 p} {δ : ℕ} (hf : f.IsWeightedHomogeneous (w439130.v447140.wt 1 1) δ)
    (w029106 : f ≠ 0) : ∃ g : Polynomial (w646443 p), g ≠ 0 ∧ g.natDegree ≤ δ ∧ ∀ s, g.eval s = eval ![1, s] f := by
  refine ⟨∑ m ∈ f.support, Polynomial.C (f.coeff m) * Polynomial.X ^ (m 1), ?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 w029106
    intro hg
    have h := congrArg (fun g => Polynomial.coeff g (m₀ 1)) hg
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single m₀] at h
    · simp at h
      exact hm₀ h
    · intro m hm w713276
      rw [if_neg, mul_zero]
      intro h1
      apply w713276
      have e1 := hf (mem_support_iff.1 hm)
      have e2 := hf hm₀
      rw [w611992] at e1 e2
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
    · intro h
      exact absurd (mem_support_iff.2 hm₀) h
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have e := hf (mem_support_iff.1 hm)
    rw [w611992] at e
    omega
  · intro s
    rw [eval_eq', Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [Fin.prod_univ_two]

end

theorem w424287 (w908270 : w366460) : w372629 := by
  intro p _ a b δ Φ hD hG hp
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have w619423 := hD.w641148
  have hiso : (w454857 p Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) δ := w324784 hD.iso
  have hsq : Squarefree (w454857 p Φ) := hG.1
  have hF0 : w454857 p Φ ≠ 0 := hsq.ne_zero
  have hlt : ∀ m ∈ (w454857 p Φ).support, ∀ i, m i < p := by
    intro m hm
    have h := hiso (mem_support_iff.1 hm)
    rw [w611992] at h
    have h0 : m 0 ≤ m 0 * a := le_mul_of_one_le_right (Nat.zero_le _) ha
    have h1 : m 1 ≤ m 1 * b := le_mul_of_one_le_right (Nat.zero_le _) hb
    exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hδ : (δ : w646443 p) ≠ 0 := w591855 (by omega) (by omega)
  have hE := w571069 (p := p) hiso
  have hM : ∀ π : w669257 p, Prime π → π ∣ pderiv 0 (w454857 p Φ) → π ∣ pderiv 1 (w454857 p Φ) → False := by
    intro π hπ h0 h1
    have hF : π ∣ w454857 p Φ := w153238 hδ (by
      rw [← hE]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
    exact w510874 hsq hlt hπ hF (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  by_cases hab : a = b
  ·
    have w350689 : a = 1 := by
      have h := hD.w073250
      rw [← hab, Nat.coprime_self] at h
      exact h
    subst w350689
    subst hab
    have w400209 := hE
    simp only [Nat.cast_one, map_one, one_mul] at w400209
    have hw : ∀ l m : ZMod p, (w697402 p l m Φ).IsWeightedHomogeneous (w439130.v447140.wt 1 1) (δ - 1) := by
      intro l m
      have h0 : (pderiv 0 (w454857 p Φ)).IsWeightedHomogeneous (w439130.v447140.wt 1 1) (δ - 1) :=
        w814287 hiso 0
      have h1 : (pderiv 1 (w454857 p Φ)).IsWeightedHomogeneous (w439130.v447140.wt 1 1) (δ - 1) :=
        w814287 hiso 1
      unfold w697402
      exact (w766588 _ h0).add (w766588 _ h1)
    have w926297 : ∀ t : ZMod p, eval ![1, algebraMap (ZMod p) (w646443 p) t] (w454857 p Φ) ≠ 0 →
        ∀ π : w669257 p, Prime π → π ∣ w697402 p 1 t Φ → π ∣ w454857 p Φ → False := by
      intro t w000881 π hπ hg hF
      obtain ⟨s, hs⟩ : ∃ s, algebraMap (ZMod p) (w646443 p) t = s := ⟨_, rfl⟩
      rw [hs] at w000881
      have hg' : w697402 p 1 t Φ = pderiv 0 (w454857 p Φ) + C s * pderiv 1 (w454857 p Φ) := by
        simp only [w697402, map_one, one_mul, hs]
      rw [hg'] at hg
      have e : (C s * X 0 - X 1) * pderiv 1 (w454857 p Φ) =
          X 0 * (pderiv 0 (w454857 p Φ) + C s * pderiv 1 (w454857 p Φ)) - C (δ : w646443 p) * w454857 p Φ := by
        linear_combination (-1 : w669257 p) * w400209
      have h' : π ∣ (C s * X 0 - X 1) * pderiv 1 (w454857 p Φ) := by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hF _)
      rcases hπ.dvd_or_dvd h' with hl | h1
      · have w122429 : (C s * X 0 - X 1 : w669257 p) ≠ 0 := fun h => by
          simpa using congrArg (eval ![0, 1]) h
        have w798715 : (C s * X 0 - X 1 : w669257 p).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
        obtain ⟨G, hG'⟩ := w741332 w122429 w798715 hπ hl hF
        apply w000881
        rw [hG']
        simp
      · have h0 : π ∣ pderiv 0 (w454857 p Φ) := by
          have := dvd_sub hg (dvd_mul_of_dvd_right h1 (C s))
          simpa using this
        exact hM π hπ h0 h1
    obtain ⟨g, hg0, w192123, w735067⟩ := w051238 hiso hF0
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    classical
    let good : ZMod p → Prop := fun t => ∀ π : w669257 p, Prime π → π ∣ w697402 p 1 t Φ → π ∣ w454857 p Φ → False
    have w373821 : (Finset.univ.filter fun t => ¬ good t).card ≤ δ := by
      have hsub : (Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (w646443 p)) ⊆
          g.roots.toFinset := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
        have ht' : ¬ good t := (Finset.mem_filter.1 ht).2
        have hz : eval ![1, algebraMap (ZMod p) (w646443 p) t] (w454857 p Φ) = 0 := by
          by_contra h
          exact ht' (w926297 t h)
        refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hg0).2 ?_)
        show g.eval _ = 0
        rw [w735067]
        exact hz
      calc _ = ((Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (w646443 p))).card :=
            (Finset.card_image_of_injective _ (algebraMap (ZMod p) (w646443 p)).injective).symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ δ := w192123
    have hcard : 1 < (Finset.univ \ Finset.univ.filter fun t => ¬ good t).card := by
      rw [Finset.card_univ_diff, ZMod.card]
      omega
    have hmem : ∀ t ∈ (Finset.univ \ Finset.univ.filter fun t => ¬ good t), good t := by
      intro t ht
      by_contra h
      exact (Finset.mem_sdiff.1 ht).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨t₁, ht₁, t₂, ht₂, w713276⟩ := Finset.one_lt_card.1 hcard
    refine ⟨1, t₁, 1, t₂, δ - 1, δ - 1, by omega, by omega, w546866 (hmem t₁ ht₁),
      Or.inl rfl, hw 1 t₁, w546866 (hmem t₂ ht₂), Or.inl rfl, hw 1 t₂,
      w546866 fun π hπ h₁ h₂ => ?_⟩
    have w378007 : ∀ t : ZMod p, w697402 p 1 t Φ =
        pderiv 0 (w454857 p Φ) + C (algebraMap (ZMod p) (w646443 p) t) * pderiv 1 (w454857 p Φ) := by
      intro t
      simp only [w697402, map_one, one_mul]
    rw [w378007] at h₁ h₂
    have hd : algebraMap (ZMod p) (w646443 p) t₁ - algebraMap (ZMod p) (w646443 p) t₂ ≠ 0 :=
      sub_ne_zero.2 fun h => w713276 ((algebraMap (ZMod p) (w646443 p)).injective h)
    have h1 : π ∣ pderiv 1 (w454857 p Φ) := w153238 hd (by
      have := dvd_sub h₁ h₂
      rw [map_sub, sub_mul]
      convert this using 1
      ring)
    have h0 : π ∣ pderiv 0 (w454857 p Φ) := by
      have := dvd_sub h₁ (dvd_mul_of_dvd_right h1 (C (algebraMap (ZMod p) (w646443 p) t₁)))
      simpa using this
    exact hM π hπ h0 h1
  ·
    have hnot : ¬ (a = 1 ∧ b = 1) := fun h => hab (h.1.trans h.2.symm)
    obtain ⟨w966046, hX1⟩ := hG.2.resolve_left hnot
    have haK : (a : w646443 p) ≠ 0 := w591855 ha (by omega)
    have w791419 : (b : w646443 p) ≠ 0 := w591855 hb (by omega)
    have w499321 : IsRelPrime (pderiv 0 (w454857 p Φ)) (w454857 p Φ) := by
      refine w546866 fun π hπ h0 hF => ?_
      have e : C (b : w646443 p) * (X 1 * pderiv 1 (w454857 p Φ)) =
          C (δ : w646443 p) * w454857 p Φ - C (a : w646443 p) * (X 0 * pderiv 0 (w454857 p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 1 * pderiv 1 (w454857 p Φ) := w153238 w791419 (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hX1 (w741332 (fun h => ?_) (totalDegree_X 1).le hπ hx hF)
        simpa using congrArg (eval ![0, 1]) h
      · exact hM π hπ h0 hx
    have w064738 : IsRelPrime (pderiv 1 (w454857 p Φ)) (w454857 p Φ) := by
      refine w546866 fun π hπ h1 hF => ?_
      have e : C (a : w646443 p) * (X 0 * pderiv 0 (w454857 p Φ)) =
          C (δ : w646443 p) * w454857 p Φ - C (b : w646443 p) * (X 1 * pderiv 1 (w454857 p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 0 * pderiv 0 (w454857 p Φ) := w153238 haK (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine w966046 (w741332 (fun h => ?_) (totalDegree_X 0).le hπ hx hF)
        simpa using congrArg (eval ![1, 0]) h
      · exact hM π hπ hx h1
    have w315174 : w697402 p 1 0 Φ = pderiv 0 (w454857 p Φ) := by
      simp only [w697402, map_one, map_zero, one_mul, zero_mul, add_zero]
    have w657200 : w697402 p 0 1 Φ = pderiv 1 (w454857 p Φ) := by
      simp only [w697402, map_one, map_zero, one_mul, zero_mul, zero_add]
    refine ⟨1, 0, 0, 1, δ - a, δ - b, by omega, by omega, ?_, Or.inr (by simp), ?_, ?_, Or.inr (by simp),
      ?_, ?_⟩
    · rw [w315174]; exact w499321
    · rw [w315174]; exact w814287 hiso 0
    · rw [w657200]; exact w064738
    · rw [w657200]; exact w814287 hiso 1
    · rw [w315174, w657200]
      exact w546866 hM

end w439130.v447140.w851393
