module
public import P.M08589

@[expose] public section

namespace w387988

open Matrix MulAction w387988.w018204

open scoped MatrixGroups Classical

section Count

private lemma w757576 {a b c g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : 3 * b = n) (hc : g * c = n) (hg : 2 ≤ g) (w924906 : 3 ≤ b) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ g ≤ 5 := by
  have w911673 : 6 * c = n + 12 := by omega
  have w444282 : g < 6 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.zero_le c)]
  interval_cases g <;> omega

private lemma w757100 {a b c f g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : f * b = n) (hc : g * c = n) (hf : 2 ≤ f) (hg : 2 ≤ g) (w924906 : 3 ≤ b) (hc3 : 3 ≤ c) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ f ≤ 5 ∧ g ≤ 5 := by
  have w698407 : 3 ≤ f := by
    by_contra h
    have h' : f = 2 := by omega
    subst h'
    omega
  have hg3 : 3 ≤ g := by
    by_contra h
    have h' : g = 2 := by omega
    subst h'
    omega
  rcases (show f = 3 ∨ g = 3 ∨ (4 ≤ f ∧ 4 ≤ g) by omega) with h | h | ⟨w998493, w504046⟩
  · subst h
    obtain ⟨h1, h2⟩ := w757576 hs ha hb hc hg w924906
    exact ⟨h1, by norm_num, h2⟩
  · subst h
    obtain ⟨h1, h2⟩ := w757576 (by omega : a + c + b = n + 2) ha hc hb hf hc3
    exact ⟨h1, h2, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right w998493 (Nat.zero_le b),
      mul_le_mul_of_nonneg_right w504046 (Nat.zero_le c)]

private lemma w621239 {a b c e f g n : ℕ} (hs : a + b + c = n + 2) (ha : e * a = n)
    (hb : f * b = n) (hc : g * c = n) (he : 2 ≤ e) (hf : 2 ≤ f) (hg : 2 ≤ g) (w773225 : 3 ≤ a)
    (w924906 : 3 ≤ b) (hc3 : 3 ≤ c) : (n = 12 ∨ n = 24 ∨ n = 60) ∧ e ≤ 5 ∧ f ≤ 5 ∧ g ≤ 5 := by
  rcases (show e = 2 ∨ f = 2 ∨ g = 2 ∨ (3 ≤ e ∧ 3 ≤ f ∧ 3 ≤ g) by omega) with
    h | h | h | ⟨w166399, w698407, hg3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := w757100 hs ha hb hc hf hg w924906 hc3
    exact ⟨h1, by norm_num, h2, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := w757100 (by omega : b + a + c = n + 2) hb ha hc he hg w773225 hc3
    exact ⟨h1, h2, by norm_num, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := w757100 (by omega : c + a + b = n + 2) hc ha hb he hf w773225 w924906
    exact ⟨h1, h2, h3, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right w166399 (Nat.zero_le a),
      mul_le_mul_of_nonneg_right w698407 (Nat.zero_le b),
      mul_le_mul_of_nonneg_right hg3 (Nat.zero_le c)]

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

private abbrev w625192 (G : Subgroup (GL (Fin 2) (ZMod p))) : Subgroup G :=
  (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G

private lemma w450573 (J : w875754 G) : w625192 G ≤ stabilizer G J :=
  fun g hg =>
    mem_stabilizer_iff.mpr (w250282 g (Subgroup.mem_subgroupOf.mp hg) J)

private lemma w440361 (J : w875754 G) :
    2 ≤ (w625192 G).relIndex (stabilizer G J) := by
  obtain ⟨_, _, h, w739744, w512847, hc⟩ := J.2
  have hmem : (⟨h, w739744⟩ : G) ∈ stabilizer G J :=
    mem_stabilizer_iff.mpr ((w142661 _ _).mpr hc)
  have h1 : (w625192 G).relIndex (stabilizer G J) ≠ 1 := by
    rw [Ne, Subgroup.relIndex_eq_one]
    intro hle
    exact w512847 (Subgroup.mem_subgroupOf.mp (hle hmem))
  have h0 : (w625192 G).relIndex (stabilizer G J) ≠ 0 := by
    have := Subgroup.relIndex_mul_index (w450573 J)
    intro h0
    rw [h0, zero_mul] at this
    exact Subgroup.index_ne_zero_of_finite this.symm
  omega

private lemma w864089 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) :
    Fintype.card (w875754 G) + 2 * (w625192 G).index =
      Fintype.card (orbitRel.Quotient G (w875754 G)) * (w625192 G).index + 2 := by
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (w875754 G)
  have hfix : ∀ g : G, Fintype.card (fixedBy (w875754 G) g) =
      if g ∈ w625192 G then Fintype.card (w875754 G) else 2 := by
    intro g
    split_ifs with hg
    · have : fixedBy (w875754 G) g = Set.univ := by
        ext J
        simp [mem_fixedBy, w250282 g (Subgroup.mem_subgroupOf.mp hg) J]
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, this, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    · exact w304526 hp hG g fun h => hg (Subgroup.mem_subgroupOf.mpr h)
  rw [Finset.sum_congr rfl fun g _ => hfix g, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at hB
  set a := (Finset.univ.filter (· ∈ w625192 G)).card with ha
  set b := (Finset.univ.filter (· ∉ w625192 G)).card with hb
  have hab : a + b = Fintype.card G := Finset.card_filter_add_card_filter_not _
  have hca : Nat.card (w625192 G) = a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hidx := Subgroup.card_mul_index (w625192 G)
  rw [hca, Nat.card_eq_fintype_card, ← hab] at hidx
  rw [← hab] at hB
  have w702062 : 0 < a := by
    rw [← hca]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left w702062
  zify at hB hidx ⊢
  linear_combination hB + (2 - (Fintype.card (orbitRel.Quotient G (w875754 G)) : ℤ)) * hidx

private lemma w912167 : Fintype.card (w875754 G) =
    ∑ ω : orbitRel.Quotient G (w875754 G), (stabilizer G ω.out).index := by
  rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits G (w875754 G)), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [index_stabilizer, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private lemma w299588 (J : w875754 G) :
    (stabilizer G (Quotient.mk (orbitRel G (w875754 G)) J).out).index = (stabilizer G J).index := by
  rw [index_stabilizer, index_stabilizer, orbit_eq_iff.mpr]
  exact orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _))

private lemma w483646 (J : w875754 G) {g : GL (Fin 2) (ZMod p)} (hg : g ∈ G)
    (w513829 : (⟨g, hg⟩ : G) ∈ stabilizer G J) :
    g ^ (w625192 G).relIndex (stabilizer G J) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  set H := stabilizer G J
  set Z' := (w625192 G).subgroupOf H
  have hnorm : Z'.Normal := ⟨fun x hx y => by
    have hx' : ((x : G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) :=
      Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hx)
    have hc : y * x = x * y := by
      apply Subtype.ext
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp hx' _
    rw [hc, mul_inv_cancel_right]
    exact hx⟩
  have := Subgroup.pow_index_mem Z' ⟨⟨g, hg⟩, w513829⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at this
  exact (by simpa using this : g ^ Z'.index ∈ Subgroup.center (GL (Fin 2) (ZMod p)))

private lemma w886157
    (w362383 : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  refine ⟨!![1, 0; 0, -1], by simp [trace_fin_two], by simp [det_fin_two], fun g hg => Or.inl ?_⟩
  obtain ⟨a, ha⟩ := w860091 (w362383 g hg)
  rw [ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

private lemma w356807 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (J : w875754 G)
    (w513829 : (stabilizer G J).index ≤ 2) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  obtain ⟨_, _, h, w739744, w512847, hc⟩ := J.2
  set h' : G := ⟨h, w739744⟩
  obtain ⟨c, hc0, w937357, hfix⟩ := w668046 hp hG h' w512847
  refine ⟨w743334 h.1, w007529 (w991264 hp) _,
    w758485 hp hG w739744 w512847, fun g hg => ?_⟩
  have hnormal : (stabilizer G J).Normal := by
    have h0 : (stabilizer G J).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rcases (show (stabilizer G J).index = 1 ∨ (stabilizer G J).index = 2 by omega) with hi | hi
    · rw [Subgroup.index_eq_one] at hi
      rw [hi]
      infer_instance
    · exact Subgroup.normal_of_index_eq_two hi
  set g' : G := ⟨g, hg⟩
  have hmem : h' ∈ stabilizer G J := mem_stabilizer_iff.mpr ((w142661 h' J).mpr hc)
  have hconj : g'⁻¹ * h' * g'⁻¹⁻¹ ∈ stabilizer G J := hnormal.conj_mem h' hmem g'⁻¹
  have w774790 : h' • (g' • J) = g' • J := by
    have := mem_stabilizer_iff.mp hconj
    rw [inv_inv, mul_smul, mul_smul] at this
    calc h' • g' • J = g' • (g'⁻¹ • h' • g' • J) := by rw [smul_inv_smul]
      _ = g' • J := by rw [this]
  have hJ1 := (hfix J).mp ((w142661 h' J).mpr hc)
  have hJ2 := (hfix (g' • J)).mp w774790
  have key : (g' • J).1 = J.1 ∨ (g' • J).1 = -J.1 := by
    rcases hJ1 with e1 | e1 <;> rcases hJ2 with e2 | e2 <;> simp [e1, e2]
  set A := (w308827 p g).1 with hA
  have hAB : A * (w308827 p g)⁻¹.1 = 1 := (w308827 p g).mul_inv
  have hBA : (w308827 p g)⁻¹.1 * A = 1 := (w308827 p g).inv_mul
  have w997474 : A * J.1 = J.1 * A ∨ A * J.1 = -(J.1 * A) := by
    rcases key with e | e
    · exact Or.inl ((w142661 g' J).mp (Subtype.ext e))
    · right
      rw [w444404] at e
      calc A * J.1 = A * J.1 * (w308827 p g)⁻¹.1 * A := by rw [mul_assoc _ _ A, hBA, mul_one]
        _ = -(J.1 * A) := by rw [e, Matrix.neg_mul]
  set T := w743334 (w308827 p h).1 with hT
  obtain ⟨d, w579870, w213934⟩ : ∃ d : GaloisField p 2, d ≠ 0 ∧ J.1 = d • T := by
    rcases hJ1 with e | e
    · exact ⟨c, hc0, e⟩
    · exact ⟨-c, neg_ne_zero.mpr hc0, by rw [e, neg_smul]⟩
  have hinj : Function.Injective
      (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.map (algebraMap (ZMod p) (GaloisField p 2))) :=
    Matrix.map_injective (algebraMap (ZMod p) (GaloisField p 2)).injective
  have w315479 := w834142 hp h
  rw [w213934, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg] at w997474
  rcases w997474 with e | e
  · left
    apply hinj
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, w315479, ← w226870]
    exact smul_right_injective _ w579870 e
  · right
    apply hinj
    dsimp only
    rw [Matrix.map_neg _ fun a => map_neg _ a, Matrix.map_mul, Matrix.map_mul, w315479, ← w226870]
    exact smul_right_injective _ w579870 e

private lemma w456415 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h0 : G)
    (w275582 : (h0 : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p)))
    (w657095 : ∀ J : w875754 G, 2 < (stabilizer G J).index) :
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  have hrel : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G = (w625192 G).index := rfl
  have w745367 := w864089 hp hG
  have hsum := w912167 (G := G)
  have w615261 : ∀ J : w875754 G, (w625192 G).relIndex (stabilizer G J) * (stabilizer G J).index =
      (w625192 G).index := fun J => Subgroup.relIndex_mul_index (w450573 J)
  obtain ⟨c, _, w937357, _⟩ := w668046 hp hG h0 w275582
  set w847787 : w875754 G := ⟨_, w937357⟩
  have w578897 : 1 ≤ Fintype.card (orbitRel.Quotient G (w875754 G)) :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk _ w847787⟩
  have w169846 : 3 * Fintype.card (orbitRel.Quotient G (w875754 G)) ≤ Fintype.card (w875754 G) := by
    rw [hsum, mul_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ω _ => w657095 ω.out
  have hP2 : 2 * Fintype.card (w875754 G) ≤
      Fintype.card (orbitRel.Quotient G (w875754 G)) * (w625192 G).index := by
    rw [hsum, Finset.mul_sum, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := w615261 ω.out
    have h2 := w440361 ω.out
    nlinarith
  set k := Fintype.card (orbitRel.Quotient G (w875754 G)) with hk
  set n := (w625192 G).index with hn
  have w809222 : k = 3 := by
    have : k ≤ 3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.zero_le n)]
    interval_cases k <;> omega
  obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_univ]; exact w809222 :
      (Finset.univ : Finset (orbitRel.Quotient G (w875754 G))).card = 3)
  have w092377 : Fintype.card (w875754 G) = (stabilizer G x.out).index + (stabilizer G y.out).index +
      (stabilizer G z.out).index := by
    rw [hsum, huniv, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, add_assoc]
  rw [w809222] at w745367
  have hnum := w621239 (by omega) (w615261 x.out) (w615261 y.out) (w615261 z.out)
    (w440361 x.out) (w440361 y.out) (w440361 z.out)
    (w657095 x.out) (w657095 y.out) (w657095 z.out)
  have w337467 : ∀ J : w875754 G, (w625192 G).relIndex (stabilizer G J) ≤ 5 := by
    intro J
    have hmem : Quotient.mk _ J ∈ (Finset.univ : Finset (orbitRel.Quotient G (w875754 G))) :=
      Finset.mem_univ _
    rw [huniv] at hmem
    have w513829 := w615261 J
    have w297183 := w657095 J
    rw [← w299588 J] at w513829 w297183
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e <;> rw [e] at w513829 w297183
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (w513829.trans (w615261 x.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (w513829.trans (w615261 y.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (w513829.trans (w615261 z.out).symm)
      omega
  refine ⟨?_, fun g hg => ?_⟩
  · rw [hrel]
    rcases hnum.1 with h | h | h <;> simp [h]
  · by_cases w455624 : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · exact ⟨1, by simp, by simpa using w455624⟩
    · obtain ⟨c, _, w937357, hfix⟩ := w668046 hp hG ⟨g, hg⟩ w455624
      set J : w875754 G := ⟨_, w937357⟩
      have w513829 : (⟨g, hg⟩ : G) ∈ stabilizer G J := mem_stabilizer_iff.mpr ((hfix J).mpr (Or.inl rfl))
      refine ⟨(w625192 G).relIndex (stabilizer G J),
        Finset.mem_Icc.mpr ⟨by have := w440361 J; omega, w337467 J⟩, ?_⟩
      exact w483646 J hg w513829

end Count

theorem w712542 : w634010 := by
  intro p _ G w729210 w139292
  have hp2 : p ≠ 2 := by omega
  by_cases w362383 : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
  · exact Or.inl (w886157 w362383)
  push Not at w362383
  obtain ⟨h0, w105700, w275582⟩ := w362383
  by_cases w740289 : ∃ J : w875754 G, (stabilizer G J).index ≤ 2
  · obtain ⟨J, w513829⟩ := w740289
    exact Or.inl (w356807 hp2 w139292 J w513829)
  · push Not at w740289
    exact Or.inr (w456415 hp2 w139292 ⟨h0, w105700⟩ w275582 w740289)

end w387988
