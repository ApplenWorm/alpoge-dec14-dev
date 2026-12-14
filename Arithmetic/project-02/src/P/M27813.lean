module
public import P.M76085
public import P.M72385
public import P.M63384

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem Frame.w786743 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.v024771 y) (P : F[X][Y]) : η.v024771 (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (hy.pow n)
    have hmem : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin F {η.T}))

theorem Frame.v024771.w165018 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {η : Frame F K} {y : K} {G : F[X][Y]} (h : w309741 η.T y G) {u : K} (hu : η.v024771 u) :
    ∃ N : F[X][Y], N.degree < G.natDegree ∧ aevalAeval η.T y N = u * aevalAeval η.T y (derivative G) := by
  have hy : η.v024771 y := Frame.v063466.2 ⟨G, h.monic, h.aeval_eq_zero⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Algebra.IsSeparable F⟮η.T⟯ K := Algebra.IsSeparable.of_integral _ _
  have key := w237864 (K := F⟮η.T⟯) h.w547952 u
  rw [h.v980292, h.monic.natDegree_map] at key
  have hw : ∀ j, η.v024771 (u * aevalAeval η.T y (w365766 G j)) := fun j =>
    IsIntegral.mul hu (Frame.w786743 hy _)
  refine ⟨∑ j ∈ Finset.range G.natDegree,
    monomial j (η.w021049 (u * aevalAeval η.T y (w365766 G j))), ?_, ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact coeff_monomial_of_ne _ (by omega)
  · rw [← w010648 η.T y (derivative G), ← derivative_map, key, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w192430, w010648, Frame.v024771.w412264 (hw j),
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    congr 1
    rw [← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]

private theorem w475689 {F K : Type} [Field F] [Field K] [Algebra F K] {x : K}
    (hx : Transcendental F x) : Function.Injective (aeval (R := F) (AdjoinSimple.gen F x)) := by
  refine Function.Injective.of_comp (f := algebraMap F⟮x⟯ K) ?_
  convert transcendental_iff_injective.1 hx using 1
  ext p
  rw [Function.comp_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e) (A B : s.σ.Γ)

private theorem w342427 (c : s.σ.Γ) : w309741 (C.w940468 c) (C.w225255 c) (C.G c) :=
  (C.w400542 c).w342427

private theorem w244671 (c : s.σ.Γ) : (C.G c).natDegree = s.σ.w095456 :=
  (C.w400542 c).v416253 s.σ.two_le

theorem w260778 (j : Fin 3) :
    ∃ N, C.w169129 A N (C.w975593 A B j * C.v969489 A) ∧ w856334 s.σ.w095456 N := by
  have hB : w788771 _ _ _ := C.w400542 B
  have hs : w816767 e (la B) j ∈ X.w404988 4 := hB.mem j
  obtain ⟨N, hN, hT, he⟩ := (C.w400542 A).w127794 s.σ.two_le hs
  exact ⟨N, ⟨hN, he.symm⟩, hT⟩

theorem w169129.v633342 {N N' : X.F[X][Y]} {u : X.K} (h : C.w169129 A N u)
    (h' : C.w169129 A N' u) : N = N' := by
  refine sub_eq_zero.1 ((C.w342427 A).w135402 ?_ (by rw [map_sub, h.eq, h'.eq, sub_self]))
  rw [C.w244671 A]
  exact (degree_sub_le _ _).trans_lt (max_lt h.degree_lt h'.degree_lt)

theorem w612811 (N : X.F[X][Y]) :
    C.w169129 A (N %ₘ C.G A) (aevalAeval (C.w940468 A) (C.w225255 A) N) := by
  have hp := C.w342427 A
  refine ⟨?_, ?_⟩
  · rw [← C.w244671 A]
    exact (degree_modByMonic_lt N hp.monic).trans_eq (degree_eq_natDegree hp.monic.ne_zero)
  · conv_rhs => rw [← modByMonic_add_div N (C.G A)]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]

theorem w434100 : algebraMap X.K X.L (C.w167766 A B) =
    w984198 (fun i => algebraMap X.K X.L (w816767 e (la B) i))
      ((C.G B).map (mapRingHom (algebraMap X.F X.v911682))) /
        algebraMap X.K X.L (w816767 e (la A) 0) ^ s.σ.w095456 := by
  rw [w984198, natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.v911682).injective),
    C.w244671 B, derivative_map, v760493.w813183, w125730, w949413, ← map_div₀, ← map_div₀,
    ← v760493.w381020, w167766, w975593, map_mul, map_pow, map_div₀, div_pow,
    div_mul_eq_mul_div]
  rfl

theorem w933101 : (C.v761929 (.inl A)).v702672 s.σ.w095456 (C.w167766 A B) := by
  refine Frame.w418707 X.v911682 X.L fun P => ?_
  have hA : w788771 _ _ _ := C.w400542 A
  have hB : w788771 _ _ _ := C.w400542 B
  have hmem := hB.w600727
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.v911682).injective),
    C.w244671 B] at hmem
  have h2 := (hA.w115947 s.σ.w095456 _).1 hmem
  rw [← C.w434100 A B, w125730, ← map_div₀] at h2
  change algebraMap X.K X.L (C.w167766 A B) ∈
    w169090 ((s.σ.w095456 : ℤ) • (w269440 X.v911682 (algebraMap X.K X.L (C.v761929 (.inl A)).T))⁻) at h2
  set a := P.v121985 (algebraMap X.K X.L (C.v761929 (.inl A)).T)
  have w159613 : min 0 a = -max (-a) 0 := by omega
  rcases eq_or_ne (algebraMap X.K X.L (C.w167766 A B)) 0 with h0 | h0
  · rw [h0, v921748.v121985, map_zero, WithZero.log_zero, neg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (min_le_left _ _)
  · have h3 := (w904456 h0).1 h2 P
    rw [Finsupp.smul_apply, smul_eq_mul, negPart_def, Finsupp.sup_apply, Finsupp.neg_apply,
      Finsupp.zero_apply, w042603] at h3
    rw [w159613]
    linarith

theorem w837271 {N : X.F[X][Y]} (hN : C.w169129 A N (C.w167766 A B * C.v969489 A)) :
    (-1) ^ s.σ.w095456 * (C.w791278 A B).coeff 0 * C.w739387 A =
      resultant (C.G A) N s.σ.w095456 s.σ.w095456 := by
  have hp := C.w342427 A
  have hreg : (C.v761929 (.inl A)).v024771 (C.w167766 A B) := (C.w933101 A B).1
  have w795580 : (C.v761929 (.inl A)).v838020 = s.σ.w095456 := by
    rw [w658001, w119141.w044206, Sum.elim_inl, mul_one]
  have hnorm : Algebra.norm X.F⟮C.w940468 A⟯ (C.w167766 A B) =
      (-1) ^ s.σ.w095456 * aeval (AdjoinSimple.gen X.F (C.w940468 A)) ((C.w791278 A B).coeff 0) := by
    have := hreg.v812545
    rw [w795580] at this
    exact this
  have hres := hp.w842894 N (natDegree_le_of_degree_le hN.degree_lt.le)
  have hdisc := hp.w842894 (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.w244671 A] at hres hdisc
  rw [hN.eq, map_mul, hnorm] at hres
  apply w475689 hp.transcendental
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hres]
  rw [← hdisc]
  rfl

theorem w154907 : C.w739387 A ≠ 0 := by
  intro h0
  have hp := C.w342427 A
  have := hp.v245173
  have hdisc := hp.w842894 (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.w244671 A] at hdisc
  change aeval _ (C.w739387 A) = _ at hdisc
  rw [h0, map_zero] at hdisc
  exact Algebra.norm_ne_zero_iff.2 (C.w400542 A).v915263.2.1 hdisc.symm

end w433795

end w439130.w250134
