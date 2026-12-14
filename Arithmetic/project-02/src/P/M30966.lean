import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w383732
open MvPolynomial

section
variable {A : Type} [CommRing A]

def w063158 (f : MvPolynomial (Fin 2) A) : Algebra.Presentation A (w364763 f) (Fin 2) (Fin 1) where
  __ := Algebra.Generators.naive (I := Ideal.span {f})
  relation := ![f]
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_naive]
    simp

theorem w223770 (f p : MvPolynomial (Fin 2) A) :
    aeval (w063158 f).val p = Ideal.Quotient.mk (Ideal.span {f}) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_unique (Ideal.Quotient.mkₐ A (Ideal.span {f}))]
  rfl

theorem w864414 (f p : MvPolynomial (Fin 2) A) :
    w094155 (w063158 f).relation p = pderiv 0 p * pderiv 1 f - pderiv 1 p * pderiv 0 f := by
  simp [w094155, Matrix.det_fin_two, w063158]

end

section
variable {A : Type} [CommRing A]

abbrev w883028 (a : A) : MvPolynomial (Fin 2) A :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a

def v245830 (a : A) : w364763 (w883028 a) →ₐ[A] A ⧸ Ideal.span {a} :=
  Ideal.Quotient.liftₐ _ (aeval fun _ => 0) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp

theorem w794427 (a : A) (p : MvPolynomial (Fin 2) A) :
    v245830 a (Ideal.Quotient.mk _ p) = aeval (fun _ => 0) p := rfl

theorem v272779 (w513829 : w062785) (a : A) :
    ∃ δ : Derivation A (w364763 (w883028 a)) (w364763 (w883028 a)), w251316 δ ∧ w300133 δ ∧
      (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a) := by
  obtain ⟨δ, hδ⟩ := w513829 A (w364763 (w883028 a)) 1 (w063158 (w883028 a))
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * MvPolynomial.X 0 - pderiv 1 p * MvPolynomial.X 1) := by
    intro p
    have := hδ p
    rw [w223770, w223770, w864414] at this
    rw [this]
    simp
  have hx : ∀ i, Ideal.Quotient.mk _ (MvPolynomial.X i) ∈ Ideal.span (Set.range δ) := by
    have h0 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), rfl⟩
    have h1 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), rfl⟩
    rw [key] at h0 h1
    have w860464 := (Ideal.span (Set.range δ)).neg_mem h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using w860464
  refine ⟨δ, ⟨1, w063158 (w883028 a), hδ⟩, ?_, ?_⟩
  · have hcomp : (Ideal.Quotient.mkₐ A (Ideal.span (Set.range δ))).comp
        (Ideal.Quotient.mkₐ A (Ideal.span {w883028 a})) =
        (Algebra.ofId A _).comp (aeval fun _ => (0 : A)) := by
      ext i
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hx i
    refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId A _) ?_
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨aeval (fun _ => (0 : A)) p, (AlgHom.congr_fun hcomp p).symm⟩
  · constructor
    · intro h
      have hle : Ideal.span (Set.range δ) ≤ RingHom.ker (v245830 a).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨b, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [SetLike.mem_coe, RingHom.mem_ker, key]
        change v245830 a _ = 0
        rw [w794427]
        simp
      have h1 := hle (h ▸ Submodule.mem_top : (1 : w364763 (w883028 a)) ∈ Ideal.span (Set.range δ))
      rw [RingHom.mem_ker, map_one] at h1
      rw [← Ideal.span_singleton_eq_top, ← Ideal.Quotient.zero_eq_one_iff, h1]
    · intro hu
      apply Ideal.eq_top_of_isUnit_mem _ (hx 0)
      have hm : Ideal.Quotient.mk (Ideal.span {w883028 a}) (MvPolynomial.X 0) *
          Ideal.Quotient.mk _ (MvPolynomial.X 1) = Ideal.Quotient.mk _ (MvPolynomial.C a) := by
        rw [← map_mul, Ideal.Quotient.eq]
        exact Ideal.subset_span rfl
      have hu' := hu.map ((Ideal.Quotient.mk (Ideal.span {w883028 a})).comp MvPolynomial.C)
      rw [RingHom.comp_apply, ← hm] at hu'
      exact isUnit_of_mul_isUnit_left hu'
end

section

abbrev w948850 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3

def v757872 (c : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] DualNumber ℚ := aeval ![0, c • DualNumber.eps]

theorem w977054 (c : ℚ) : (c • DualNumber.eps : DualNumber ℚ) ^ 2 = 0 := by
  rw [sq, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]

theorem w618025 (c : ℚ) : v757872 c (MvPolynomial.X 1) = c • DualNumber.eps := by
  simp [v757872]

theorem w672716 (c : ℚ) : v757872 c w948850 = 0 := by
  simp [v757872, w948850, pow_succ]

theorem w682997 (c : ℚ) : v757872 c (pderiv 0 w948850) = 0 := by
  simp [v757872, w948850]

theorem w383985 (c : ℚ) : v757872 c (pderiv 1 w948850) = 0 := by
  simp [v757872, w948850, w977054]

def w521933 (c : ℚ) : w364763 w948850 →ₐ[ℚ] DualNumber ℚ :=
  Ideal.Quotient.liftₐ _ (v757872 c) fun x hx => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, w672716, mul_zero]

theorem w374555 (c : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    w521933 c (Ideal.Quotient.mk _ p) = v757872 c p := rfl

theorem w013419 (w513829 : w062785) :
    ∃ δ : Derivation ℚ (w364763 w948850) (w364763 w948850), w251316 δ ∧ ¬ w300133 δ := by
  obtain ⟨δ, hδ⟩ := w513829 ℚ (w364763 w948850) 1 (w063158 w948850)
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * pderiv 1 w948850 - pderiv 1 p * pderiv 0 w948850) := by
    intro p
    have := hδ p
    rw [w223770, w223770, w864414] at this
    exact this
  refine ⟨δ, ⟨1, w063158 w948850, hδ⟩, fun hN => ?_⟩
  have hle : ∀ c, Ideal.span (Set.range δ) ≤ RingHom.ker (w521933 c).toRingHom := by
    intro c
    rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [SetLike.mem_coe, RingHom.mem_ker, key]
    change w521933 c _ = 0
    rw [w374555, map_sub, map_mul, map_mul, w682997, w383985, mul_zero, mul_zero, sub_zero]
  let g : ℚ → (w364763 w948850 ⧸ Ideal.span (Set.range δ)) →ₐ[ℚ] DualNumber ℚ := fun c =>
    Ideal.Quotient.liftₐ _ (w521933 c) fun x hx => hle c hx
  let I : Ideal (DualNumber ℚ) := Ideal.span {DualNumber.eps}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot]⟩
  have hmem : ∀ c : ℚ, c • DualNumber.eps ∈ I := fun c => by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hcomp : (Ideal.Quotient.mkₐ ℚ I).comp (v757872 1) = (Ideal.Quotient.mkₐ ℚ I).comp (v757872 2) := by
    ext i
    fin_cases i
    · simp [v757872]
    · change Ideal.Quotient.mk I (v757872 1 (MvPolynomial.X 1)) =
        Ideal.Quotient.mk I (v757872 2 (MvPolynomial.X 1))
      rw [w618025, w618025, Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 1),
        Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 2)]
  have : Algebra.FormallyUnramified ℚ (w364763 w948850 ⧸ Ideal.span (Set.range δ)) := hN
  have heq : g 1 = g 2 := by
    refine Algebra.FormallyUnramified.ext (I := I) hI fun z => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact AlgHom.congr_fun hcomp p
  have h12 := congrArg TrivSqZeroExt.snd
    (AlgHom.congr_fun heq (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X 1))))
  change TrivSqZeroExt.snd (v757872 1 (MvPolynomial.X 1)) =
    TrivSqZeroExt.snd (v757872 2 (MvPolynomial.X 1))
    at h12
  rw [w618025, w618025] at h12
  norm_num at h12

end
end w383732

theorem w383732 : w777837 := by
  intro _ w513829
  refine ⟨fun A _ a f hf => ?_, fun f hf => ?_⟩
  · subst hf
    exact w383732.v272779 w513829 a
  · subst hf
    exact w383732.w013419 w513829

end w439130.w285463.v861911
