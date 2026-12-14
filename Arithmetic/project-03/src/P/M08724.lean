module
public import P.M45931

@[expose] public section

noncomputable section
namespace w439130.w250134
open Polynomial w274735
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [CharP K p]

theorem w558522 {G : (w274735 p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (w333576 G) = 0)
    (h1 : aevalAeval x y (derivative (w333576 G)) ≠ 0) :
    ∃ z : w274735 p K, w038842 z = y ∧ (w413962 (algebraMap k K) G).evalEval (w742607 x) z = 0 := by
  have hg : aevalAeval x y (derivative (w333576 G)) ^ p ≠ 0 := pow_ne_zero _ h1
  refine ⟨w198492 y (-aevalAeval x y (w195242 G) / aevalAeval x y (derivative (w333576 G)) ^ p),
    w645122 _ _, w493805 ?_ ?_⟩
  · rw [w264646, w953984, w645122, h0, map_zero]
  · rw [w913369, w645122, w328889, w441189, mul_div_cancel₀ _ hg, add_neg_cancel]

theorem w414047 {G : (w274735 p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (w333576 G) = 0)
    (h1 : aevalAeval x y (derivative (w333576 G)) ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (w274735 p k) A) (M : w794575 p k K A) (z : A),
      M.v929462 = x ∧ M.red z = y ∧ aevalAeval M.coord z G = 0 := by
  obtain ⟨z, w333658, hz⟩ := w558522 h0 h1
  let I : Ideal (w274735 p k)[X][Y] := Ideal.span {G}
  have w669937 : G ∈ I := Ideal.subset_span rfl
  let w304344 : (w274735 p k)[X][Y] →+* K :=
    (aevalAeval x y : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom w038842))
  have w102478 : ∀ Q, w304344 Q = aevalAeval x y (w333576 Q) := fun _ => rfl
  let w066308 : (w274735 p k)[X][Y] ⧸ I →+* K := Ideal.Quotient.lift I w304344 fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, w102478 G, h0, mul_zero]
  let J := RingHom.ker w066308
  have : J.IsPrime := RingHom.ker_isPrime w066308
  have w513829 : ∀ s : J.primeCompl, w066308 s ≠ 0 := fun s => s.2
  let A := Localization.AtPrime J
  let red : A →+* K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := w066308)
    fun s => isUnit_iff_ne_zero.mpr (w513829 s)
  have w418967 : ∀ Q, red (algebraMap _ A (Ideal.Quotient.mk I Q)) = aevalAeval x y (w333576 Q) := fun Q => by
    simp only [red, IsLocalization.lift_eq, w066308, Ideal.Quotient.lift_mk, w102478]
  let f : (w274735 p k)[X][Y] →ₐ[w274735 p k] A :=
    (IsScalarTower.toAlgHom (w274735 p k) ((w274735 p k)[X][Y] ⧸ I) A).comp (Ideal.Quotient.mkₐ _ I)
  have w606310 : ∀ Q, f Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun _ => rfl
  have hf : ∀ Q, aevalAeval (f (C X)) (f X) Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun Q =>
    congrArg (fun g => g Q) ((aevalAevalEquiv (w274735 p k) A).apply_symm_apply f)
  have hG : aevalAeval (f (C X)) (f X) G = 0 := by
    rw [hf, Ideal.Quotient.eq_zero_iff_mem.mpr w669937, map_zero]
  let w390301 : (w274735 p k)[X][Y] →+* w274735 p K :=
    (evalEvalRingHom (w742607 x) z).comp (mapRingHom (mapRingHom (v878620 (algebraMap k K))))
  have w653643 : ∀ Q, w390301 Q = (w413962 (algebraMap k K) Q).evalEval (w742607 x) z := fun _ => rfl
  let w425015 : (w274735 p k)[X][Y] ⧸ I →+* w274735 p K := Ideal.Quotient.lift I w390301 fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, w653643 G, hz, mul_zero]
  have hc0 : ∀ a, w038842 (w425015 a) = w066308 a := fun a => by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [w425015, w066308, Ideal.Quotient.lift_mk, w653643, w102478, w264646, w953984, w333658]
  let hom : A →+* w274735 p K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := w425015)
    fun s => v176407.mpr (by rw [hc0]; exact isUnit_iff_ne_zero.mpr (w513829 s))
  have halg : ∀ l : w274735 p k,
      algebraMap (w274735 p k) A l = algebraMap _ A (Ideal.Quotient.mk I (C (C l))) := fun l => by
    rw [IsScalarTower.algebraMap_apply (w274735 p k) ((w274735 p k)[X][Y] ⧸ I) A]
    rfl
  refine ⟨A, inferInstance, inferInstance,
    { red := red
      coord := f (C X)
      w539188 := fun l => by rw [halg, w418967]; simp [w333576]
      w945283 := fun u hu => by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
        rw [IsLocalization.AtPrime.isUnit_mk'_iff]
        intro ha
        apply hu
        have hs := congrArg red (IsLocalization.mk'_spec A a s)
        simp only [map_mul, red, IsLocalization.lift_eq] at hs
        rw [RingHom.mem_ker.mp ha] at hs
        exact (mul_eq_zero.mp hs).resolve_right (w513829 s)
      w846486 := fun D hD w252782 => hD.w132655 w252782 hG
        (by rw [hf, w418967, w187239]; exact h1) fun u => by
          obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
          obtain ⟨w535769, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨Qs, hQs⟩ := Ideal.Quotient.mk_surjective (s : (w274735 p k)[X][Y] ⧸ I)
          refine ⟨w535769, Qs, ?_, ?_⟩
          · rw [hf, w418967, ← w102478]
            simpa only [← hQs, w066308, Ideal.Quotient.lift_mk] using w513829 s
          · rw [hf, hf, hQs]
            exact IsLocalization.mk'_spec A _ s
      w254683 := ⟨
        { hom := hom
          w312609 := fun u => by
            refine RingHom.congr_fun (IsLocalization.ringHom_ext J.primeCompl (S := A)
              (j := w038842.comp hom) (k := red) ?_) u
            refine RingHom.ext fun a => ?_
            simp only [RingHom.comp_apply, hom, red, IsLocalization.lift_eq, hc0]
          w375067 := fun l => by
            rw [halg]
            simp only [hom, IsLocalization.lift_eq, w425015, Ideal.Quotient.lift_mk, w653643]
            simp [w413962] }⟩ },
    f X, ?_, ?_, hG⟩
  · show red (f (C X)) = x
    rw [w606310, w418967]
    simp [w333576]
  · show red (f X) = y
    rw [w606310, w418967]
    simp [w333576]

end w439130.w250134
