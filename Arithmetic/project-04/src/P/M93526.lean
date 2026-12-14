import P.M61363
import P.M19806
import P.M63188
import P.M93259
import P.M57925
import P.M29645

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194

variable {N n : ℕ}

private lemma w105224 (C : Cone N n) : IsCompact {y ∈ C.w715738 | w142498 y = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have w181343 : {y ∈ C.w715738 | w142498 y = 1} =
        {y | w142498 y = 1} ∩ ⋂ j, {y | MvPolynomial.eval y (C.eqn j) = 0} := by
      ext y
      simp only [Cone.w715738, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨⟨-, h⟩, h1⟩
        exact ⟨h1, h⟩
      · rintro ⟨h1, h⟩
        refine ⟨⟨?_, h⟩, h1⟩
        rintro rfl
        simp [w142498] at h1
    rw [w181343]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    unfold w142498
    fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : v506607 N)) (r := 1)).subset ?_
    rintro y ⟨-, h1⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : ‖y i‖ ^ 2 ≤ w142498 y :=
      Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (y i)]

private lemma w550446 (C : Cone N n) (y V : v506607 N) :
    C.v864413 y V ↔ V ∈ LinearMap.ker (Matrix.of fun j => w466165 (C.eqn j) y).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  rfl

private lemma w616867 (C : Cone N n) {y : v506607 N} (hy : y ∈ C.w715738) (c : ℂ) (hc : c ≠ 0) :
    c • y ∈ C.w715738 ∧ ∀ V, C.v864413 y V → C.v864413 (c • y) V := by
  refine ⟨⟨smul_ne_zero hc hy.1, fun j => ?_⟩, fun V hV j => ?_⟩
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [w503190.v565175 he, hy.2 j, mul_zero]
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [w503190.w562314 he, smul_dotProduct, hV j, smul_zero]

private lemma w860869 (C : Cone N n) {y : v506607 N} (hy : y ∈ C.w715738) : C.v864413 y y := fun j => by
  obtain ⟨e, he⟩ := C.homogeneous j
  rw [w503190.w956447 he, hy.2 j, mul_zero]

private lemma w911203 (C : Cone N n) {y : v506607 N} (hy : y ∈ C.w715738) :
    ∃ V : Fin n → v506607 N, C.w012146 y (Fin.cons y V) := by
  set T := LinearMap.ker (Matrix.of fun j => w466165 (C.eqn j) y).mulVecLin with hT
  have hyT : y ∈ T := (w550446 C y y).1 (w860869 C hy)
  have hfin : Module.finrank ℂ T = n + 1 := v385816.w329820 C hy
  have key : ∀ k ≤ n, ∃ v : Fin (k + 1) → T, LinearIndependent ℂ v ∧ v 0 = ⟨y, hyT⟩ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => ⟨y, hyT⟩, ?_, rfl⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.2 fun h => hy.1 (congrArg Subtype.val h)
    | succ k ih =>
      obtain ⟨v, w573381, h0⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank w573381 (by rw [hfin]; omega)
      refine ⟨Fin.snoc v x, hx, ?_⟩
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
  obtain ⟨v, w573381, h0⟩ := key n le_rfl
  refine ⟨fun j => (v j.succ : v506607 N), hy, fun a => ?_, ?_⟩
  · refine (w550446 C y _).2 ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · exact hyT
    · exact (v j.succ).2
  · have hcons : (Fin.cons y fun j => (v j.succ : v506607 N) : Fin (n + 1) → v506607 N) = T.subtype ∘ v := by
      ext1 a
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [h0]
      · simp
    rw [hcons]
    exact w573381.map' T.subtype T.ker_subtype

private lemma w431324 (C : Cone N n) {y : v506607 N} (hy : y ∈ C.w715738) (B : Fin (n + 1) → v506607 N)
    (hB : C.w012146 y B) (V : v506607 N) (hV : C.v864413 y V) : V ∈ Submodule.span ℂ (Set.range B) := by
  have hle : Submodule.span ℂ (Set.range B) ≤ LinearMap.ker (Matrix.of fun j => w466165 (C.eqn j) y).mulVecLin :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (w550446 C y _).1 (hB.2.1 a))
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hB.2.2, Fintype.card_fin, v385816.w329820 C hy])
  rw [heq]
  exact (w550446 C y V).1 hV

theorem w355581 : w889430 := by
  intro N n C
  refine ⟨w105224 C, w236977.w929096 C, fun y hy =>
    ⟨w616867 C hy, w911203 C hy, fun B hB V hV => w431324 C hy B hB V hV,
      fun V hV => w662324.w606898 C V hV, ?_⟩⟩
  intro χ t₀ hχ h0 hF
  subst h0
  exact v290240.w520406 C χ t₀ hχ hF

end w439130.w772194
