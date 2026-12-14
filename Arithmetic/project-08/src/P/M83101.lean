import P.M57609

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961
open w357961.w560388.w779380 (w207321 v080436 w478944 v957874 w340883 w261979)
open w357961.w560388.w846893 (v973332)

section w079728
variable {B : Type} (P : w478944)

private theorem w635289 {ω : v080436 B} (h : ω ∈ P.w682062) (β : B) :
    P.y ω β - P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [w478944.w682062, w478944.w207015, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have w573381 := (h.1 β)
  simp only [w478944.y, w340883] at w573381 ⊢
  constructor <;> linarith [w573381.1, w573381.2]

private theorem w288301 : (P.w682062 : Set (v080436 B)) ⊆ P.w178482 := by
  intro ω h
  simp only [w478944.w682062, w478944.w207015, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩

private theorem w073283 [Finite B] (τ : B → ℝ) (r : ℝ) :
    MeasurableSet {ω : v080436 B | ∀ β, |P.y ω β - τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp P.w880542).sub_const _)) measurable_const

end w079728

variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem w665234 (t : v973332 dep → ℕ) : w404436 p 1 t = ∑ β, w614340 p t β := by
  simp [w404436]

private theorem w658876 [Fact p.Prime] [DecidableEq ι] {n : ℕ} {a e σ : ℝ} (scale : w344962)
    (S : w725681 p dep n a e σ) :
    3 * (Fintype.card (v973332 dep) : ℝ) +
        Fintype.card (v973332 dep) * (v394629 (Fintype.card (v973332 dep)) n a e σ).Δ ≤
      e * (v394629 (Fintype.card (v973332 dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (v973332 dep) : ℝ) * (v394629 (Fintype.card (v973332 dep)) n a e σ).Δ ∧
    (v394629 (Fintype.card (v973332 dep)) n a e σ).N ≤ (v394629 (Fintype.card (v973332 dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, w777271, -, -, w850987, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (v973332 dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR : (v394629 (Fintype.card (v973332 dep)) n a e σ).R = σ ^ 2 := rfl
  have hΔ : 3 ≤ (v394629 (Fintype.card (v973332 dep)) n a e σ).Δ := by linarith
  have hσ : 1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ Fintype.card (v973332 dep))]
  · rw [hR]
    nlinarith

private theorem w897555 {P : w478944} {t : v973332 dep → ℕ} {ω : v080436 (v973332 dep)} (hO : ω ∈ P.w179815)
    (hg : ω ∈ P.w682062) (hω : ∀ β, |P.y ω β - w614340 p t β| ≤ 3) :
    P.N - 3 * Fintype.card (v973332 dep) ≤ w404436 p 1 t := by
  obtain ⟨-, w574403⟩ := hO
  have hsum : P.N ≤ ∑ β, (ω β).2 := by
    rcases w574403 with ⟨β, hβ⟩ | h
    · simp only [w478944.w682062, w478944.w207015, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key : ∑ β, ((ω β).2 - 3) ≤ ∑ β, w614340 p t β := Finset.sum_le_sum fun β _ => by
    linarith [(w635289 P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [w665234]
  linarith

theorem w006023 : w682442 := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨w328243, w241705, w751008⟩ := w658876 scale S
  have he := S.sizes.w938749.1
  set P := v394629 (Fintype.card (v973332 dep)) n a e σ
  have hO : ∀ {t : v973332 dep → ℕ} {ω : v080436 (v973332 dep)}, ω ∈ P.w179815 → ω ∈ P.w682062 →
      (∀ β, |P.y ω β - w614340 p t β| ≤ 3) → (1 - e) * P.N ≤ w404436 p 1 t :=
    fun hO hg hω => by linarith [w897555 (p := p) hO hg hω]
  have w253493 := P.w352401 (B := v973332 dep)
  have w298347 := P.w190127 (B := v973332 dep)
  have w073579 := P.w041753 (B := v973332 dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine S.X.C.w872841 (w253493.diff w073579) w298347
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra w494166
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at w494166
    refine hg ⟨fun β => ⟨(hM β).1, w494166.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [w494166.2]
  · exact S.X.C.w872841 w298347 w253493 Set.inter_subset_left.eventuallyLE
  · refine S.Z.G.v796781 fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine S.X.C.w872841 (w073579.inter (w073283 _ _ _)) w298347
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨w288301 _ hg, .inr ?_⟩)
    have key : ∑ β, (w614340 p t β - (3 + P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(w635289 _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht' : (1 + e) * P.N ≤ ∑ β, w614340 p t β := by
      simpa [w665234] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  · exact (S.Z.L.lift_le _ w298347).trans
      (S.Z.G.w020777 fun t ⟨ω, ⟨w494166, hg⟩, hω⟩ _ => hO w494166 hg hω)
  · intro w γ hw
    have w745081 : MeasurableSet {ω : v080436 (v973332 dep) | γ * P.N ≤ v957874 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (w261979 _ _)
    have w984976 : w185648 S.X.tow207321 P (.c w γ) =
        S.X.C.cell (P.w178482 ∩ {ω | γ * P.N ≤ v957874 0 (fun β => w β.1.1) ω} ∪ P.w179815) := by
      rw [w185648, S.X.w536150, w207321.M, w207321.v129527, ← S.X.C.w391559 _ _ w253493 w745081,
        ← S.X.C.w816944 _ _ (w253493.inter w745081) w298347]
    rw [w984976]
    refine (S.Z.L.lift_le _ ((w253493.inter w745081).union w298347)).trans
      (S.Z.G.w020777 fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | w494166
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, v957874, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key : ∑ β, ((w β.1.1 : ℝ) * (ω β).2 - 3) ≤ ∑ β, (w β.1.1 : ℝ) * w614340 p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0 : (0 : ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1 : (w β.1.1 : ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc : (ω β).2 - 3 ≤ w614340 p t β := by
            linarith [(w635289 _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ w404436 p (fun l => (w l : ℝ)) t
      simp only [w404436]
      nlinarith
    · exact .inr (hO w494166 hg hω)

end w439130.w873140
