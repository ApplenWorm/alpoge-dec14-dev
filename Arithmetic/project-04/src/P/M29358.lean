module
public import P.M39924
public import P.M62728

@[expose] public section

namespace w387988.v622112


open w351061 IsDedekindDomain NumberField Real Module
open scoped Classical

section Helpers

variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M] [Algebra L M]

omit [NumberField L] [NumberField M] in
private lemma w594356 (w' : HeightOneSpectrum (𝓞 M)) (w : HeightOneSpectrum (𝓞 L)) :
    w262961 w' w ↔ w'.asIdeal.LiesOver w.asIdeal := by
  rw [Ideal.liesOver_iff, Ideal.under_def, eq_comm]
  rfl

private lemma w650201 (w : HeightOneSpectrum (𝓞 L)) :
    {w' : HeightOneSpectrum (𝓞 M) | w262961 w' w}.Finite := by
  refine ((IsDedekindDomain.primesOver_finite w.asIdeal (𝓞 M)).preimage
    (f := HeightOneSpectrum.asIdeal) fun a _ b _ h => HeightOneSpectrum.ext h).subset ?_
  intro w' hw'
  exact ⟨w'.isPrime, (w594356 w' w).mp hw'⟩

private lemma w555325 (w : HeightOneSpectrum (𝓞 L)) (c : ℝ) :
    (∑ᶠ w' : HeightOneSpectrum (𝓞 M), if w262961 w' w then
        c * ((w191320 (F := L) w' : ℝ) * log (Ideal.absNorm w'.asIdeal)) else 0) =
      c * (finrank L M * log (Ideal.absNorm w.asIdeal)) := by
  have hS := w650201 (M := M) w
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset) _ (Function.support_subset_iff'.mpr
    fun w' hw' => by
      have h' : ¬ w262961 w' w := fun h'' => hw' (by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact h'')
      simp [h'])]
  rw [Finset.sum_ite_of_true (p := fun w' => w262961 w' w) fun w' hw' => (Set.Finite.mem_toFinset hS).mp hw', ← Finset.mul_sum]
  congr 1
  let emb : HeightOneSpectrum (𝓞 M) ↪ Ideal (𝓞 M) :=
    ⟨HeightOneSpectrum.asIdeal, fun a b h => HeightOneSpectrum.ext h⟩
  have hmem : ∀ I, I ∈ hS.toFinset.map emb ↔ I ∈ w.asIdeal.primesOver (𝓞 M) := by
    intro I
    simp only [Finset.mem_map, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w', hw', rfl⟩
      exact ⟨w'.isPrime, (w594356 w' w).mp hw'⟩
    · rintro ⟨hI, hlo⟩
      refine ⟨⟨I, hI, Ideal.ne_bot_of_mem_primesOver w.ne_bot ⟨hI, hlo⟩⟩, ?_, rfl⟩
      exact (w594356 _ w).mpr hlo
  have hsum : ∑ I ∈ hS.toFinset.map emb,
      ((I.ramificationIdx (𝓞 L) : ℕ) : ℝ) * log (Ideal.absNorm I) =
      ∑ w' ∈ hS.toFinset, ((w'.asIdeal.ramificationIdx (𝓞 L) : ℕ) : ℝ) *
        log (Ideal.absNorm w'.asIdeal) :=
    Finset.sum_map _ _ _
  simp only [w191320]
  rw [← hsum, Finset.sum_subtype _ hmem]
  have w771404 := Ideal.sum_ramification_inertia_eq_finrank w.asIdeal (𝓞 M)
  rw [← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 M) M] at w771404
  have w220495 : ∀ q : w.asIdeal.primesOver (𝓞 M),
      ((q.1.ramificationIdx (𝓞 L) : ℕ) : ℝ) * log (Ideal.absNorm q.1) =
        ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          log (Ideal.absNorm w.asIdeal) := by
    intro q
    have := q.2.1
    have := q.2.2
    rw [← Ideal.absNorm_pow_inertiaDeg w.asIdeal q.1, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun q _ => w220495 q, ← Finset.sum_mul, ← Nat.cast_sum]
  congr 2

end Helpers

theorem w631312 {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ) :
    (∑ᶠ w' : HeightOneSpectrum (𝓞 M), (∑ w ∈ Z, if w262961 w' w then
        g w * w191320 (F := L) w' else 0) * log (Ideal.absNorm w'.asIdeal)) /
      finrank ℚ M = (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L := by
  have w220495 : ∀ w' : HeightOneSpectrum (𝓞 M),
      (∑ w ∈ Z, if w262961 w' w then g w * w191320 (F := L) w' else 0) *
          log (Ideal.absNorm w'.asIdeal) =
        ∑ w ∈ Z, if w262961 w' w then
          g w * ((w191320 (F := L) w' : ℝ) * log (Ideal.absNorm w'.asIdeal)) else 0 := by
    intro w'
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  simp_rw [w220495]
  rw [← sum_finsum_comm Z (fun (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 M)) => if w262961 w' w then
      g w * ((w191320 (F := L) w' : ℝ) * log (Ideal.absNorm w'.asIdeal)) else 0)]
  swap
  · intro w _
    show (Function.support _).Finite
    refine (w650201 (M := M) w).subset fun w' hw' => ?_
    by_contra h
    exact hw' (by simp [show ¬ w262961 w' w from h])
  simp_rw [w555325]
  have w944725 : (finrank L M : ℝ) ≠ 0 := by
    have : 0 < finrank L M := Module.finrank_pos
    positivity
  have hL : (finrank ℚ L : ℝ) ≠ 0 := by
    have : 0 < finrank ℚ L := Module.finrank_pos
    positivity
  rw [← Module.finrank_mul_finrank ℚ L M, Nat.cast_mul]
  field_simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

end w387988.v622112
