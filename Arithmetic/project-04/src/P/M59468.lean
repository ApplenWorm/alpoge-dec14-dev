module
public import P.M27534

public section

namespace w439130.w611278

open NumberField

private lemma w382592 {A : Type*} [CommRing A] [IsDedekindDomain A]
    {w : Ideal A} {j : ℕ} {a : A} (ha : a ∈ w ^ j) (ha' : a ∉ w ^ (j + 1)) :
    ∃ J : Ideal A, ¬ J ≤ w ∧ Ideal.span {a} = w ^ j * J := by
  have hdvd : w ^ j ∣ Ideal.span {a} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  obtain ⟨J, w513829⟩ := hdvd
  refine ⟨J, fun w607588 => ha' ?_, w513829⟩
  have hle : Ideal.span {a} ≤ w ^ (j + 1) := by
    rw [w513829, pow_succ]
    exact Ideal.mul_mono_right w607588
  exact (Ideal.span_singleton_le_iff_mem _).mp hle

theorem w808258 : w866043 := by
  intro F L _ _ _ _ _ P _ hP j m hm hm'
  set w := P.under (𝓞 F)
  have hw0 : w ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have hw1 : w ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  obtain ⟨a, ha, ha'⟩ :=
    SetLike.exists_of_lt (Ideal.pow_right_strictAnti w hw0 hw1 (Nat.lt_succ_self j))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha' (Ideal.zero_mem _)
  obtain ⟨J, w607588, w513829⟩ := w382592 ha ha'
  obtain ⟨I₀, hI₀⟩ := hm
  have w917304 : ¬ I₀ ≤ P := by
    intro h
    apply hm'
    rw [hI₀, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr h)
  have hJP : ¬ J.map (algebraMap (𝓞 F) (𝓞 L)) ≤ P := by
    intro h
    exact w607588 (Ideal.map_le_iff_le_comap.mp h)
  refine ⟨a, ha0, ha, I₀ * J.map (algebraMap (𝓞 F) (𝓞 L)), ?_, ?_⟩
  · intro h
    rcases (Ideal.IsPrime.mul_le inferInstance).mp h with h | h
    · exact w917304 h
    · exact hJP h
  · have := congrArg (Ideal.map (algebraMap (𝓞 F) (𝓞 L))) w513829
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul, hI₀, mul_assoc] at this
    exact this

end w439130.w611278
