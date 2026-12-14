import P.M03869
import P.M73250

noncomputable section

namespace w439130.w893729.v084879

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

namespace w419576

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem v925866 {N : v752461 L t} {b b' : w267866 L t} (h : w267866.w694117 N b b') :
    b.v791575 N = b'.v791575 N := by
  unfold w267866.v791575
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem v485831 {m : ℕ} (hm : 0 < m) (hc : IsAlgClosed Ω) (ψ : w267866 L t → ℝ) (a₀ : Ω)
    (ha₀ : a₀ ≠ 0) (h : ∀ b : w267866 L t, 0 ≤ m * ψ b + w553964 (b.1 a₀)) :
    ∃ a : Ω, a ≠ 0 ∧ ∀ b : w267866 L t, 0 ≤ ψ b + w553964 (b.1 a) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq a₀ hm
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    exact ha₀ (by rw [← ha, zero_pow hm.ne'])
  · have h1 := h b
    rw [← ha, map_pow, w814998] at h1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h2 : 0 ≤ (m : ℝ) * (ψ b + w553964 (b.1 a)) := by rw [mul_add]; exact h1
    by_contra hneg
    have := mul_neg_of_pos_of_neg hm' (not_le.1 hneg)
    linarith

end w419576

theorem w419576 : w386212 := by
  intro k L Ω _ _ _ t h ψ hψ w850081
  classical
  have hM := k.w453110 h
  obtain ⟨⟨N, hN⟩, w741467⟩ := hψ
  obtain ⟨w539097, π, w925751, w620608, w525868, w164570, -⟩ := hM.w683356 N
  obtain ⟨s, hs⟩ := hM.finite N _ w741467
  set S := s.image π with hS
  let w858668 : w877358 L N.1 → w267866 L t := fun P => (w925751 P).choose
  have w523364 : ∀ P, π (w858668 P) = P := fun P => (w925751 P).choose_spec
  let c : w877358 L N.1 → ℝ := fun P => ψ (w858668 P) / (w858668 P).v791575 N
  have w363611 : ∀ b, ψ b = c (π b) * b.v791575 N := by
    intro b
    have hs' : w267866.w694117 N (w858668 (π b)) b := (w620608 _ _).1 (w523364 _)
    have hu : (w858668 (π b)).v791575 N = b.v791575 N := w419576.v925866 hs'
    have hpos := (hM.w405995 N b).1
    have w313463 : ψ (w858668 (π b)) = ψ b := hN _ _ hs'
    simp only [c, hu, w313463]
    field_simp
  have w234599 : ∀ P, c P ≠ 0 → P ∈ S := by
    intro P hP
    rcases hs (w858668 P) with h0 | ⟨b', hb', w789555⟩
    · exact absurd (by simp [c, h0]) hP
    · rw [hS, Finset.mem_image]
      refine ⟨b', hb', ?_⟩
      rw [← w523364 P]
      exact (w620608 _ _).2 fun a ha => (w789555 a ha).symm
  let cf : w877358 L N.1 →₀ ℝ := Finsupp.onFinset S c w234599
  have w380046 : v463997 ψ = (∑ P ∈ S, c P) / finrank L⟮t⟯ N.1 := by
    have e : ψ = fun b => cf (π b) * b.v791575 N := funext fun b => by
      rw [w363611 b]
      rfl
    rw [e, (w164570 cf).2, Finsupp.onFinset_sum w234599 (fun _ => rfl)]
  have hsum : 0 < ∑ P ∈ S, c P := by
    have h0 : (0 : ℝ) ≤ (finrank L⟮t⟯ N.1 : ℝ) := Nat.cast_nonneg _
    refine lt_of_not_ge fun hle => ?_
    have h1 := div_nonpos_of_nonpos_of_nonneg hle h0
    rw [← w380046] at h1
    exact absurd w850081 (not_lt.2 h1)
  have : w030724 L N.1 := w539097
  obtain ⟨X⟩ := k.w911203 (Ω := L) (F := N.1)
  obtain ⟨m, hm⟩ := exists_nat_gt (((w236986 L N.1 : ℝ) + S.card) / ∑ P ∈ S, c P)
  have w492108 : (w236986 L N.1 : ℝ) + S.card < m * ∑ P ∈ S, c P := (div_lt_iff₀ hsum).1 hm
  have hg0 : (0 : ℝ) ≤ (w236986 L N.1 : ℝ) + S.card :=
    add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at w492108
    linarith
  let D : v211053 L N.1 := Finsupp.onFinset S
    (fun P => if P ∈ S then ⌊(m : ℝ) * c P⌋ else 0)
    (by intro P hP; by_contra h'; exact hP (by simp [h']))
  have w795580 : (w236986 L N.1 : ℤ) < D.v957260 := by
    have e : D.v957260 = ∑ P ∈ S, ⌊(m : ℝ) * c P⌋ := by
      unfold v211053.v957260
      rw [Finsupp.onFinset_sum _ (fun _ => rfl)]
      exact Finset.sum_congr rfl fun P hP => by simp [hP]
    have h1 : ∑ P ∈ S, ((m : ℝ) * c P - 1) ≤ ∑ P ∈ S, (⌊(m : ℝ) * c P⌋ : ℝ) :=
      Finset.sum_le_sum fun P _ => (Int.sub_one_lt_floor _).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : ((w236986 L N.1 : ℤ) : ℝ) < (D.v957260 : ℝ) := by
      rw [e]
      push_cast
      linarith
    exact_mod_cast h2
  have w181890 := k.w482450.w263489 L N.1 X D
  have hpos : 0 < finrank L (w169090 L D) := by
    have h0 : (0 : ℤ) ≤ finrank L (w169090 L (X.K - D)) := Nat.cast_nonneg _
    have h1 : (1 : ℤ) ≤ finrank L (w169090 L D) := by linarith
    exact_mod_cast h1
  have w713276 : w169090 L D ≠ ⊥ := fun hb => by
    rw [hb, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, w029106⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  have w257914 := (k.w482450.w335429 L N.1 D f).1 hf
  have w161774 : (f : Ω) ≠ 0 := by exact_mod_cast w029106
  refine w419576.v485831 hm0 h.closed ψ (f : Ω) w161774 fun b => ?_
  rw [w525868 b f, w363611 b]
  have hu := (hM.w405995 N b).1
  rcases w257914 (π b) with h0 | hle
  · exact absurd h0 w029106
  · have hD : D (π b) = if π b ∈ S then ⌊(m : ℝ) * c (π b)⌋ else 0 := rfl
    rw [hD] at hle
    have e : (m : ℝ) * (c (π b) * b.v791575 N) + ((π b).v121985 f : ℝ) * b.v791575 N =
        ((m : ℝ) * c (π b) + (π b).v121985 f) * b.v791575 N := by ring
    rw [e]
    refine mul_nonneg ?_ hu.le
    split_ifs at hle with hb
    · have h3 := Int.floor_le ((m : ℝ) * c (π b))
      have h4 : -((⌊(m : ℝ) * c (π b)⌋ : ℤ) : ℝ) ≤ ((π b).v121985 f : ℝ) := by
        exact_mod_cast hle
      linarith
    · have hc0 : c (π b) = 0 := by
        by_contra h'
        exact hb (w234599 _ h')
      have h4 : (0 : ℝ) ≤ ((π b).v121985 f : ℝ) := by exact_mod_cast (by simpa using hle)
      rw [hc0, mul_zero, zero_add]
      exact h4

end w439130.w893729.v084879
