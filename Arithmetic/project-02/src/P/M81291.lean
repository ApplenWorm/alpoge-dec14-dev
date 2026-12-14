import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w367704

theorem v925866 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : v752461 L t}
    {b b' : w267866 L t} (h : w267866.w694117 N b b') : b.v791575 N = b'.v791575 N := by
  unfold w267866.v791575
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

end w367704

theorem w367704 : w097877 := by
  intro hB L Ω _ _ _ t ht φ hφ hpos
  have hM := hB.2.mean L Ω t ht
  have hC := hB.1
  obtain ⟨⟨N, hN⟩, w138681⟩ := hφ
  obtain ⟨w459568, π, hπ, w527515, w472461, w850081, -⟩ := hM.w683356 N
  have := w459568
  obtain ⟨s, hs⟩ := hM.finite N _ w138681
  let w717434 : w877358 L N.1 → ℝ := fun P => φ (hπ P).choose / (hπ P).choose.v791575 N
  have w167712 : ∀ b, w717434 (π b) * b.v791575 N = φ b := by
    intro b
    have w789555 : w267866.w694117 N (hπ (π b)).choose b := (w527515 _ _).1 (hπ (π b)).choose_spec
    have hu := (hM.w405995 N b).1
    show φ (hπ (π b)).choose / (hπ (π b)).choose.v791575 N * b.v791575 N = φ b
    rw [hN _ _ w789555, w367704.v925866 w789555]
    exact div_mul_cancel₀ _ hu.ne'
  have hsupp : ∀ P, w717434 P ≠ 0 → P ∈ s.image π := by
    intro P hP
    obtain ⟨b, rfl⟩ := hπ P
    have hb : φ b ≠ 0 := by
      intro h0
      apply hP
      have h1 := w167712 b
      rw [h0] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hM.w405995 N b).1.ne'
    rcases hs b with h | ⟨b', hb', w789555⟩
    · exact absurd h hb
    · exact Finset.mem_image.2 ⟨b', hb', ((w527515 b b').2 w789555).symm⟩
  let ψ : w877358 L N.1 →₀ ℝ := Finsupp.onFinset (s.image π) w717434 hsupp
  have hψ : ∀ P, ψ P = w717434 P := fun P => Finsupp.onFinset_apply
  have w520599 : φ = fun b => ψ (π b) * b.v791575 N := by
    funext b
    rw [hψ, w167712]
  have hsum : 0 < ψ.sum (fun _ x => x) := by
    rw [w520599, (w850081 ψ).2] at hpos
    have h0 : (0 : ℝ) < finrank L⟮t⟯ N.1 := by
      have := N.2
      exact_mod_cast Module.finrank_pos
    exact (div_pos_iff_of_pos_right h0).1 hpos
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((2 * w236986 L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x))
  have w143865 : 0 < n := by
    have h0 :
        (0 : ℝ) ≤ ((2 * w236986 L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x) :=
      div_nonneg (Nat.cast_nonneg _) hsum.le
    exact_mod_cast h0.trans_lt hn
  have hnS : ((2 * w236986 L N.1 + ψ.support.card : ℕ) : ℝ) < n * ψ.sum (fun _ x => x) := by
    rwa [div_lt_iff₀ hsum] at hn
  let w351783 : w877358 L N.1 → ℤ := fun P => ⌊(n : ℝ) * ψ P⌋
  have w754727 : ∀ P, w351783 P ≠ 0 → P ∈ ψ.support := by
    intro P hP
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    show ⌊(n : ℝ) * ψ P⌋ = 0
    rw [h0, mul_zero, Int.floor_zero]
  let E : v211053 L N.1 := Finsupp.onFinset ψ.support w351783 w754727
  have hE : ∀ P, E P = w351783 P := fun P => Finsupp.onFinset_apply
  have w795580 : 2 * (w236986 L N.1 : ℤ) < E.v957260 := by
    have h1 : E.v957260 = ∑ P ∈ ψ.support, w351783 P := by
      unfold v211053.v957260
      exact Finsupp.onFinset_sum w754727 (fun _ => rfl)
    have h2 : ψ.sum (fun _ x => x) = ∑ P ∈ ψ.support, ψ P := rfl
    have h3 : ∑ P ∈ ψ.support, ((n : ℝ) * ψ P - 1) ≤ ∑ P ∈ ψ.support, (w351783 P : ℝ) :=
      Finset.sum_le_sum fun P _ => by
        have := Int.sub_one_lt_floor ((n : ℝ) * ψ P)
        simp only [w351783]
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      ← h2] at h3
    have h4 : (2 * (w236986 L N.1 : ℝ)) < ((∑ P ∈ ψ.support, w351783 P : ℤ) : ℝ) := by
      push_cast at hnS ⊢
      linarith
    rw [h1]
    exact_mod_cast h4
  have hrank := hC.w556807 L N.1 E (by omega)
  have w842435 : 0 < Module.finrank L (w169090 L E) := by omega
  have := Module.nontrivial_of_finrank_pos w842435
  obtain ⟨⟨f, w035850⟩, w029106⟩ := exists_ne (0 : w169090 L E)
  have w260546 : f ≠ 0 := fun h => w029106 (Subtype.ext h)
  have w112245 := (hC.w335429 L N.1 E f).1 w035850
  have := ht.closed
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((f : N.1) : Ω) w143865
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    apply w260546
    have h0 : ((f : N.1) : Ω) = 0 := by rw [← ha, zero_pow w143865.ne']
    exact_mod_cast h0
  · have hl : w553964 (b.1 ((f : N.1) : Ω)) = (π b).v121985 f * b.v791575 N := w472461 b f
    have hp : w553964 (b.1 (a ^ n)) = n * w553964 (b.1 a) := by rw [map_pow, w814998]
    rw [ha, hl] at hp
    rcases w112245 (π b) with h | h
    · exact absurd h w260546
    rw [hE] at h
    have hfl : (w351783 (π b) : ℝ) ≤ n * ψ (π b) := Int.floor_le _
    have hu := (hM.w405995 N b).1
    have w316684 : φ b = ψ (π b) * b.v791575 N := by rw [hψ, w167712]
    have h' : ((-(w351783 (π b)) : ℤ) : ℝ) ≤ ((π b).v121985 f : ℝ) := by exact_mod_cast h
    push_cast at h'
    have hn' : (0 : ℝ) < n := by exact_mod_cast w143865
    have hk : -(n : ℝ) * φ b ≤ n * w553964 (b.1 a) := by
      rw [← hp, w316684]
      nlinarith
    nlinarith

end w439130.w893729.w657597
