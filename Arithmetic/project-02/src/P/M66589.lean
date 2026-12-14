import P.M65275
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w028936 {J : Type} [Fintype J] (α : J →₀ ℕ) (j : J) :
    ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

theorem w095723 : w227909 := by
  intro _ w034248 w399071 w422377 w060429 w252689 w335059 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S R hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := w422377 L Ω K t x ht hx B hB F y hy
  choose w247127 w187560 q w087246 w105579 using hW
  have n0 := (w247127 j₀).1
  obtain ⟨T, hT⟩ : ∃ T : J ⊕ J → Finset F, T = Sum.elim S R := ⟨_, rfl⟩
  have hW : ∀ j, w386538 Ω S₀ (T j) := by rintro (j | j) <;> simp [hT, w247127, w187560]
  have w905124 : ∀ j, w534867 (T j) := fun j => (hW j).2.1
  obtain ⟨C, w144644⟩ := w060429 L Ω K t x ht hx B hB F y hy _ S₀ T hW
  have up : ∀ β a, v753664 L t y B (v532100 F (w499190 K S₀ T β)) (fun _ : Unit => w499190 K S₀ T β) a → ∀ γ,
      v753664 L t y B (v532100 F (w499190 K S₀ T (β + γ))) (fun _ : Unit => w499190 K S₀ T (β + γ)) (a + C * ∑ i, (γ i : ℝ)) := by
    intro β a h γ
    induction γ using w875300 with
    | h0 => simpa using h
    | h γ j ih =>
      obtain ⟨ν, U, h1, h2, h3⟩ := ih
      obtain ⟨c, s, hs, k⟩ := w144644 j
      rw [← add_assoc]
      obtain ⟨ν', U', a1, a2, a3, w560602⟩ := w034248 L Ω t ht F ν U (LinearMap.mulLeft Ω s)
        (v347419 S₀ T (β + γ + Finsupp.single j 1)) h1.1
      have hI : v061018 (v532100 F (w499190 K S₀ T (β + γ + Finsupp.single j 1))) ν' U' := ⟨a1, fun b V hV ψ hψ hn => by
        obtain ⟨φ, m1, w066881, e, w894543, rfl⟩ := w560602 b ψ hψ hn
        refine (w389409 (Ω := Ω) _ V).2.1 _ ?_ _
          ((w389409 _).v078602 hV w894543 fun s hs => w468160 n0 w905124 _ hV.over hs)
        have w258653 : V.valuation (algebraMap F K φ) ≤ v115716 (w499190 K S₀ T (β + γ)) V := h1.2 b V hV φ m1 w066881
        have w743280 : V.valuation (algebraMap F K s) ≤ v115716 (v510590 K (T j)) V := by
          rw [hs, map_sum]
          refine V.valuation.map_sum_le fun r _ => ?_
          rw [map_mul, map_mul, w220534, ← IsScalarTower.algebraMap_apply]
          exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (hV.over _))).trans (w356637 (w905124 j) V r.2)
        change V.valuation (algebraMap F K (s * φ)) ≤ v115716 _ V
        rw [w865163, w962835, map_mul, map_mul, mul_comm]
        exact mul_le_mul' w258653 w743280⟩
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2 h3
      obtain ⟨w456038, w475049⟩ := k _ _ rfl ν ν' U U' h1 h2 hI a2 a3
      refine ⟨ν', U', hI, by simpa using w456038, ?_⟩
      rw [w028936]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      linarith
  obtain ⟨n, hn⟩ := (Set.finite_range fun j => ((q j).length : ℝ)).bddAbove
  have ex : ∀ α : J →₀ ℕ, ∃ (β γ : J ⊕ J →₀ ℕ) (z : List F), w499190 K S₀ T β = w499190 K S₀ S α ∧
      ∑ i, (γ i : ℝ) = ∑ i, (α i : ℝ) ∧ w345138 Ω z ∧ (z.length : ℝ) ≤ n * ∑ i, (α i : ℝ) ∧
      w694117 L Ω (w499190 K S₀ T (β + γ)) (v510590 K S₀ + (0 + w709880 K z)) := fun α => by
    induction α using w875300 with
    | h0 => exact ⟨0, 0, [], by simp [w499190, mono], by simp, by simp [w345138], by simp, fun V _ => by
        simp [w499190, mono, w536948]⟩
    | h α j ih =>
      obtain ⟨β, γ, z, e1, e2, w694113, w033666, w574061⟩ := ih
      refine ⟨β + Finsupp.single (.inl j) 1, γ + Finsupp.single (.inr j) 1, z ++ q j, ?_, ?_, fun u hu => ?_, ?_,
        fun V hV => ?_⟩
      · rw [w865163, w865163, e1, hT]; rfl
      · rw [w028936, w028936, e2]
      · exact (List.mem_append.mp hu).elim (w694113 u) (w087246 j u)
      · rw [w028936, List.length_append]
        push_cast
        linarith [hn ⟨j, rfl⟩]
      · rw [← add_assoc, add_right_comm β, w865163, w865163, add_assoc, w962835, w574061 V hV, w778945, hT,
          Sum.elim_inl, Sum.elim_inr, ← w105579 j V hV, ← w962835]
        congr 1; abel
  have hP : v010796 L t y B (v510590 K S₀ + 0) := by simpa [w499190, mono] using w861371 w399071 hL hW (.inl j₀) 0
  obtain ⟨C', hC'⟩ := w335059 L Ω K t x ht hx B hB F y hy _ y hP (w581554 hx hy)
  refine ⟨max (C + n) (C' - v580090 Ω y B (v510590 K S₀) (v510590 K S₀) / 2), fun α ν U hI hr => ?_⟩
  obtain ⟨β, γ, z, e1, e2, w694113, w033666, w574061⟩ := ex α
  obtain ⟨ν₁, U₁, h1, h2, h3⟩ := up β (v580090 Ω y B (w499190 K S₀ S α) (w499190 K S₀ S α) / 2 - w180682 ν U)
    ⟨ν, U, e1 ▸ hI, by simpa [e1] using hr, by simp [e1]⟩ γ
  obtain ⟨ν₂, U₂, w456038, w475049, w303567⟩ := w252689 L Ω K t x ht hx B hB F y hy F Unit _ _ (w070468 (v510590 K S₀)) z 0 _ trivial w694113
    (fun _ => hP) ⟨ν₁, U₁, h1.w118672 w574061, by simpa only [w574061.v957874.v153280 hB] using h2, by
      simpa only [w574061.v957874.v580090 hB w574061.v957874] using h3⟩
  have w824431 := hC' 0 ν₂ U₂ (by simpa using w456038) (by simpa using w475049)
  simp only [Finset.univ_unique, Finset.sum_singleton, add_zero, e2, Nat.cast_zero, zero_mul, zero_add] at w303567 w824431
  have s0 : 0 ≤ ∑ i, (α i : ℝ) := by positivity
  nlinarith [le_max_right (C + n) (C' - v580090 Ω y B (v510590 K S₀) (v510590 K S₀) / 2),
    mul_le_mul_of_nonneg_right (le_max_left (C + n) (C' - v580090 Ω y B (v510590 K S₀) (v510590 K S₀) / 2)) s0]

end w439130.w893729.w657597
