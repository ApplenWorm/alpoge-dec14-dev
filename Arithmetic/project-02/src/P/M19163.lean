import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

namespace w152170

variable {F K : Type} [Field F] [Algebra F w687479] [Field K] [Algebra w687479 K] {n : ℕ}
  (C : w209440 F K n)

theorem w105036 (γ : w687479 ≃ₐ[F] w687479) (a : w687479) (φ : K) : C.ρ γ (a • φ) = γ a • C.ρ γ φ := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.w144029]

theorem w949402 {φ : K} (z : F) (h : C.v542217 F φ) : C.v542217 F (up z • φ) := by
  intro γ hγ
  rw [w105036, hγ, h γ hγ]

theorem w305240 {a b : K} (ha : C.v542217 F a) (hb : C.v542217 F b) : C.v542217 F (a * b) := by
  intro γ hγ
  rw [map_mul, ha γ hγ, hb γ hγ]

theorem w528576 {a b : K} (ha : C.v542217 F a) (hb : C.v542217 F b) : C.v542217 F (a - b) := by
  intro γ hγ
  rw [map_sub, ha γ hγ, hb γ hγ]

theorem w804202 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, C.v542217 F (f i)) :
    C.v542217 F (∑ i ∈ s, f i) := by
  intro γ hγ
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi γ hγ

theorem w733871 [NumberField F] {v : AbsoluteValue w687479 ℝ} {l : FinitePlace F} (w573381 : w652623 v l)
    {a : F} (ha : l a ≤ 1) : v (up a) ≤ 1 := by
  obtain ⟨-, t, ht, hvt⟩ := w573381
  rw [hvt]
  exact Real.rpow_le_one (by positivity) ha ht.le

end w152170

theorem w152170 : w270216 := by
  intro hP hR F K _ _ _ _ _ _ n C X g ν n₀ n₁ G q v l hx w573381 hG η hη
  obtain ⟨hD, -, hind⟩ := hR F K n C
  obtain ⟨⟨m, c, p, hp, rfl⟩, w527486⟩ := hη
  have hw : ∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (G w j) := hG
  have w467552 : ∀ i, C.v542217 F (p i) := by
    intro i
    obtain ⟨i', hi'⟩ := (hp i).1
    rw [← hi']
    exact hw 2 (by simp [v673867]) i'
  have w924505 : ∀ j, C.v542217 F (G (2 * n₀ + n₁ - 1) j) := hw _ (by simp [v673867])
  have h2 := w527486
  choose M d φ hφ hsum using h2
  have w486851 : ∀ j k, C.v542217 F (φ j k) := by
    intro j k
    rcases (hφ j k).1 with ((⟨i, i', l', h⟩ | ⟨i, l', -, h⟩) | ⟨i, h⟩) <;>
      first | rw [h] | rw [← h]
    · have h0 := hw n₀ (by simp [v673867])
      have hD' : ∀ a, C.v542217 F a → C.v542217 F (X.D a) := fun a ha γ hγ => by
        rw [hD X hx γ a, ha γ hγ]
      exact w152170.w305240 C (w152170.w528576 C
        (w152170.w305240 C (h0 i) (hD' _ (h0 i')))
        (w152170.w305240 C (h0 i') (hD' _ (h0 i)))) (hw n₁ (by simp [v673867]) l')
    · exact w152170.w305240 C (hw 2 (by simp [v673867]) i) (w924505 l')
    · exact w152170.w949402 C q (hw _ (by simp [v673867]) i)
  let x : (Fin m ⊕ Σ j : Fin (dim g (2 * n₀ + n₁ - 1)), Fin (M j)) → w687479 :=
    Sum.elim c fun w648164 => d w648164.1 w648164.2
  have hx1 : ∀ i, v (x i) ≤ 1 := by
    rintro (i | ⟨j, k⟩)
    · exact (hp i).2
    · exact (hφ j k).2
  obtain ⟨N, β, z, hβ, w700477, hxs⟩ := hP.flat F v l w573381 _ x hx1
  have w974735 : ∀ r i, v (up (z r i)) ≤ 1 := fun r i => w152170.w733871 w573381 ((w700477 r).2 i)
  let η' : Fin N → K := fun r => ∑ i, up (z r (.inl i)) • p i
  let χ : Fin N → Fin (dim g (2 * n₀ + n₁ - 1)) → K := fun r j =>
    ∑ k, up (z r (.inr ⟨j, k⟩)) • φ j k
  have w362179 : ∀ r, C.v542217 F (η' r) := fun r =>
    w152170.w804202 C _ _ fun i _ => w152170.w949402 C _ (w467552 i)
  have w175102 : ∀ r j, C.v542217 F (χ r j) := fun r j =>
    w152170.w804202 C _ _ fun k _ => w152170.w949402 C _ (w486851 j k)
  have w239573 : ∑ i, c i • p i = ∑ r, β r • η' r := by
    have hc : ∀ i, c i = ∑ r, β r * up (z r (.inl i)) := fun i => hxs (.inl i)
    simp only [η', Finset.smul_sum, smul_smul, hc, Finset.sum_smul]
    exact Finset.sum_comm
  have w773950 : ∀ j, (∑ i, c i • p i) * G (2 * n₀ + n₁ - 1) j = ∑ r, β r • χ r j := by
    intro j
    have hd : ∀ k, d j k = ∑ r, β r * up (z r (.inr ⟨j, k⟩)) := fun k => hxs (.inr ⟨j, k⟩)
    rw [hsum j]
    simp only [χ, Finset.smul_sum, smul_smul, hd, Finset.sum_smul]
    exact Finset.sum_comm
  have w579418 : ∀ j r, η' r * G (2 * n₀ + n₁ - 1) j = χ r j := by
    intro j
    have h0 : ∑ r, β r • (η' r * G (2 * n₀ + n₁ - 1) j - χ r j) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← w773950 j, w239573, Finset.sum_mul, smul_mul_assoc]
      exact sub_self _
    intro r
    exact sub_eq_zero.mp (hind N β _ hβ (fun r => w152170.w528576 C
      (w152170.w305240 C (w362179 r) (w924505 j)) (w175102 r j)) h0 r)
  refine ⟨N, β, η', fun r => ⟨⟨⟨⟨m, _, p, fun i => ⟨(hp i).1, w974735 r (.inl i)⟩, rfl⟩, fun j => ?_⟩,
    w362179 r⟩, (w700477 r).1⟩, w239573⟩
  exact ⟨M j, _, φ j, fun k => ⟨(hφ j k).1, w974735 r (.inr ⟨j, k⟩)⟩, w579418 j r⟩

end w439130.w893729.v010040
