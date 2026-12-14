import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

namespace w134866

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem w284154 {A B : Set F} (f : F → F) (w081924 : ∀ a a', f (a + a') = f a + f a')
    (w239453 : ∀ (c : Ω) a, f (c • a) = c • f a) (hf : ∀ a ∈ A, f a ∈ v248192 (v115716 b) B) {a : F}
    (h : a ∈ v248192 (v115716 b) A) : f a ∈ v248192 (v115716 b) B :=
  w015222 (b := b) { toFun := f, map_add' := w081924, map_smul' := w239453 } hf h

theorem w431925 (D : Derivation Ω F F) {ι ι' : Type} (e : ι → F) (e' : ι' → F) (T : Set F)
    (hT : ∀ i i' l, (e i * D (e i') - e i' * D (e i)) * e' l ∈ T) {x y z : F}
    (hx : x ∈ v248192 (v115716 b) (.range e)) (hy : y ∈ v248192 (v115716 b) (.range e))
    (hz : z ∈ v248192 (v115716 b) (.range e')) : (x * D y - y * D x) * z ∈ v248192 (v115716 b) T := by
  refine w284154 (fun x => (x * D y - y * D x) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hx
  rintro _ ⟨i, rfl⟩
  refine w284154 (fun y => (e i * D y - y * D (e i)) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hy
  rintro _ ⟨i', rfl⟩
  refine w284154 (fun z => (e i * D (e i') - e i' * D (e i)) * z)
    (fun a a' => mul_add _ a a') (fun c a => mul_smul_comm c _ a) ?_ hz
  rintro _ ⟨l, rfl⟩
  exact w173369 (hT i i' l)

theorem v681293 {ι : Type} (c : F) (e : ι → F) (T : Set F) (hT : ∀ l, c * e l ∈ T) {y : F}
    (hy : y ∈ v248192 (v115716 b) (.range e)) : c * y ∈ v248192 (v115716 b) T := by
  refine w284154 (fun y => c * y) (fun a a' => mul_add c a a')
    (fun t a => mul_smul_comm t c a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact w173369 (hT l)

theorem v944768 {ι : Type} (q : Ω) (e : ι → F) (T : Set F) (hT : ∀ l, q • e l ∈ T) {y : F}
    (hy : y ∈ v248192 (v115716 b) (.range e)) : q • y ∈ v248192 (v115716 b) T := by
  refine w284154 (fun y => q • y) (fun a a' => smul_add q a a')
    (fun t a => smul_comm q t a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact w173369 (hT l)

theorem v815630 {x y : Ω} (hx : b x ≤ 1) (hy : b y ≤ 1) : b (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem v049081 {x : Ω} (hx : b x ≤ 1) (n : ℕ) : b (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' hx n

end w134866

open w134866 in
theorem w218473 : w134866 := by
  intro Ω F _ _ _ X b g ν G q q' κ μ φ hκ hμ hq hG w728137 hφ w189412
  have h2 := hG 2 (by simp)
  have h7 := hG 7 (by simp)
  have w299581 := hG 17 (by simp)
  have w687945 := hG 30 (by simp)
  have h32 := hG 32 (by simp)
  have w505829 : b (κ ^ 3) ≤ 1 := v049081 hκ 3
  unfold v737671
  refine ⟨?_, fun j => ?_⟩
  · have e : (μ * κ ^ 4) • φ = (μ * κ ^ 3) • (κ • φ) := by rw [smul_smul]; ring_nf
    rw [e]
    exact w872667 (v815630 hμ w505829) (h2.2 φ hφ)
  · have e : (μ * κ ^ 4) • φ * G 30 j = κ ^ 3 • (μ • (φ * (κ • G 30 j))) := by
      simp only [Algebra.smul_def, map_mul, map_pow]; ring
    have H := w189412 _ (w687945.1 j)
    change (μ * κ ^ 4) • φ * G 30 j ∈ _
    rw [e]
    refine w284154 (fun x => κ ^ 3 • x) (fun a a' => smul_add _ a a') (fun t a => smul_comm _ t a) ?_ H
    rintro _ (⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, h, hh, rfl⟩ | ⟨_, ⟨i, rfl⟩, h, hh, rfl⟩)
    · have e' : κ ^ 3 • ((a₁ * X.D a₂ - a₂ * X.D a₁) * h) =
          ((κ • a₁) * X.D (κ • a₂) - (κ • a₂) * X.D (κ • a₁)) * (κ • h) := by
        simp only [Derivation.map_smul]; simp only [Algebra.smul_def, map_pow]; ring
      simp only [e']
      exact w431925 X.D (G 7) (G 17) _ (fun i i' l => Or.inl (Or.inl ⟨i, i', l, rfl⟩))
        (h7.2 _ ha₁) (h7.2 _ ha₂) (w299581.2 _ hh)
    · by_cases hi : ν ≤ (i : ℕ)
      · have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else q' * κ) • G 2 i * h) =
            κ ^ 3 • (G 2 i * (κ • h)) := by
          simp only [hi, ↓reduceIte, Algebra.smul_def]; ring
        simp only [e']
        exact w872667 w505829 (v681293 (G 2 i) (G 30) _
          (fun l => Or.inl (Or.inr ⟨i, l, hi, rfl⟩)) (w687945.2 _ hh))
      · by_cases w190203 : q = 0
        · have hq' : q' = 0 := by
            rw [w190203, map_zero] at hq
            exact (Valuation.zero_iff b).mp (le_antisymm hq zero_le)
          simp only [hi, ↓reduceIte, hq', zero_mul, zero_smul, smul_zero]
          exact w551830
        · obtain ⟨t, ht, rfl⟩ : ∃ t, b t ≤ 1 ∧ q' = t * q := by
            refine ⟨q' / q, ?_, (div_mul_cancel₀ q' w190203).symm⟩
            rw [map_div₀]
            exact div_le_one_of_le₀ hq zero_le
          have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else t * q * κ) • G 2 i * h) =
              (t * κ ^ 2) • (q • (κ • ((κ • G 2 i) * h))) := by
            simp only [hi, ↓reduceIte, Algebra.smul_def, map_mul, map_pow]; ring
          simp only [e']
          have hp : (κ • G 2 i) * h ∈ v142819 X b 32 := w728137 ⟨_, h2.1 i, h, hh, rfl⟩
          exact w872667 (v815630 ht (v049081 hκ 2)) (v944768 q (G 32) _
            (fun l => Or.inr ⟨l, rfl⟩) (h32.2 _ hp))

end w439130.w893729.Loc
