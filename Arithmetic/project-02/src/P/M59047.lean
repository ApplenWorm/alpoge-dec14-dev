import P.M40020

noncomputable section

open Set Filter Topology Equiv

namespace w439130.w705092.Order
open w772194 (v506607)

variable {d : ℕ}

private def w773577 (y : v506607 d) (i : Fin d) : ℝ ×ₗ ℝ := toLex ((y i).re, (y i).im)

private def v301926 (y : v506607 d) : Perm (Fin d) := (Tuple.sort (w773577 y))⁻¹

private theorem w448193 (y y' : v506607 d) (i j : Fin d) :
    w773577 y i < w773577 y' j ↔ (y i).re < (y' j).re ∨ (y i).re = (y' j).re ∧ (y i).im < (y' j).im :=
  Prod.Lex.toLex_lt_toLex

private theorem w199366 {y : v506607 d} (hy : Function.Injective y) :
    Function.Injective (w773577 y) := by
  intro i j h
  apply hy
  simp only [w773577, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private theorem w580210 {y : v506607 d} (hy : Function.Injective y) (i j : Fin d) :
    v301926 y i < v301926 y j ↔ w773577 y i < w773577 y j := by
  have hm : StrictMono (w773577 y ∘ Tuple.sort (w773577 y)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((w199366 hy).comp (Tuple.sort _).injective)
  have h := hm.lt_iff_lt (a := v301926 y i) (b := v301926 y j)
  simp only [Function.comp_apply, v301926, Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h.symm

private def w056892 (y y' : v506607 d) : Prop :=
  ∀ i j, ((y i).re < (y j).re → (y' i).re < (y' j).re) ∧ ((y i).im < (y j).im → (y' i).im < (y' j).im)

private theorem w426074 (y : v506607 d) : ∀ᶠ y' in 𝓝 y, w056892 y y' := by
  unfold w056892
  simp only [eventually_all]
  intro i j
  have w795422 : ∀ k, Continuous fun y' : v506607 d => (y' k).re := fun k =>
    Complex.continuous_re.comp (continuous_apply k)
  have w588651 : ∀ k, Continuous fun y' : v506607 d => (y' k).im := fun k =>
    Complex.continuous_im.comp (continuous_apply k)
  refine Eventually.and ?_ ?_
  · by_cases h : (y i).re < (y j).re
    · filter_upwards [(w795422 i).continuousAt.eventually_lt (w795422 j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (y i).im < (y j).im
    · filter_upwards [(w588651 i).continuousAt.eventually_lt (w588651 j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem w405937 (φ : ℝ) (w : ℂ) :
    (Complex.exp (-φ * Complex.I) * w).re = w.re * Real.cos φ + w.im * Real.sin φ := by
  rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

private theorem w964857 {S : Finset (Fin d)} {y : v506607 d} {φ : ℝ} (h : v405171 S y φ) {i j : Fin d}
    (hi : i ∈ S) (hj : j ∉ S) : 0 < (y j - y i).re * Real.cos φ + (y j - y i).im * Real.sin φ := by
  have := h i hi j hj
  rwa [w405937] at this

private theorem w908700 (φ : ℝ) :
    (Even ⌊φ / Real.pi⌋ → 0 ≤ Real.sin φ) ∧ (¬Even ⌊φ / Real.pi⌋ → Real.sin φ ≤ 0) := by
  set k := ⌊φ / Real.pi⌋
  have hk : (k : ℝ) * Real.pi ≤ φ := by
    have := Int.floor_le (φ / Real.pi)
    rwa [le_div_iff₀ Real.pi_pos] at this
  have hk' : φ < (k + 1) * Real.pi := by
    have := Int.lt_floor_add_one (φ / Real.pi)
    rwa [div_lt_iff₀ Real.pi_pos] at this
  have w841675 : Real.sin φ = (-1) ^ k * Real.sin (φ - k * Real.pi) := by
    rw [← Real.sin_add_int_mul_pi, sub_add_cancel]
  have ht : 0 ≤ Real.sin (φ - k * Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [w841675, he.neg_one_zpow, one_mul]
    exact ht
  · rw [w841675, (Int.not_even_iff_odd.mp ho).neg_one_zpow]
    linarith

private theorem w169043 {S : Finset (Fin d)} {y : v506607 d} {k : ℤ} (h : v405171 S y (k * Real.pi))
    {i j : Fin d} (hi : i ∈ S) (hj : j ∉ S) :
    (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re) := by
  have := w964857 h hi hj
  rw [Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero, Complex.sub_re] at this
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [he.neg_one_zpow] at this
    linarith
  · rw [(Int.not_even_iff_odd.mp ho).neg_one_zpow] at this
    linarith

private theorem v653947 (B : v219230 d) : B.lift 1 = 1 := by
  have h := B.lift_mul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

private theorem w441457 {x x' x'' : v506607 d} (hx : Function.Injective x)
    (hx' : Function.Injective x') (hx'' : Function.Injective x'') (h₁ : w056892 x x')
    (h₂ : w056892 x' x'') : w557707 (v301926 x' * (v301926 x)⁻¹) (v301926 x'' * (v301926 x')⁻¹) := by
  intro p q hpq hqp
  obtain ⟨i, rfl⟩ := (v301926 x).surjective p
  obtain ⟨j, rfl⟩ := (v301926 x).surjective q
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hqp ⊢
  rw [w580210 hx, w448193] at hpq
  rw [w580210 hx', w448193] at hqp
  rw [w580210 hx'', w448193]
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ i j).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have w588651 := (h₁ i j).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ j i).1 h')
    · linarith

private def w686736 (B : v219230 d) (y y' : {y : v506607 d // Function.Injective y}) : B.G :=
  B.lift (v301926 y'.1 * (v301926 y.1)⁻¹)

private theorem w390958 (B : v219230 d) : w538774 (w686736 B) := by
  refine ⟨fun x => by simp [w686736, v653947], fun x => ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (w426074 x.1)] with x' h₁
  filter_upwards [(continuous_subtype_val.tendsto x').eventually (w426074 x'.1)] with x'' h₂
  simp only [w686736]
  rw [← B.lift_mul _ _ (w441457 x.2 x'.2 x''.2 h₁ h₂)]
  congr 1
  group

private def w452844 (B : v219230 d) (P : Finset (Fin d)) (k : ℤ) : B.T :=
  (B.z ^ (k / 2)) (if Even k then B.low P else B.high P)

private theorem w972295 (B : v219230 d) (g : B.G) (n : ℤ) (t : B.T) :
    g • (B.z ^ n) t = (B.z ^ n) (g • t) := by
  have hc : Commute B.z (MulAction.toPerm g) := Equiv.ext fun t => by
    simp [Perm.mul_apply, B.w165163]
  have := congrArg (fun f : Perm B.T => f t) (hc.zpow_left n).eq
  simpa [Perm.mul_apply] using this.symm

private theorem w757727 (B : v219230 d) (P : Finset (Fin d)) (k : ℤ) :
    w452844 B P (k + 2) = B.z (w452844 B P k) := by
  have h₁ : (k + 2) / 2 = 1 + k / 2 := by omega
  have h₂ : Even (k + 2) ↔ Even k := by simp [parity_simps]
  simp only [w452844, h₁, h₂, zpow_add, zpow_one, Perm.mul_apply]

private theorem w117069 {S : Finset (Fin d)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (y : v506607 d) :
    (S.map (v301926 y).toEmbedding).Nonempty ∧ S.map (v301926 y).toEmbedding ≠ Finset.univ := by
  refine ⟨hS.map, fun h => hS' ?_⟩
  ext i
  have := h ▸ Finset.mem_univ (v301926 y i)
  simpa [Finset.mem_map_equiv] using this

private theorem w111068 (y y' : v506607 d) (S : Finset (Fin d)) :
    (S.map (v301926 y).toEmbedding).map (v301926 y' * (v301926 y)⁻¹).toEmbedding = S.map (v301926 y').toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext i
  simp

private theorem w718823 (B : v219230 d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y y' : v506607 d} (hy : Function.Injective y) (hy' : Function.Injective y')
    (hn : w056892 y y') {φ : ℝ} (hsep : v405171 S y φ) :
    w452844 B (S.map (v301926 y').toEmbedding) ⌊φ / Real.pi⌋ =
      B.lift (v301926 y' * (v301926 y)⁻¹) • w452844 B (S.map (v301926 y).toEmbedding) ⌊φ / Real.pi⌋ := by
  obtain ⟨hP, hP'⟩ := w117069 hS hS' y
  have w005232 := B.w948472 _ hP hP'
  simp only [w452844, w972295]
  congr 1
  split_ifs with he
  · rw [(w005232.1 _ ?_), w111068]
    intro p hp q hq hqp
    obtain ⟨i, rfl⟩ := (v301926 y).surjective p
    obtain ⟨j, rfl⟩ := (v301926 y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [w580210 hy, w448193] at hqp
    rw [w580210 hy', w448193]
    rcases hqp with h | ⟨h, h'⟩
    · exact Or.inl ((hn j i).1 h)
    · have := w964857 hsep hp hq
      have hs := (w908700 φ).1 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith
  · rw [(w005232.2.1 _ ?_), w111068]
    intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := (v301926 y).surjective p
    obtain ⟨j, rfl⟩ := (v301926 y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [w580210 hy, w448193] at hpq
    rw [w580210 hy', w448193]
    rcases hpq with h | ⟨h, h'⟩
    · exact Or.inl ((hn i j).1 h)
    · have := w964857 hsep hp hq
      have hs := (w908700 φ).2 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith

private theorem w575909 (B : v219230 d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y : v506607 d} (hy : Function.Injective y) {k : ℤ}
    (h : ∀ i ∈ S, ∀ j ∉ S, (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re)) :
    w452844 B (S.map (v301926 y).toEmbedding) (k - 1) = w452844 B (S.map (v301926 y).toEmbedding) k := by
  obtain ⟨hP, hP'⟩ := w117069 hS hS' y
  have w005232 := B.w948472 _ hP hP'
  simp only [w452844]
  by_cases he : Even k
  · have ho : ¬Even (k - 1) := by simp [he]
    have hq : (k - 1) / 2 = k / 2 - 1 := by obtain ⟨m, rfl⟩ := he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, w005232.2.2.2 ?_, zpow_sub_one, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (v301926 y).surjective p
    obtain ⟨j, rfl⟩ := (v301926 y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [w580210 hy, w448193]
    exact Or.inl ((h i hp j hq).1 he)
  · have ho : Even (k - 1) := by simpa [Int.even_sub] using he
    have hq : (k - 1) / 2 = k / 2 := by
      obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, w005232.2.2.1 ?_]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (v301926 y).surjective p
    obtain ⟨j, rfl⟩ := (v301926 y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [w580210 hy, w448193]
    exact Or.inl ((h i hp j hq).2 he)

private theorem w907365 (φ : ℝ) : ∀ᶠ φ' in 𝓝 φ, ⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
    (⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) := by
  set k := ⌊φ / Real.pi⌋
  have hc : Tendsto (fun φ' : ℝ => φ' / Real.pi) (𝓝 φ) (𝓝 (φ / Real.pi)) :=
    (continuous_id.div_const _).tendsto φ
  have hlo := Int.floor_le (φ / Real.pi)
  have hhi := Int.lt_floor_add_one (φ / Real.pi)
  have h₁ : ∀ᶠ φ' in 𝓝 φ, (k : ℝ) - 1 < φ' / Real.pi := hc.eventually (lt_mem_nhds (by linarith))
  have h₂ : ∀ᶠ φ' in 𝓝 φ, φ' / Real.pi < k + 1 := hc.eventually (gt_mem_nhds hhi)
  by_cases hk : (k : ℝ) < φ / Real.pi
  · filter_upwards [h₂, hc.eventually (lt_mem_nhds hk)] with φ' a b
    left
    rw [Int.floor_eq_iff]
    exact ⟨b.le, a⟩
  · have hr : φ / Real.pi = k := le_antisymm (not_lt.mp hk) hlo
    filter_upwards [h₁, h₂] with φ' a b
    by_cases hk' : (k : ℝ) ≤ φ' / Real.pi
    · left
      rw [Int.floor_eq_iff]
      exact ⟨hk', b⟩
    · right
      refine ⟨?_, ?_⟩
      · rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · rw [div_eq_iff Real.pi_ne_zero] at hr
        exact hr

private theorem w867478 (φ : ℝ) :
    ⌊(φ + 2 * Real.pi) / Real.pi⌋ = ⌊φ / Real.pi⌋ + 2 := by
  rw [add_div, mul_div_assoc, div_self Real.pi_ne_zero, mul_one, Int.floor_add_ofNat]

theorem w535985 : w591350 := by
  intro d B
  refine ⟨w686736 B, w390958 B, fun S hS hS' =>
    ⟨fun x => w452844 B (S.map (v301926 x.1.1).toEmbedding) ⌊x.2 / Real.pi⌋, fun x hx => ?_,
      fun y φ => ?_⟩⟩
  · obtain ⟨⟨y, hy⟩, φ⟩ := x
    have w752278 : ∀ᶠ x' : {y : v506607 d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        w056892 y x'.1.1 :=
      ((continuous_subtype_val.comp continuous_fst).tendsto _).eventually (w426074 y)
    have hangle : ∀ᶠ x' : {y : v506607 d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        ⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
          (⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) :=
      Tendsto.eventually (continuous_snd.tendsto ((⟨y, hy⟩, φ) : {y : v506607 d // Function.Injective y} × ℝ))
        (w907365 φ)
    filter_upwards [w752278, hangle] with x' h₁ h₂
    simp only [w686736]
    rw [← w718823 B hS hS' hy x'.1.2 h₁ hx]
    rcases h₂ with h | ⟨h, hφ⟩
    · rw [h]
    · rw [h]
      refine w575909 B hS hS' x'.1.2 fun i hi j hj => ?_
      have hs := w169043 (hφ ▸ hx : v405171 S y (⌊φ / Real.pi⌋ * Real.pi)) hi hj
      exact ⟨fun he => (h₁ i j).1 (hs.1 he), fun ho => (h₁ j i).1 (hs.2 ho)⟩
  · simp only
    rw [w867478]
    exact w757727 B _ _

end w439130.w705092.Order
