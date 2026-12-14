module
public import P.M70646
public import P.M41762
public import P.M73552

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} {ψ φ : Type}

namespace w433795.v005351

variable {C : w433795 la X e} {c : w695717 s ψ φ} {f : w962455 s.σ.g → X.K} {lam : w962455 s.σ.g → ℝ}
  {B Q : ℝ} {hT : w177396} (F : C.w993628 c lam B) {t : w577912 s ψ φ X.F} (h : C.v005351 c f F.U F.q t)
  (hc : ∀ i, c.lines i = w467293 (c.w123202 i))
  (hf : ∀ k : v413650 s.σ.g, w707386 (X.w404988 k.1) ((C.w215121 hT).v922057 (X.w404988 k.1) k.1)
    ((C.w215121 hT).norm s.w387067 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
include h

private theorem w248654 {w : AbsoluteValue X.F ℝ} {g : φ} {u : X.F}
    (hu : t.small c g = u) (hs : w919218 w u C.a (c.raise g) (c.lower g)) (i j : Fin s.β.r) :
    w (t.part g i j) ≤ 1 ∧ w (t.w633405 g i j) ≤ 1 := by
  rw [h.w630715, h.w033886, hu]
  by_cases hij : i = j
  · subst hij
    simp [w852813]
  · exact hs i j hij

include hc hf in
theorem w791521 (l : HeightOneSpectrum (𝓞 X.F)) :
    ∀ z ∈ t.v135461 c (F.w375968 l), FinitePlace.mk l z ≤ 1 := by
  by_cases hl : l ∈ X.S
  swap
  · obtain ⟨p, hp, w286148⟩ := F.good l hl
    rw [hp]
    exact h.pair p l hl w286148
  obtain ⟨g, hg, hε, hq, hsplit⟩ := F.w757149 l hl
  rw [hg]
  have w740289 : t.small c g = (F.U : X.F) := by simp [w577912.small, hε, h.U_eq]
  have hpc := fun i j => w248654 F h (w := (FinitePlace.mk l).1) w740289 hsplit i j
  intro z hz
  simp only [w577912.v135461, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨w842588, rfl⟩) | ⟨w842588, rfl⟩)
  · rw [w740289, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    exact HeightOneSpectrum.adicAbv_natCast_le_one (K := X.F) (v := l) _
  · simp only [w950109.v135461, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_zero, map_one]
    · have w670165 : η ∈ w467293 (C.w129725 l) := by rw [← hq, ← hc]; exact hη
      refine (h.canonical g η).v815630 (fun j => ?_) z hz
      rcases j with i | (_ | _)
      · have hmem : C.w116414 f η (.inl i) ∈ (C.v761929 η).v942309 l := by
          have hb := w979426.v888220.1 ((hf i.1).mem  i.2) l
          exact hb.2 η (by simp only [w433795.w215121, hl, ↓reduceIte]; exact w670165)
        simp only [w695717.v563462, hε, mul_zero, pow_zero]
        split_ifs <;> rw [one_smul] <;> exact hmem
      · simp only [w695717.v563462, zero_smul]
        exact zero_mem _
      · simp only [w695717.v563462, one_smul, w433795.w116414]
        exact C.w362013 w670165
  · have hq'' : q' ∈ C.w129725 l := hq ▸ hq'
    rw [h.w379040.w427319 hq''.1]
    exact hq''.2
  · exact (hpc _ _).1
  · exact (hpc _ _).2

include hc hf in
theorem w431518 (v : InfinitePlace X.F) :
    ∀ z ∈ t.v135461 c (.inr (F.w455634 v)), v z ≤ s.w894684 := by
  obtain ⟨hε, hq, hsplit⟩ := F.infinite v
  set g := F.w455634 v
  have w740289 : t.small c g = (F.U : X.F)⁻¹ := by simp [w577912.small, hε, h.w428177]
  have hpc := fun i j => w248654 F h (w := v.1) w740289 hsplit i j
  have w190203 : (0 : ℝ) < F.q := by have := F.w176721; positivity
  have w008990 : v (F.q : X.F) = F.q := InfinitePlace.map_natCast v F.q
  have hvU : v (F.U : X.F) = F.U := InfinitePlace.map_natCast v F.U
  have hr : (0 : ℝ) ≤ s.β.r + 2 := by positivity
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith)
  have w216955 : (0 : ℝ) ≤ w283597 s.w387067 * 2 ^ (s.σ.w095456 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.w095456 * s.β.d + Fintype.card (w852238 s.σ.g) * s.w252263) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (w571123 _)) (by positivity)) (by positivity)
  have h1 : (1 : ℝ) ≤ s.w894684 := by
    unfold w119141.w894684
    linarith
  have w367731 : (s.β.r : ℝ) + 2 ≤ s.w894684 := by
    unfold w119141.w894684
    linarith
  intro z hz
  simp only [w577912.v135461, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨w842588, rfl⟩) | ⟨w842588, rfl⟩)
  · rw [w740289, map_inv₀, hvU]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.w738851; omega : 1 ≤ F.U))).trans h1
  · simp only [w950109.v135461, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_one, h.w667577, map_inv₀, w008990]
      exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.w176721; omega : 1 ≤ F.q))).trans h1
    · have w027006 : η ∈ w467293 (C.w110820 v) := by rw [← hq, ← hc]; exact hη
      have w887682 : η ∈ (C.w215121 hT).w404215 v := w027006
      have w750196 : ∀ i, f i ∈ X.w404988 i.1.1 := fun i => w979426.w501385 ((hf i.1).mem i.2)
      have hcard : 1 ≤ Fintype.card (w852238 s.σ.g) := Fintype.card_pos_iff.2 ⟨.inr true⟩
      refine ((h.canonical g η).w214607 (B := s.w387067) (D := (8 * s.σ.w095456 + 2) * s.w682452)
        (n := s.σ.w095456 * s.β.d) (fun j => (C.w214601 w750196 η j).smul _) (C.w947196 η) ?_
        le_rfl hM (fun j => ?_) z hz).trans (le_add_of_nonneg_right hr)
      · unfold w119141.w387067
        exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcard))
      · rw [Frame.w226007]
        rcases j with i | (_ | _)
        · have hn : (C.v761929 η).v232916 v s.w387067 ((C.v761929 η).triv i.1.1 (f i)) ≤ lam i :=
            (w979426.w126231 w887682 _).trans ((hf i.1).norm_le v i.2)
          have w143865 := Frame.v468008 (η := C.v761929 η) (v := v) (B := s.w387067)
            ((C.v761929 η).triv i.1.1 (f i))
          simp only [w695717.v563462, hε, mul_one, w433795.w116414]
          split_ifs with hi
          · subst hi
            rw [map_pow, w008990]
            calc _ ≤ Real.exp B * Real.exp (-B) :=
                  mul_le_mul F.pow_le (hn.trans F.w873999) w143865 (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              _ ≤ _ := hM
          · rw [map_pow, map_inv₀, w008990]
            calc _ ≤ ((F.q : ℝ)⁻¹) ^ c.A * (F.q : ℝ) ^ c.A :=
                  mul_le_mul_of_nonneg_left (hn.trans (F.w084376 i)) (by positivity)
              _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ w190203.ne', one_pow]
              _ ≤ _ := hM
        · simp only [w695717.v563462, map_zero, zero_mul]
          exact zero_le_one.trans hM
        · simp only [w695717.v563462, map_one, one_mul, w433795.w116414]
          exact C.w445987 w027006 _
  · have hq'' : q' ∈ C.w110820 v := hq ▸ hq'
    rw [h.w379040.w427319 hq''.1]
    refine hq''.2.trans (le_trans ?_ w367731)
    simp
  · exact (hpc _ _).1.trans h1
  · exact (hpc _ _).2.trans h1

theorem w875112 : w136331 (t.v490912 c) (fun v => .inr (F.w455634 v))
    (fun w => F.w375968 w.maximalIdeal) = d * (Real.log F.q - 2 * Real.log F.U) := by
  have hU : 0 < F.U := by have := F.w738851; omega
  have hq : (0 : ℝ) < F.q := by have := F.w176721; positivity
  have hfin : ∀ w : FinitePlace X.F, t.v490912 c (F.w375968 w.maximalIdeal) = (F.U : X.F)⁻¹ := by
    intro w
    by_cases hl : w.maximalIdeal ∈ X.S
    · obtain ⟨g, hg, hε, -⟩ := F.w757149 _ hl
      rw [hg]
      simp [w577912.v490912, w577912.w363970, hε, h.w428177]
    · obtain ⟨p, hp, -⟩ := F.good _ hl
      rw [hp]
      simp [w577912.v490912, h.w428177]
  have hinf : ∀ v : InfinitePlace X.F, t.v490912 c (.inr (F.w455634 v)) = (((F.U : ℚ) / F.q : ℚ) : X.F) := by
    intro v
    simp [w577912.v490912, w577912.w363970, (F.infinite v).1, h.U_eq, h.w667577, div_eq_mul_inv]
  have hq' : 0 < F.q := by have := F.w176721; omega
  rw [w651601 hU (div_pos (by exact_mod_cast hU) (by exact_mod_cast hq')) hfin hinf, X.finrank_eq]
  push_cast
  rw [Real.log_div (by positivity) hq.ne']
  ring

end w433795.v005351

end w439130.w250134
