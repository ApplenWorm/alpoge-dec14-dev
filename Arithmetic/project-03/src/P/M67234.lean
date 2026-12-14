module
public import P.M01369
public import P.M13499
public import P.M37002
public import P.M33752
public import P.M27789

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {d : ℕ} {Ω : Type}

private theorem w707386.w076652 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : w707386 E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    w707386 E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  w885205 v c a := (h.w885205 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem w936449.w413399 (hT : w177396) (V : w936449 s d Ω) :
    ∃ W : w084521 hT s d Ω, W.tow936449 = V := by
  classical
  have hg := s.σ.two_le
  have hcov : ∀ o, ∃ G G', (V.X o).w889952 (V.e o) (V.w623496 (s.σ.base 0)) G ∧
      (V.X o).w889952 (V.e o) (V.w623496 (s.σ.base 1)) G' ∧
      (V.X o).v665085 (V.e o) (V.w623496 (s.σ.base 0)) (V.w623496 (s.σ.base 1)) G G' := fun o =>
    ⟨_, _, (V.C o).w400542 _, (V.C o).w400542 _, (V.C o).covers⟩
  have hdisc : ∀ o, (1 : ℝ) ≤ ((discr (V.X o).F).natAbs : ℝ) := fun o => by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (V.X o).F)
  have w463900 : ∀ o, Real.log ((discr (V.X o).F).natAbs : ℝ) ≤ 1 * max 1 (V.J o) := fun o => by
    have h1 := (V.X o).w582833
    have h2 := V.size_le o
    simp only [w439130.v896959.w627752] at h1
    rw [Nat.cast_natAbs, one_mul]
    push_cast
    linarith [le_max_right 1 (V.J o)]
  have key : ∀ k : v413650 s.σ.g, ∃ (c : ℕ) (f : ∀ o, Fin (w406514 s.σ.g k.1) → (V.X o).K)
      (lam : Ω → Fin (w406514 s.σ.g k.1) → ℝ) (C : ℝ),
        (∀ a, w030277 V.X V.J V.e (V.w623496 s.σ.w827718) k.1 fun o => f o a) ∧ ∀ o,
        w707386 ((V.X o).w404988 k.1) (((V.C o).w215121 hT).v922057 ((V.X o).w404988 k.1) k.1)
          (((V.C o).w215121 hT).norm s.w387067 k.1) (c * ((discr (V.X o).F).natAbs : ℝ) ^ c) (f o) (lam o) ∧
        ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * V.J o := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    obtain ⟨b, hb, hbo⟩ := w203675 hg V.v634792 hcov (k := k.1) (by omega)
    obtain ⟨c, hc⟩ := w979426.w330443 (w406514 s.σ.g k.1) d
    have w446003 : s.σ.w095456 * s.β.d * (k.1 * s.w682452) ≤ s.w387067 := by
      have hk' : k.1 ≤ 8 * s.σ.w095456 + 2 := by
        unfold v088177.w095456
        omega
      have hF : 0 < Fintype.card (w852238 s.σ.g) := Fintype.card_pos
      unfold w119141.w387067 w119141.w252263
      calc s.σ.w095456 * s.β.d * (k.1 * s.w682452)
          ≤ (s.σ.w095456 * s.β.d + 1) * ((8 * s.σ.w095456 + 2) * s.w682452) :=
            Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
        _ ≤ Fintype.card (w852238 s.σ.g) * (s.σ.w095456 * s.β.d + 1) *
            ((8 * s.σ.w095456 + 2) * s.w682452) := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ hF
    obtain ⟨f, lam, P, -, C, -, h⟩ := hc s.w114624 _ _ s.w387067 k.1 Ω (fun o => (V.X o).F)
      (fun o => (V.X o).K) V.J (fun o => (V.C o).w215121 hT) (fun o => (V.X o).w404988 k.1) (fun o a => b a o) 1 w446003
      (fun o => (V.X o).finrank_eq) w463900 (fun o => (V.C o).w728106 hT k.1) (fun o => (hbo o).1)
      (fun o => (hbo o).2) fun c₀ γ _ i => V.w570277 hT c₀ hb γ i
    refine ⟨c, f, lam, C, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨(h o).1, fun a => ?_⟩⟩
    · rw [← (h o).1.span_eq]
      exact Submodule.subset_span ⟨a, rfl⟩
    · convert sum_mem fun i (_ : i ∈ Finset.univ) => w179269.v944768 (P a i) (hb i).bounded using 1
      funext o
      rw [(h o).2.1 a, Finset.sum_div]
      simp [Finset.sum_apply, smul_div_assoc]
    · obtain ⟨h1, h2⟩ := (h o).2.2 a
      exact ⟨h1, by rwa [max_eq_right (V.v207317 o)] at h2⟩
  choose c f lam C w700477 w036682 using key
  refine ⟨{ tow936449 := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            w630835 := ∑ k, c k
            w946033 := ∑ k, |C k|
            reduced := fun o k => ?_
            bounded := fun i => w700477 i.1 i.2
            w885716 := fun o i => ((w036682 i.1 o).2 i.2).1
            w205103 := fun o i => ?_ }, rfl⟩
  · have hle : c k ≤ ∑ k, c k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    refine (w036682 k o).1.w076652 ?_ fun v x => w979426.v466085 x
    exact mul_le_mul (by exact_mod_cast hle) (pow_le_pow_right₀ (hdisc o) hle) (by positivity) (by positivity)
  · have hC : C i.1 ≤ ∑ k, |C k| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ i.1))
    exact ((w036682 i.1 o).2 i.2).2.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans (V.v207317 o)))

end w439130.w250134
