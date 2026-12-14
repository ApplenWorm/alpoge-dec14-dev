module
public import P.M69832
public import P.M36268

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 Fintype

variable {g M s : ℕ} (T : w651927 g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.v668546 d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (w572590 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (w346771 : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (w477261 : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

def w434246 : Cone :=
  { T.cone with
    I := Ideal.span (Set.range f)
    w582376 := fun G hG m => w439130.w056416.w983389 _ f hf hG m
    integral := hq
    w399424 := fun α i => Ideal.subset_span (w572590 α i)
    Δ := Δ
    w720922 := fun α => by
      obtain ⟨n, hn, h⟩ := hΔ α
      obtain ⟨m, hm⟩ := T.cone.w720922 α
      refine ⟨m, fun d hd => hm ?_⟩
      rw [h, MvPolynomial.coeff_smul, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hd
    w245440 := w346771
    span := fun α G hG => by
      have h := w477261 α
      induction hG using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add]
        exact add_mem hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ a hx }

theorem w479825 (hI : ∀ j, f j ∈ T.cone.I) :
    (w434246 T f Δ hf hq w572590 hΔ w346771 w477261).v907411 g M := by
  obtain ⟨hk, w693887, w322887, value, c, hc, w688553⟩ := T.v432604
  refine ⟨hk, w693887, w322887, value, c, hc, fun τ hτ => ?_⟩
  obtain ⟨h₁, ⟨α, hα⟩, h₃, h₄⟩ := w688553 τ hτ
  have hle : Ideal.span (Set.range f) ≤ T.cone.I := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hI j)
  refine ⟨fun G hG => h₁ G (hle hG), ⟨α, fun h₀ => hα ?_⟩, h₃, h₄⟩
  obtain ⟨n, -, he⟩ := hΔ α
  rw [he, map_nsmul]
  exact (congrArg (n • ·) h₀).trans (smul_zero n)

private theorem w114451 {σ : Type} {s : ℕ} (k : ℕ) {P : MvPolynomial σ ℤ} (h : v992012 s P) :
    P.totalDegree ≤ 2 ^ (s + k) ∧ ∀ a, |P.coeff a| ≤ ((2 ^ (s + k) : ℕ) : ℤ) := by
  have h₂ : 2 ^ s ≤ 2 ^ (s + k) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  refine ⟨h.1.trans (Nat.lt_two_pow_self.le.trans h₂), fun a => ?_⟩
  have hc : (P.coeff a).natAbs ≤ 2 ^ s := by
    by_cases ha : a ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
    · rw [notMem_support_iff.mp ha, Int.natAbs_zero]
      exact Nat.zero_le _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hc.trans h₂

theorem w089438 (h : w284411 T s) (hfb : ∀ j, v992012 s (f j)) (w484094 : ∀ α, v992012 s (Δ α))
    (hqb : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ w596923 s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) :
    (w434246 T f Δ hf hq w572590 hΔ w346771 w477261).w016848 (2 ^ (s + w277345 g)) := by
  choose q hqm w713750 w669221 using hqb
  have hsS : s ≤ 2 ^ (s + w277345 g) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
  have hframe : card (w935068 g M) ≤ card (Frame g M) := by
    rw [card_fun]
    exact Nat.le_self_pow (by simp) _
  have w523915 := h.level
  obtain ⟨τ, _, y, hy, -, hι, -⟩ := h.sized
  rw [card_sum, card_sum] at hι
  have hθ : card T.cone.θ ≤ s := by
    rw [card_congr T.w693887]
    omega
  have hΦ : card T.cone.Φ ≤ s := by
    rw [card_congr T.w322887]
    omega
  refine ⟨Finset.univ.image f, q, ?_, ?_, ?_, fun y => ⟨hqm y, w669221 y, (w713750 y).1.trans hsS,
    fun k => w114451 _ ((w713750 y).2 k)⟩, hθ.trans hsS, (by omega : card T.cone.η ≤ s).trans hsS,
    hΦ.trans hsS, h.w849280.2.2.2.1.trans hsS, fun y => (h.weight y).trans hsS, ?_,
    fun f => w114451 _ (h.w382262.1 f), fun α => w114451 _ (w484094 α), fun α i => ?_⟩
  · show Ideal.span ((Finset.univ.image f : Finset _) : Set (MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)) =
      Ideal.span (Set.range f)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · exact Finset.card_image_le.trans ((Finset.card_univ.trans (card_fin s)).le.trans hsS)
  · intro G hG
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hG
    exact w114451 _ (hfb j)
  · change T.cone.k₁ ≤ _
    rw [T.k₁_eq]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  · obtain ⟨j, hj⟩ := w572590 α i
    have hb := w114451 (w277345 g) (hfb j)
    rw [hj] at hb
    exact hb

end w439130.w611278.w808686
