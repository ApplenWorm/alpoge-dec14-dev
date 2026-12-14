module
public import P.M16715
public import P.M58869
public import P.M67234
public import P.M59774
import P.M08139

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω : Type}

private theorem w707386.w076652 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : w707386 E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v t, 0 ≤ N v t) :
    w707386 E Λ N Q' f lam := by
  obtain ⟨N₀, hN₀, w686030, hc⟩ := h.index
  exact
    { linearIndependent := h.linearIndependent
      span_eq := h.span_eq
      mem := h.mem
      index := ⟨N₀, hN₀, w686030.trans hQ, hc⟩
      norm_le := h.norm_le
      w885205 := fun v c a => (h.w885205 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _)) }

theorem w084521.w658656 (V : w084521 hT s d Ω) (o : Ω) {B : ℝ} (hB : 0 ≤ B)
    (hQ : V.w630835 * ((discr (V.X o).F).natAbs : ℝ) ^ V.w630835 ≤ Real.exp B)
    (h : ∀ a, V.lam o ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp B)
    (h' : ∀ a, Real.exp (-B) ≤ V.lam o ⟨v413650.v513519 s.σ.g s.σ.two_le, a⟩) : (V.X o).v377743 B := by
  set C := V.C o
  have hN : ∀ k v t, 0 ≤ (C.w215121 hT).norm s.w387067 k v t := fun _ _ _ => w979426.v466085 _
  have h4 := (V.reduced o (v413650.v715385 s.σ.g s.σ.two_le)).w076652 hQ (hN _)
  have w376869 := (V.reduced o (v413650.v513519 s.σ.g s.σ.two_le)).w076652 hQ (hN _)
  refine ⟨_, _, _, _, _, _, _, _, _, h4, w376869, fun l hl => ?_, fun t ht => ?_, fun v t _ => hN _ v t,
    fun v t ht => ?_, h, h'⟩
  · have hb := w433795.w916566 C (V.admissible o) hl hT 4
    refine ⟨fun t ht => hb ▸ w979426.v888220.1 ht l, fun t ht => ?_⟩
    rw [← hb] at ht
    exact w979426.w468288 h4.span_eq h4.mem ht
  · exact w979426.w920969 ht (w079309 fun i => w979426.w501385 (ht i))
  · calc _ ≤ ∏ i, (C.w215121 hT).norm s.w387067 4 v (t i) := w979426.v451351 t
      _ ≤ _ := le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => hN _ v _) (Real.one_le_exp hB)

theorem w936449.w759064 (w887421 : w162056) (hT : w177396) (hs : s.w026923)
    (V : w936449 s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).v377743 (δ * V.J o) := by
  obtain ⟨W, rfl⟩ := V.w413399 hT
  obtain ⟨ρ₁, w784983, h₁⟩ := W.w221577 w887421 hs hδ
  obtain ⟨ρ₂, w885717, h₂⟩ := W.w106101 w887421 hs hδ
  set L : ℝ := (W.w630835 : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have w463900 : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
  set w803245 := δ / (L + Real.log (L + 1) + 1)
  have w014948 : 0 < w803245 := div_pos hδ (by positivity)
  have w579290 : w803245 * (L + Real.log (L + 1)) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨min ρ₁ (min ρ₂ w803245), lt_min w784983 (lt_min w885717 w014948), fun o ho => ?_⟩
  have w513829 := W.v207317 o
  have hs₁ := ho.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have hs₂ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  have hs₃ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))
  have hsize := (W.X o).w985024
  have hD : 1 + Real.log |(discr (W.X o).F : ℝ)| ≤ (W.X o).size := w839491 _
  have hpos : (0 : ℝ) < ((discr (W.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (W.X o).F)
  have w727569 : Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ w803245 * W.J o := by
    rw [Nat.cast_natAbs]
    push_cast
    linarith
  refine W.w658656 o (by positivity) ?_ (h₁ o hs₁) (h₂ o hs₂)
  calc L * ((discr (W.X o).F).natAbs : ℝ) ^ W.w630835
      ≤ Real.exp (Real.log (L + 1)) * Real.exp (L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := by
        rw [Real.exp_log (by linarith), ← Real.log_rpow hpos, Real.exp_log (by positivity), Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.exp (Real.log (L + 1) + L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (δ * W.J o) := by
        apply Real.exp_le_exp.2
        have h1 : Real.log (L + 1) ≤ Real.log (L + 1) * (w803245 * W.J o) :=
          le_mul_of_one_le_right w463900 (by linarith)
        have h2 : L * Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ L * (w803245 * W.J o) :=
          mul_le_mul_of_nonneg_left w727569 hL
        nlinarith

theorem w525720 (w887421 : w162056) (hT : w177396) : v105787 := by
  intro g d hg δ hδ
  refine ⟨w256659 g, ?_⟩
  by_contra H
  have H' : ∀ n : ℕ, ∃ X : w194980 g d, X.w848576 (w256659 g) ∧ ∃ (J : ℝ) (e : Fin (w738265 g d) → X.K),
      X.v162710 J e ∧ X.size ≤ 1 / ((n : ℝ) + 1) * J ∧ ¬X.v377743 (δ * J) := by
    intro n
    by_contra hn
    push Not at hn
    exact H ⟨1 / ((n : ℝ) + 1), by positivity, fun X hX J e he hs => hn X hX J e he hs⟩
  choose X hX J e he hs hnb using H'
  have hJ₀ : ∀ n, 0 ≤ J n := fun n =>
    (mul_nonneg_iff_of_pos_left (by positivity)).1 (zero_le_one.trans ((X n).w985024.trans (hs n)))
  have w513829 : ∀ n, (X n).size ≤ J n := fun n =>
    (hs n).trans (mul_le_of_le_one_left (hJ₀ n) (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      (by positivity)))
  obtain ⟨ρ, hρ, hb⟩ := w431147 hg
    (fun _ _ hs' _ V => w936449.w759064 w887421 hT hs' V hδ) X J e hX w513829 he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  exact hnb n (hb n ((hs n).trans (mul_le_mul_of_nonneg_right hn.le (hJ₀ n))))

end w439130.w250134
