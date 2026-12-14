import P.M87277

noncomputable section

namespace w439130.w902588.Height

namespace w578991

open Module
open scoped NNReal

section Local
variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {W : Submodule Ω V}

theorem w865820 (h : v885827 b ν W) {v : V} (w573381 : v ∈ W) :
    ∃ (r : ℕ) (e : Fin r → V) (a : Fin r → Ω), w430315 b ν e ∧ ∑ i, a i • e i = v := by
  obtain ⟨r, e, hs, he⟩ := h
  rw [← hs] at w573381
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 w573381
  exact ⟨r, e, a, he, ha⟩

theorem v434243 (h : v885827 b ν W) {v : V} (w573381 : v ∈ W) (c : Ω) : ν (c • v) = b c * ν v := by
  obtain ⟨r, e, a, he, rfl⟩ := w865820 h w573381
  have h1 := he fun i => c * a i
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  rw [h1, he, NNReal.mul_finset_sup]
  simp only [map_mul]

theorem v500185 (h : v885827 b ν W) {v : V} (w573381 : v ∈ W) (h0 : ν v = 0) : v = 0 := by
  obtain ⟨r, e, a, he, rfl⟩ := w865820 h w573381
  rw [he] at h0
  have ha : ∀ i, a i = 0 := fun i => by
    have hi := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    rw [h0] at hi
    exact b.zero_iff.1 (le_zero_iff.1 hi)
  simp [ha]

end Local

theorem w876856 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : w553964 y ≤ w553964 x := by
  unfold w553964
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem w132437 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hm : w476863 L t)
    {φ ψ : w267866 L t → ℝ} (hφ : v114827 φ) (hψ : v114827 ψ) (h : ∀ b, φ b ≤ ψ b) : v463997 φ ≤ v463997 ψ := by
  have hd : v114827 fun b => ψ b - φ b := hm.map₂ (fun x y => y - x) φ ψ (by simp) hφ hψ
  have e : ψ = (fun b => ψ b - φ b) + φ := funext fun b => by simp
  rw [e, hm.w327158.add _ _ hd hφ]
  have := hm.w327158.nonneg _ hd fun b => sub_nonneg.2 (h b)
  linarith

end w578991

open Module w578991
open scoped NNReal

theorem w418592 : w297224 := by
  unfold w297224 w726479
  intro hA L Ω _ _ _ t ht V _ _ ν W l φ hW hl hφ
  have hm := hA.mean L Ω t ht
  have hd := hA.degree L Ω t ht V Ω Ω
  have w249252 := hA.degree L Ω t ht Ω Ω Ω
  have h1 : (1 : Ω) ∈ W.map l := by
    obtain ⟨v, w573381, hlv⟩ := hl
    exact Submodule.mem_map.2 ⟨(l v)⁻¹ • v, W.smul_mem _ w573381, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]⟩
  have hq : ∀ b : w267866 L t, ∃ v ∈ W, l v = 1 ∧ ν b v = v687809 (ν b) l W 1 := fun b =>
    ((hA.norm Ω V Ω b.1).w799526 (ν b) l W (hW.1 b)).2 1 h1
  have w890949 : ∀ (b : w267866 L t) v, v ∈ W → l v ≠ 0 → v687809 (ν b) l W 1 * b.1 (l v) ≤ ν b v := by
    intro b v w573381 hlv
    have hb : b.1 (l v) ≠ 0 := fun h0 => hlv (b.1.zero_iff.1 h0)
    have hle : v687809 (ν b) l W 1 ≤ ν b ((l v)⁻¹ • v) :=
      csInf_le (OrderBot.bddBelow _) ⟨_, W.smul_mem _ w573381, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv], rfl⟩
    rw [v434243 (hW.1 b) w573381, map_inv₀] at hle
    calc v687809 (ν b) l W 1 * b.1 (l v) ≤ (b.1 (l v))⁻¹ * ν b v * b.1 (l v) := by gcongr
      _ = ν b v := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  have w480655 : ∀ b : w267866 L t, 0 < v687809 (ν b) l W 1 := fun b => by
    obtain ⟨v, w573381, hlv, he⟩ := hq b
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [← he] at h0
    have := v500185 (hW.1 b) w573381 h0
    simp [this] at hlv
  have w966891 : ∀ b : w267866 L t, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) → φ b ≤ v687809 (ν b) l W 1 := by
    intro b h
    obtain ⟨v, w573381, hlv, he⟩ := hq b
    have := h v w573381
    rwa [hlv, map_one, one_mul, he] at this
  have w276605 : ∀ b : w267866 L t, (∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) → v687809 (ν b) l W 1 ≤ φ b := by
    rintro b ⟨v, w573381, hlv, w974735⟩
    have hb : 0 < b.1 (l v) := pos_iff_ne_zero.2 fun h0 => hlv (b.1.zero_iff.1 h0)
    exact le_of_mul_le_mul_right ((w890949 b v w573381 hlv).trans (w974735.trans_eq (mul_comm _ _))) hb
  have hQ := hd.w720259 ν l W hW
  have w706694 := w249252.line (fun b => v687809 (ν b) l W) (W.map l) 1 hQ.1 h1 one_ne_zero
  have htop : W.map l = Ω ∙ (1 : Ω) :=
    le_antisymm (fun x _ => Submodule.mem_span_singleton.2 ⟨x, by simp⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
  have w795580 : w180682 ν W - w180682 ν (W ⊓ LinearMap.ker l) = v463997 fun b => w553964 (v687809 (ν b) l W 1) := by
    rw [← hQ.2, htop, w706694.2]
    rfl
  refine ⟨fun h => ?_, fun hS => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e : (fun b => w553964 (φ b)) = fun b => w553964 (v687809 (ν b) l W 1) :=
      funext fun b => congrArg w553964 (le_antisymm (w966891 b (h b).1) (w276605 b (h b).2))
    rw [e]
    exact w706694.1
  · rw [w795580]
    exact w132437 hm w706694.1 hS fun b => w876856 (pos_iff_ne_zero.2 (hφ b)) (w966891 b (h b))
  · rw [w795580]
    exact w132437 hm hS w706694.1 fun b => w876856 (w480655 b) (w276605 b (h b))

end w439130.w902588.Height
