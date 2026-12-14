module

public import P.M31322

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w243668
open v746865
variable {A : v746865} {σ : w584766} {d : v622112 A} (R : (v956908 d σ).Real)
  {𝔏 : Type} [w694147 𝔏] (𝔘 : w694147.v821677 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem w639285 (hl : w077896 σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.w152852 (y J) ∧ A.w152852 (z J) ∧ w904492.w327685 (y J) (r' J) ∧ w904492.w327685 (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.w731718 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((v485645 R 𝔘).b (v500975 𝔘 lam y) ((v485645 R 𝔘).v885041 (ξ • v500975 𝔘 lam z)))) := by
  have hz : A.w493815 lam c z := w821245 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  obtain ⟨l, hf, hU, hb⟩ := w003493 R 𝔘 hl
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1, (h J).2.2.2.2.2.2⟩) hx
  have w573381 : R.C.tow738040.w907786 (R.U l) = (ξ • v500975 𝔘 lam z).v463997 := by
    rw [hU]
    exact (v485645 R 𝔘).w023221 _
  have hn : ((v485645 R 𝔘).v885041 (ξ • v500975 𝔘 lam z)).pt.1 =
      R.C.w857491 (R.C.tow738040.w907786 (R.U l)) (R.U l) := by
    rw [w573381, hU]
    exact (v485645 R 𝔘).w261241 _
  refine (w753055 R 𝔘 hl hf
    (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _ hn
    (w573381 ▸ w347295 𝔘 hl hz hx)).congr fun J => ?_
  rw [v622112.w731718]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hb J _ ((h J).1.2 i)]
theorem w820148 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.v968609 S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (w971534 : A.w152852 y)
    (w001209 : A.w152852 z)
    (hy : w904492.w327685 y r) (hz : w904492.w327685 z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.w592511 S₀ t (y.step i) +
          ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.w592511 S₀ t (z.step i) -
        d.w354763 y z - 24 * w894435 r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.w592511 S₀ t ((y ⊞₂ z).step i) := by
  have key := d.v908000 one_pos (by exact_mod_cast hr) w971534 w001209 (w438137.2 hy)
    (w438137.2 hz)
    (fun U => d.w592511 S₀ t U + d.deg U) (by simp [d.w209904 h₀, d.w978364]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι)
    (by positivity) fun S S' hS hS' => d.w884396 h₀ ht hS hS'
  have e : (2 * (r : ℤ)) = ((r + r : ℕ) : ℤ) := by push_cast; ring
  simp only [div_one, Nat.floor_natCast, mul_one, one_mul, e, Finset.sum_add_distrib] at key
  simp only [v622112.w354763, v622112.D, w894435, hy.w266065 (fun U => d.deg U) d.w978364 d.w379882,
    hz.w266065 (fun U => d.deg U) d.w978364 d.w379882,
    (hy.w789712 hz).w266065 (fun U => d.deg U) d.w978364 d.w379882]
  linarith
theorem w598690 (hl : w077896 σ lam) (hc : 1 ≤ c) (hy : A.w493815 lam c y) (hz : A.w493815 lam c z)
    {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.w354763 (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ v566686 R) (h0 : R.C.tow738040.w907786 n.pt.1 = 0) :
    (v485645 R 𝔘).b (v500975 𝔘 lam y) n + (v485645 R 𝔘).b (v500975 𝔘 lam z) n - κ ≤
      (v485645 R 𝔘).b (v500975 𝔘 lam y ⊞₂ v500975 𝔘 lam z) n := by
  obtain ⟨l, hf, hnl⟩ := hn
  have w573381 : R.C.tow738040.w907786 (R.U l) = 0 := hnl ▸ h0
  have w167635 : n.pt.1 = R.C.w857491 (R.C.tow738040.w907786 (R.U l)) (R.U l) := by
    rw [w573381, v556251.w033000 (R.mem l)]
    exact hnl
  have L := fun {w : ℕ → A.M.F} {k : ℕ} (hw : A.w493815 lam k w) => w511106 R 𝔘 hl hf
    (r := fun J => k * lam J) (fun J => ⟨(hw J).1, (hw J).2, le_rfl⟩) n w167635
  have w917791 := L (hy.box hz)
  rw [w815810 𝔘 hl hy hz] at w917791
  have hm : Tendsto (fun J => 24 * w894435 (c * lam J) * (4 * (l.m J : ℝ)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 0) := by
    refine (((w584766.v718277.v305283 hl.le c).add l.rank).v951855 (C := 96) ?_).congr'
      (.of_forall fun J => div_div _ _ _)
    filter_upwards [hl.v915263] with J w513829
    have := mul_le_mul (w818903 (Nat.le_add_right (c * lam J) (l.m J)))
      (Nat.cast_le.2 (Nat.le_add_left (l.m J) (c * lam J))) (Nat.cast_nonneg _) (w075866 _)
    have h1 : (1 : ℝ) ≤ lam J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 w513829
    have g := w075866 (c * lam J)
    have w586492 := mul_nonneg g (Nat.cast_nonneg (α := ℝ) (l.m J))
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (w586492.trans this)]
  refine le_of_tendsto_of_tendsto
    (by simpa only [w573381, zero_mul, mul_zero, sub_zero] using
      (((L hy).add (L hz)).sub_const κ).sub hm)
    (by simpa only [w573381, zero_mul, mul_zero, sub_zero] using w917791) ?_
  filter_upwards [h, hf.w812854, hl.v915263, σ.v543941] with J w513829 top ne hu
  have box := w820148 (d := d) (l.word J) top
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) ne))
    (hy J).1 (hz J).1 (hy J).2 (hz J).2
  rw [Fintype.card_fin, ← add_mul] at box
  have pos : 0 < (lam J : ℝ) * σ.u J := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero ne) hu
  rw [le_div_iff₀ pos, sub_mul, sub_mul, add_mul, div_mul_cancel₀ _ pos.ne',
    div_mul_cancel₀ _ pos.ne', div_mul_cancel₀ _ pos.ne']
  linarith
theorem w023735 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.w354763 (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (v485645 R 𝔘).B) (h0 : (v485645 R 𝔘).w907786 n = 0) :
    (v485645 R 𝔘).b (v500975 𝔘 lam y) n + (v485645 R 𝔘).b (v500975 𝔘 lam z) n - κ ≤
      (v485645 R 𝔘).b (v500975 𝔘 lam y ⊞₂ v500975 𝔘 lam z) n := by
  have w364621 : ∀ w : w560912 𝔏, ContinuousWithinAt (fun n => (v485645 R 𝔘).b w n)
      {x ∈ v566686 R | R.C.tow738040.w907786 x.pt.1 = 0} n := fun w =>
    ((LipschitzOnWith.of_dist_le' (s := {x | (v485645 R 𝔘).w907786 x = 0}) fun a ha a' ha' => by
      simpa only [(v485645 R 𝔘).w110835, NNReal.coe_zero, zero_mul, sub_zero, Real.dist_eq] using
        ((v485645 R 𝔘).w453492 w (((0 : ℝ≥0) • w).v933416 0)).2.2.2.2 a a' ha ha').continuousOn
      n h0).mono fun x hx => hx.2
  exact ContinuousWithinAt.closure_le (w626733 R hn h0)
    (((w364621 _).add (w364621 _)).sub continuousWithinAt_const) (w364621 _) fun p hp =>
      w598690 R 𝔘 hl (Nat.le_add_left 1 c) (hy.v558824 c.le_succ) (hz.v558824 c.le_succ) h hp.1
        hp.2
end w243668
end w357961
