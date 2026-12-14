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
  obtain ⟨l, w853486, hU, hb⟩ := w003493 (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have w907786 : R.C.tow738040.w907786 (R.U l) = (ξ • v500975 𝔘 lam z).v463997 := hU ▸ (v485645 R 𝔘).w023221 _
  have hz : A.w493815 lam c z := w821245 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (w753055 R 𝔘 hl w853486 (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [w907786, hU]; exact (v485645 R 𝔘).w261241 _) (w907786 ▸ w347295 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), v622112.w731718]

theorem w820148 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.v968609 S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (w971534 : A.w152852 y) (w001209 : A.w152852 z)
    (hy : w904492.w327685 y r) (hz : w904492.w327685 z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.w592511 S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.w592511 S₀ t (z.step i) -
        d.w354763 y z - 24 * w894435 r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.w592511 S₀ t ((y ⊞₂ z).step i) := by
  have merge := d.v908000 one_pos (Nat.one_le_cast.2 hr) w971534 w001209 (w438137.2 hy) (w438137.2 hz)
    (fun U => d.w592511 S₀ t U + d.deg U) (by rw [d.w209904 h₀, d.w978364, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.w884396 h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, w904492.w327685 w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [v622112.D, hw.w266065 _ d.w978364 d.w379882]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [v622112.w354763, D hy, D hz, D (hy.w789712 hz), w894435, Nat.cast_add, ← two_mul]
  linarith

theorem w598690 (hl : w077896 σ lam) (hc : 1 ≤ c) (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.w354763 (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ v566686 R) (h0 : R.C.tow738040.w907786 n.pt.1 = 0) :
    (v485645 R 𝔘).b (v500975 𝔘 lam y) n + (v485645 R 𝔘).b (v500975 𝔘 lam z) n - κ ≤
      (v485645 R 𝔘).b (v500975 𝔘 lam y ⊞₂ v500975 𝔘 lam z) n := by
  obtain ⟨l, w853486, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.w493815 lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.w592511 (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((v485645 R 𝔘).b (v500975 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using w511106 R 𝔘 hl w853486
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, v556251.w033000 (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (w584766.v718277.add l.rank (w584766.v718277.v305283 hl.le c)).v951855 (C := 96 * c) ?_
    filter_upwards [hl.v915263] with J w513829
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero w513829))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), w894435, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← w815810 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.v915263, w853486.w812854, σ.v543941] with J hκ w513829 top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := w820148 (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero w513829)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * w894435 (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [w894435, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith

theorem w023735 (hl : w077896 σ lam) (hy : A.w493815 lam c y) (hz : A.w493815 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.w354763 (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (v485645 R 𝔘).B) (h0 : (v485645 R 𝔘).w907786 n = 0) :
    (v485645 R 𝔘).b (v500975 𝔘 lam y) n + (v485645 R 𝔘).b (v500975 𝔘 lam z) n - κ ≤
      (v485645 R 𝔘).b (v500975 𝔘 lam y ⊞₂ v500975 𝔘 lam z) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (w626733 R hn h0)
  have cont : ∀ w, Tendsto (fun i => (v485645 R 𝔘).b w (a i)) atTop (𝓝 ((v485645 R 𝔘).b w n)) := fun w => by
    have w305471 := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * w225675 w)
    rw [mul_zero] at w305471
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (v485645 R 𝔘).w388680 w (ha i).2 h0) w305471)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => w598690 R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.v558824 (Nat.le_add_right c 1)) (hz.v558824 (Nat.le_add_right c 1)) h (ha i).1 (ha i).2

end w243668
end w357961
