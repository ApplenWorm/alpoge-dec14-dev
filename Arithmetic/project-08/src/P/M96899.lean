module

public import P.M38207
public import P.M60024

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

theorem v921748.v364617.w019688 {R : w913560} {𝔭 : v921748} (h : 𝔭.v364617 R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.w457222.1

theorem v921748.v364617.v492260 {R : w913560} {𝔭 : v921748} (h : 𝔭.v364617 R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)

namespace v232698
variable {R : w913560} (S : v232698 R)

theorem w550198 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.w838450).mono_left R.hU

theorem w681733 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.w550198.eventually_ge_atTop 1).and (R.w508728.eventually_ge_atTop 1)

theorem w885069 {𝔭 : v921748} (h : 𝔭.v364617 R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.w019688.mul hf).congr' ?_
  filter_upwards [h.v492260, S.w681733] with i hu ⟨h₁, h₂⟩
  field_simp

theorem w521302 {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.w019688 hd.ne').congr' ?_
  filter_upwards [h.v492260, S.w681733] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem v208099.w753148 {x : S.X} {y} (h : S.v208099 y x.1) :
    Tendsto (fun i => w903466.w225675 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (w225675 x)) := (v208099.w795797 h).1

theorem v208099.w470667 {x z : S.X} {y y'} (h : S.v208099 y x.1) (h' : S.v208099 y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := v208099.w844922 h h'

theorem w184833 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.v832321 a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.v208099 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, w904492.w327685 (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.w761981 (a := c) (x := x) (w083006.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this

theorem w669250 (a : ℝ≥0) (x : S.X) : S.v311397 a x ∈ S.v832321 (2 * a) := S.w396231 a x.1 x.2

namespace w537143.v602443
variable {v : S.w537143} (h : v.v602443)
include h

theorem w196622 (p : v.B) : v.w427330 0 p = 0 := by
  simpa [w593988.zero_smul'] using h.w110835 0 0 p

theorem w775854 (x y : S.X) (p q : v.B) :
    v.w427330 x p - v.w427330 y q ≤ dist x y * dist p (v.ν 0) + w225675 y * dist p q := by
  have h₁ := h.w200129 x y p (v.ν 0)
  have h₂ := h.w200129 y 0 p q
  rw [h.w462505, h.w462505] at h₁
  rw [h.w196622, h.w196622] at h₂
  rw [w225675]
  linarith

theorem w645075 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.w427330 (x a) (p a)) l (𝓝 (v.w427330 x₀ p₀)) := by
  have w287158 := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (w287158.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (w225675 x₀))
  have low := (w287158.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.w427330 x₀ p₀))
    (by simpa using up.const_add (v.w427330 x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.w775854 x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), w225675] at this
    linarith
  · linarith [h.w775854 (x a) x₀ (p a) p₀]

theorem w311895 : Continuous v.ν :=
  (LipschitzWith.mk_one h.w623901).continuous

theorem w072256 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.w427330 (S.v311397 a y) (v.ν (ξ • S.v311397 a z))) atTop (𝓝 (v.w427330 y (v.ν (ξ • z)))) :=
  h.w645075 (S.w477780 y) ((h.w311895.tendsto _).comp
    ((w593988.w629375.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.w477780 z))))
end w537143.v602443
end v232698

end w357961.w075803
