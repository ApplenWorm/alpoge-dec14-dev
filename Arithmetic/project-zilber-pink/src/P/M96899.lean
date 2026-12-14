module
public import P.M38207
public import P.M60024

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

theorem v921748.v364617.w019688 {R : w913560} {𝔭 : v921748} (h : 𝔭.v364617 R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) :=
  (w913560.v860484.w457222 h.2.1).1

theorem v921748.v364617.v492260 {R : w913560} {𝔭 : v921748} (h : 𝔭.v364617 R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)

namespace v232698
variable {R : w913560} (S : v232698 R)

theorem w550198 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.w838450.mono_left R.hU)

theorem w681733 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.w550198.eventually_ge_atTop 1).and (R.w508728.eventually_ge_atTop 1)

theorem w885069 {𝔭 : v921748} (h : 𝔭.v364617 R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine ((v921748.v364617.w019688 h).mul hf).congr' ?_
  filter_upwards [v921748.v364617.v492260 h, S.w681733] with i hu ⟨hl, w513829⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp

theorem w521302 {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div (v921748.v364617.w019688 h) hd.ne').congr' ?_
  filter_upwards [v921748.v364617.v492260 h, S.w681733] with i hu ⟨hl, w513829⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem v208099.w753148 {x : S.X} {y} (h : S.v208099 y x.1) :
    Tendsto (fun i => w903466.w225675 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (w225675 x)) :=
  (v232698.v208099.w795797 h).1

theorem v208099.w470667 {x z : S.X} {y y'} (h : S.v208099 y x.1) (h' : S.v208099 y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) :=
  v232698.v208099.w844922 h h'

theorem w184833 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.v832321 a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.v208099 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, w904492.w327685 (y i) (c * S.lam i) := by
  obtain ⟨y, hy, hD, hl⟩ := S.w761981 hx
  refine ⟨y, hy, hD, fun i => ?_⟩
  have hle : ⌈(a : ℝ) * S.lam i⌉₊ ≤ c * S.lam i := Nat.ceil_le.2 (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _))
  obtain ⟨h₁, h₂, h₃⟩ := hl i
  refine ⟨h₁, top_le_iff.1 (h₂.ge.trans ((y i).anti ?_)),
    le_bot_iff.1 (((y i).anti ?_).trans h₃.le)⟩
  · exact neg_le_neg (by exact_mod_cast hle)
  · exact_mod_cast Nat.add_le_add_right hle 1

theorem w669250 (a : ℝ≥0) (x : S.X) : S.v311397 a x ∈ S.v832321 (2 * a) :=
  S.w396231 a x.1 x.2

namespace w537143.v602443
variable {v : S.w537143} (h : v.v602443)
include h

theorem w196622 (p : v.B) : v.w427330 0 p = 0 := by
  have h₀ := h.w110835 0 0 p
  rwa [w593988.zero_smul', NNReal.coe_zero, zero_mul] at h₀

theorem w775854 (x y : S.X) (p q : v.B) :
    v.w427330 x p - v.w427330 y q ≤ dist x y * dist p (v.ν 0) + w225675 y * dist p q := by
  have h₁ := h.w200129 x y p (v.ν 0)
  have h₂ := h.w200129 y 0 p q
  rw [h.w462505, h.w462505] at h₁
  rw [w196622 h, w196622 h] at h₂
  linarith

theorem w645075 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.w427330 (x a) (p a)) l (𝓝 (v.w427330 x₀ p₀)) := by
  have hlo : Tendsto (fun a => v.w427330 x₀ p₀ -
      (dist x₀ (x a) * dist p₀ (v.ν 0) + w225675 (x a) * dist p₀ (p a))) l (𝓝 (v.w427330 x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.w427330 x₀ p₀)).sub
      ((((tendsto_const_nhds (x := x₀)).dist hx).mul tendsto_const_nhds).add
        ((hx.dist (tendsto_const_nhds (x := (0 : S.X)))).mul ((tendsto_const_nhds (x := p₀)).dist hp)))
  have w974735 : Tendsto (fun a => v.w427330 x₀ p₀ +
      (dist (x a) x₀ * dist (p a) (v.ν 0) + w225675 x₀ * dist (p a) p₀)) l (𝓝 (v.w427330 x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.w427330 x₀ p₀)).add
      (((hx.dist (tendsto_const_nhds (x := x₀))).mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add
        (tendsto_const_nhds.mul (hp.dist (tendsto_const_nhds (x := p₀)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo w974735 (fun a => ?_) (fun a => ?_)
  · have := w775854 h x₀ (x a) p₀ (p a)
    dsimp only
    linarith
  · have := w775854 h (x a) x₀ (p a) p₀
    dsimp only
    linarith

theorem w311895 : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact h.w623901 x y).continuous

theorem w072256 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.w427330 (S.v311397 a y) (v.ν (ξ • S.v311397 a z))) atTop (𝓝 (v.w427330 y (v.ν (ξ • z)))) := by
  have hs : Continuous fun w : S.X => ξ • w :=
    (LipschitzWith.of_dist_le_mul fun a b => (w593988.v039638 ξ a b).le).continuous
  exact w645075 h (S.w477780 y)
    (((w311895 h).comp hs).tendsto z |>.comp (S.w477780 z))
end w537143.v602443
end v232698

end w357961.w075803
