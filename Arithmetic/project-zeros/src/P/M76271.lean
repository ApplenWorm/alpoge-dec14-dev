module
public import P.M96835
public import P.M45105

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

namespace w657597
theorem w859788 (𝔟 : w657597 M) : 𝔟 ≤ const ⊤ := v186788.2 fun e => by rw [w951173]; exact le_top
theorem w995346 (𝔟 : w657597 M) : const ⊥ ≤ 𝔟 := v186788.2 fun e => by rw [w068711]; exact bot_le
theorem w450681 (𝔟 w359321 : w657597 M) : 𝔟.v467638 w359321 ≤ 𝔟 := v186788.2 fun _ => inf_le_left
theorem w013797 (𝔟 w359321 : w657597 M) : 𝔟.v467638 w359321 ≤ w359321 := v186788.2 fun _ => inf_le_right
theorem v878260 {𝔟 w359321 : w657597 M} (h : 𝔟 ≤ w359321) : 𝔟.v467638 w359321 = 𝔟 :=
  le_antisymm (w450681 _ _) (v186788.2 fun e => le_inf le_rfl (v186788.1 h e))
theorem v359984 {𝔟 w359321 : w657597 M} (h : w359321 ≤ 𝔟) : 𝔟.v467638 w359321 = w359321 :=
  le_antisymm (w013797 _ _) (v186788.2 fun e => le_inf (v186788.1 h e) le_rfl)
theorem w094194 : (const (⊥ : M.Sub Unit)).v857391 = 0 := by rw [w729159, w322504.w629957]
end w657597

namespace w569116
variable (c c' : w569116 M)

def v957874 (χ : w657597 M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (w657597.const ⊤) else 0)

private theorem w076362 :
    (∃ a₀, ∀ a ≤ a₀, c.step a = w657597.const ⊤) ∧ ∃ a₁, ∀ a ≥ a₁, c.step a = w657597.const ⊥ := by
  obtain ⟨⟨a₀, h⟩, a₁, h'⟩ := And.intro c.low c.high
  exact ⟨⟨a₀, fun a ha => le_antisymm (w657597.w859788 _) (h ▸ c.anti ha)⟩,
    a₁, fun a ha => le_antisymm (h' ▸ c.anti ha) (w657597.w995346 _)⟩

theorem w347937 {χ : w657597 M → ℝ} (h₀ : χ (w657597.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (w657597.const ⊤) else 0 := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := c.w076362
  exact w053885 c.anti c.fin hlo hhi χ h₀

theorem w269553 {χ χ' : w657597 M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.v957874 χ = c.v957874 χ' := by
  obtain ⟨a₀, h₀⟩ := c.low
  have ht : χ (w657597.const ⊤) = χ' (w657597.const ⊤) := by rw [← h₀]; exact h a₀
  simp only [v957874, h, ht]

theorem w325211 {χ : w657597 M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.v957874 χ = 0 := by simp [v957874, h]

theorem w488024 {χ χ' : w657597 M → ℝ} (h₀ : χ (w657597.const ⊥) = 0) (h₀' : χ' (w657597.const ⊥) = 0)
    (top : χ (w657597.const ⊤) = χ' (w657597.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) :
    c.v957874 χ ≤ c.v957874 χ' :=
  integral_mono (c.w347937 h₀) (c.w347937 h₀') fun a => by
    rw [top]
    exact sub_le_sub_right (h a) _

theorem w220890 (r : ℝ) (χ : w657597 M → ℝ) : r * c.v957874 χ = c.v957874 fun 𝔟 => r * χ 𝔟 := by
  simp only [v957874, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

private theorem w994687 {ι : Type*} (s : Finset ι) {χ : ι → w657597 M → ℝ}
    (h₀ : ∀ i, χ i (w657597.const ⊥) = 0) : c.v957874 (fun 𝔟 => ∑ i ∈ s, χ i 𝔟) = ∑ i ∈ s, c.v957874 (χ i) := by
  simp only [v957874]
  rw [← integral_finsetSum s fun i _ => c.w347937 (h₀ i)]
  congr 1; funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

open Classical in
theorem w890381 {χ : w657597 M → ℝ} (h₀ : χ (w657597.const ⊥) = 0) :
    c.v957874 χ = ∑ S ∈ c.fin.toFinset, χ S * c.v957874 fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have z : ∀ S, (fun S 𝔟 => χ S * if 𝔟 = S then (1 : ℝ) else 0) S (w657597.const ⊥) = 0 := fun S => by
    by_cases hS : w657597.const ⊥ = S
    · simp [← hS, h₀]
    · simp [hS]
  simp only [c.w220890]
  rw [← c.w994687 _ z]
  exact c.w269553 fun a => by simp [mul_ite, Finset.sum_ite_eq]

theorem w828480 {ι : Type*} {l : Filter ι} {χ : ι → w657597 M → ℝ} {χ₀ : w657597 M → ℝ}
    (h₀ : ∀ i, χ i (w657597.const ⊥) = 0) (h₀' : χ₀ (w657597.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.v957874 (χ i)) l (𝓝 (c.v957874 χ₀)) := by
  rw [c.w890381 h₀']
  refine (tendsto_finsetSum _ fun S hS => ?_).congr fun i => (c.w890381 (h₀ i)).symm
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact (lim a).mul_const _

theorem w930092 {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (w657597.const ⊤).v748064 g z = z.v463997) :
    c.v748064 g z = c.v957874 (·.v748064 g z) := by
  rw [show c.v748064 g z = ∫ a, ((c.step a).v748064 g z - if a < 0 then z.v463997 else 0) from rfl]
  simp only [v957874, top]
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
  rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.1 ha) with h | h <;> simp [h, h.le, h.not_gt, h.not_ge]

def w772724 : ℝ := c.v957874 fun 𝔟 => c'.v957874 fun w359321 => (𝔟.v467638 w359321).v857391
end w569116

structure w281790 {L : Type*} [w694147 L] (f : w657597 M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (w657597.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.v857391

theorem w947366 {p : K × K} (hp : p ≠ 0) : w281790 (fun 𝔟 : w657597 M => 𝔟.v892529 p) 1 where
  mono _ _ h := w657597.v422210 h p
  top := w657597.w166962 ⊤ p
  val_eq 𝔟 := (𝔟.w453610 hp).trans (one_mul _).symm

theorem w232871 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    w281790 (fun 𝔟 : w657597 M => 𝔟.w324956 g q) q where
  mono _ _ h := w657597.w724590 h g q
  top := by rw [w657597.w494597 ⊤ hg, w800802]
  val_eq 𝔟 := 𝔟.w476950 hg q

namespace w281790
variable {L : Type*} [w694147 L] {f : w657597 M → L} {q : ℝ} (h : w281790 f q) {c c' : w569116 M} {x y : w560912 L}
include h

theorem w856078 (𝔟 w359321 : w657597 M) : q * (𝔟.v467638 w359321).v857391 ≤ val (f 𝔟 ⊓ f w359321) := by
  rw [← h.val_eq]
  exact w919496.w472769 (le_inf (h.mono (w657597.w450681 _ _)) (h.mono (w657597.w013797 _ _)))
theorem w530699 {𝔟 w359321 : w657597 M} (le : 𝔟 ≤ w359321) :
    q * (𝔟.v467638 w359321).v857391 = val (f 𝔟 ⊓ f w359321) := by
  rw [w657597.v878260 le, inf_eq_left.2 (h.mono le), h.val_eq]
theorem w546459 {𝔟 w359321 : w657597 M} (le : w359321 ≤ 𝔟) :
    q * (𝔟.v467638 w359321).v857391 = val (f 𝔟 ⊓ f w359321) := by
  rw [w657597.v359984 le, inf_eq_right.2 (h.mono le), h.val_eq]
theorem v906890 : f (w657597.const ⊥) = ⊥ :=
  w694147.w974805 (le_of_eq (by rw [h.val_eq, w657597.w094194, mul_zero]))
theorem w874452 (S : L) : val (f (w657597.const ⊥) ⊓ S) = 0 := by rw [h.v906890, bot_inf_eq, w694147.val_bot]
theorem w292913 (S : L) : val (S ⊓ f (w657597.const ⊥)) = 0 := by rw [h.v906890, inf_bot_eq, w694147.val_bot]

theorem w046479 (hx : ∀ a, x.step a = f (c.step a)) (y : w560912 L) :
    w530770 x y = c.v957874 fun 𝔟 => w530770 (w560912.v777704 (f 𝔟)) y := by
  rw [w560912.w447700]
  simp only [w569116.v957874, hx, h.top, w560912.w259590]

theorem w723367 (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    w530770 x y = c.v957874 fun 𝔟 => c'.v957874 fun w359321 => val (f 𝔟 ⊓ f w359321) := by
  rw [h.w046479 hx]
  congr 1; funext 𝔟
  rw [w560912.w881173]
  simp only [w569116.v957874, hy, h.top, inf_top_eq]

theorem w732410 (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.w772724 c' ≤ w530770 x y := by
  rw [h.w723367 hx hy, w569116.w772724]
  simp only [c.w220890, c'.w220890]
  refine c.w488024 (c'.w325211 fun _ => ?_) (c'.w325211 fun _ => h.w874452 _)
    (c'.w269553 fun _ => h.w546459 (w657597.w859788 _)) fun a => ?_
  · rw [w657597.v878260 (w657597.w995346 _), w657597.w094194, mul_zero]
  refine c'.w488024 ?_ (h.w292913 _) (h.w530699 (w657597.w859788 _)) fun _ => h.w856078 _ _
  rw [w657597.v359984 (w657597.w995346 _), w657597.w094194, mul_zero]

theorem w293801 (hx : ∀ a, x.step a = f (c.step a)) : q * c.w772724 c = w225675 x ^ 2 := by
  rw [← w206583, h.w723367 hx hx, w569116.w772724]
  simp only [c.w220890]
  refine c.w269553 fun a => c.w269553 fun b => ?_
  rcases le_total a b with hab | hab
  · exact h.w546459 (c.anti hab)
  · exact h.w530699 (c.anti hab)
end w281790

theorem w569116.w347383 [Infinite K] (c c' : w569116 M) :
    Tendsto (fun s : OnePoint K => w530770 (c.v892529 (v749107 s)) (c'.v892529 (v749107 s))) cofinite (𝓝 (c.w772724 c')) := by
  have e : ∀ s : OnePoint K, w530770 (c.v892529 (v749107 s)) (c'.v892529 (v749107 s)) =
      c.v957874 fun 𝔟 => c'.v957874 fun w359321 => w322504.w553964 (M := M) (𝔟.v892529 (v749107 s) ⊓ w359321.v892529 (v749107 s)) := fun s =>
    (w947366 (w420380 s)).w723367 (fun _ => rfl) (fun _ => rfl)
  simp only [e, w569116.w772724]
  refine c.w828480 (fun s => c'.w325211 fun _ => ?_) (c'.w325211 fun _ => ?_) fun a => ?_
  · rw [w657597.w166962, bot_inf_eq, w322504.w629957]
  · rw [w657597.v878260 (w657597.w995346 _), w657597.w094194]
  refine c'.w828480 (fun s => ?_) ?_ fun b => w657597.v691101 (c.deg a) (c'.deg b)
  · rw [w657597.w166962, inf_bot_eq, w322504.w629957]
  · rw [w657597.v359984 (w657597.w995346 _), w657597.w094194]

theorem w708634 {F : K × K → ℝ} {r : ℝ}
    (h : Tendsto (fun s : OnePoint K => F (v749107 s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem w569116.w734004 [Infinite K] (c c' : w569116 M) : c.w545985 c' = c.w772724 c' :=
  (w708634 (F := fun p => w530770 (c.v892529 p) (c'.v892529 p)) (c.w347383 c')).limUnder_eq

end w904492
end w357961
