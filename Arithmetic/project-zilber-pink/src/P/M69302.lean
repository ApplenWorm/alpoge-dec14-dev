module

public import P.M23576
import P.M53438
import P.M69934

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w171239 w437213)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w058570.IsDense
export _root_.w357961.w058570.IsDense (dense)
end w357961.w534253.w357961.w058570.IsDense
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560

structure Core {K : Type} [Field K] (W : w058570 K) where
  W' : w058570 K
  dense : W'.IsDense
  φ : W'.M.tov747052.Hom W.M.tov747052
  w553964 : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), w322504.w553964 (M := W.M) (φ.app ι S) = w322504.w553964 S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.w056596 W.v160903 ι
  F : ∀ x : w142571 v642603, x.v818032 → w322504.w842033 φ (w553964 Unit) (W'.F x) = W.F x
  g : ∀ (g : w328301) (y : W'.M.F), w322504.w842033 φ (w553964 Unit) (g • y) = g • w322504.w842033 φ (w553964 Unit) y
attribute [instance] Core.dense

theorem w483252 {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : w058570 K) :
    Nonempty (Core W) := by
  obtain ⟨b, hb⟩ := w171239 W
  exact ⟨⟨b.v452872, ⟨fun ι _ => b.w112815 fun S => (hb ι).subset ⟨S, rfl⟩, hK⟩, b.φ, b.w990904,
    fun ι _ S => Set.ext_iff.1 (hb ι) S, b.map_F, b.v359029⟩⟩
namespace Core
section Field
variable {K : Type} [Field K] {W : w058570 K} (c : Core W) {Γ : Type}
def v133105 (y : c.W'.M.F) : W.M.F := w322504.w842033 c.φ (c.w553964 Unit) y
theorem w188693 : Isometry c.v133105 := w322504.w483992 _ _
theorem w046540 (x y : c.W'.M.F) : c.v133105 (x ⊞₂ y) = c.v133105 x ⊞₂ c.v133105 y := w322504.w127528 _ _ x y
theorem w460046 (t : ℝ≥0) (x : c.W'.M.F) : c.v133105 (t • x) = t • c.v133105 x := w322504.w919229 _ _ t x
theorem w272226 : c.v133105 0 = 0 := w322504.w608777 _ _
theorem w870966 (x y : c.W'.M.F) : w530770 (c.v133105 x) (c.v133105 y) = w530770 x y ∧ w225675 (c.v133105 x) = w225675 x :=
  ⟨w322504.w948989 _ _ x y, by simpa [w225675, c.w272226] using c.w188693.dist_eq x 0⟩
theorem w823708 (x : c.W'.M.F) : (c.v133105 x).v008408 = x.v008408 ∧ (c.v133105 x).v463997 = x.v463997 :=
  ⟨w322504.w186187 _ _ x, w322504.w028751 _ _ x⟩
theorem w436187 (g : w328301) (x : c.W'.M.F) : c.v133105 (g • x) = g • c.v133105 x := c.g g x
theorem w380733 (A : ℝ≥0) (x : c.W'.M.F) : c.v133105 (x.v311397 A) = (c.v133105 x).v311397 A :=
  w322504.w612431 _ _ A x
theorem w740514 {Z : w131897 → Γ} (h : Loc Z) : c.v133105 (w851296 c.W' Z) = w851296 W Z := c.F _ (w437213 h)
theorem w782530 (y : W.M.F) : y ∈ Set.range c.v133105 ↔ w850409 W y := by
  refine ⟨?_, fun h => w322504.w156381 c.φ (c.w553964 Unit) fun a => (c.range Unit _).2 (h a)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨_, rfl⟩
theorem w666003 (Z : w131897 → Γ) (x : c.W'.M.F) : v050344 Z (c.v133105 x) ↔ v050344 Z x :=
  forall_congr' fun g => imp_congr_right fun _ => by rw [← c.w436187, c.w188693.injective.eq_iff]
private theorem w739804 (x y : c.W'.M.F) : dist (c.v133105 x) (c.v133105 y) = dist x y :=
  c.w188693.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} (c : Core W)
private theorem w098451 {Γ : Type} {Z : w131897 → Γ} {y : W.M.F} :
    w917305 W Z y ↔ ∃ x, w917305 c.W' Z x ∧ c.v133105 x = y := by
  constructor
  · rintro ⟨hX, hF⟩
    obtain ⟨x, rfl⟩ := (c.w782530 _).2 hX
    exact ⟨x, ⟨fun t => by simp [w058570.IsDense.dense], (c.w666003 Z x).1 hF⟩, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨(c.w782530 _).1 ⟨x, rfl⟩, (c.w666003 Z x).2 hx⟩
private def w542665 [NeZero p] {n η Λ} (𝒥 : w090445 c.W' n η Λ) : w090445 W n η Λ where
  comb E a := c.v133105 (𝒥.comb E a)
  w952185 E a b h := by rw [𝒥.w952185 E a b h, c.w046540]
  w872667 E t a h := by rw [𝒥.w872667 E t a h, c.w460046]
  gram E a b h := by rw [(c.w870966 _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  w163620 E a g h := by rw [← c.w436187, 𝒥.w163620 E a g h]
  w018907 E E' a h h' hd := by rw [𝒥.w018907 E E' a h h' hd]
  w381272 E a α γ β χ i w713276 h hl := by rw [𝒥.w381272 E a α γ β χ i w713276 h hl]
  w215577 E Z κ a ϱ h w512847 w041845 := by
    rw [← c.w740514 w512847.2.1, ← c.w460046, ← c.w046540, ← c.w046540,
      𝒥.w215577 E Z κ a ϱ h w512847 w041845]
  mass E a h := by rw [← c.w740514 h.1, (c.w870966 _ _).1, 𝒥.mass E a h]
  w444638 E Z a h w512847 := by rw [← c.w740514 (h.1.v908891 w512847.2.1), (c.w870966 _ _).1, 𝒥.w444638 E Z a h w512847]
  w035550 E a _ := (c.w782530 _).1 ⟨_, rfl⟩
  prod E Z a b y y' h w512847 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.w098451.1 hy
    obtain ⟨x', hx', rfl⟩ := c.w098451.1 hy'
    rw [← c.w046540, ← c.w046540, c.w739804, c.w739804, c.w739804,
      𝒥.prod E Z a b x x' h w512847 hx hx']
  pos E Z a y h w512847 hy := by
    obtain ⟨x, hx, rfl⟩ := c.w098451.1 hy
    rw [(c.w870966 _ _).1]
    exact 𝒥.pos E Z a x h w512847 hx
  moment E a k h := by
    rw [(c.w823708 _).1, (c.w870966 _ 0).2]
    exact 𝒥.moment E a k h
  w150450 E E' a ϱ h h' w041845 := by
    rw [c.w739804]
    exact 𝒥.w150450 E E' a ϱ h h' w041845
  mean E a h := by rw [(c.w823708 _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem w107895 [NeZero p] {n η Λ} (𝒥 : w090445 c.W' n η Λ) (l j E₁ E₂ s) :
    (c.w542665 𝒥).w389865 l j E₁ E₂ s = c.v133105 (𝒥.w389865 l j E₁ E₂ s) := rfl
theorem w140537 [NeZero p] {n η Λ} (𝒥 : w090445 c.W' n η Λ) (h : 𝒥.w576916) :
    ∃ w864376 : w090445 W n η Λ, w864376.w576916 ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → w131897 → ZMod (p ^ n)) a, w864376.comb E a = c.v133105 (𝒥.comb E a) := by
  refine ⟨c.w542665 𝒥, fun l j E₁ E₂ N s hu hN => ?_, fun E a => rfl⟩
  obtain ⟨h₁, h₂⟩ := h l j E₁ E₂ N s hu hN
  have hh : ∀ z, w926984 p (N.map (v343061 p)) (fun v => c.v133105 (z v)) (v343061 p s) =
      c.v133105 (w926984 p (N.map (v343061 p)) z (v343061 p s)) := (w761758 p _ · _ c.φ (c.w553964 Unit))
  simp only [w107895, ← c.w460046, hh, c.w739804]
  exact ⟨(c.w870966 _ 0).2 ▸ h₁, h₂⟩
end Core

end w357961.w534253.w357961.w080701
