module

public import P.M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w903466
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {S : Set (X × X)} {n n' x x' y z : X}

theorem w579243 (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ w530770 z n) (h₂ : 0 ≤ w530770 z n') : w478944 n n' z :=
  le_antisymm (w677269 h z) (add_nonneg h₁ h₂)
theorem w722039 (h₁ : 0 ≤ w530770 z x) (h₂ : 0 ≤ w530770 z y) : 0 ≤ w530770 z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (w828581 z x y)
def w743117 (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, w478944 q.1 q.2 z
def w615998 (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ w743117 S x ∧ w743117 S x' ∧ ∀ z, w743117 S z → w478944 x x' z}
structure w063982 (S : Set (X × X)) : Prop where
  w224517 : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  w990904 : ∀ q ∈ S, w743117 S q.1 ∧ w743117 S q.2

theorem w615998.w403448 (hx : x ∈ w615998 S) : w743117 S x :=
  hx.choose_spec.2.1
theorem w615998.w828581 (hx : x ∈ w615998 S) (hy : w743117 S y) (hz : w743117 S z) :
    w530770 z (x ⊞₂ y) = w530770 z x + w530770 z y := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  rw [w661912, w478944.w828581 h (hp y hy) (hp z hz), add_comm]
theorem w615998.v084743 (hx : x ∈ w615998 S) (hy : w743117 S y) (hz : w743117 S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', h, -, -, hp⟩ := hx
  simpa only [w661912] using (w478944.v084743 h (hp z hz) (hp y hy)).symm
namespace w063982
variable (h : w063982 S)
include h
theorem v509008 (hn : (n, n') ∈ S) : n ∈ w615998 S :=
  ⟨n', h.w224517 _ hn, (h.w990904 _ hn).1, (h.w990904 _ hn).2, fun _ hz => hz _ hn⟩
theorem w903701 (hx : w743117 S x) (hy : w743117 S y) : w743117 S (x ⊞₂ y) :=
  fun q hq => w478944.box (h.w224517 q hq) (hx q hq) (hy q hq)
theorem w087394 : w062227 (w615998 S) :=
  ⟨⟨0, w360789 0, fun _ _ => w858241 _ _, fun _ _ => w858241 _ _, fun _ _ => by simp [w478944]⟩,
    fun a x ⟨x', e, hk, hk', hp⟩ => ⟨a • x', w586972 e a, fun q hq => (hk q hq).smul a,
      fun q hq => (hk' q hq).smul a, fun z hz => (hp z hz).v391426 a⟩,
    fun x ⟨x', e, hk, hk', hp⟩ y ⟨y', f, hl, hl', hq⟩ =>
      let ⟨o, p⟩ := w710409 f e (hq x hk) (hq x' hk')
      ⟨x' ⊞₂ y', o, h.w903701 hk hl, h.w903701 hk' hl', fun z hz => p z (hq z hz) (hp z hz)⟩,
    fun x hx y hy z hz => w615998.w828581 hx (w615998.w403448 hy) (w615998.w403448 hz)⟩
theorem w726285 (hz : w743117 S z) : w080701.w848504 {x | x ∈ w615998 S ∧ w530770 z x = 0} :=
  ⟨⟨h.w087394.zero, w087532 z⟩,
    fun a x ⟨hx, e⟩ => ⟨h.w087394.smul a x hx, by simp [w659468, e]⟩,
    fun x ⟨hx, e⟩ y ⟨hy, f⟩ => ⟨h.w087394.box x hx y hy, by
      simp [w615998.w828581 hx (w615998.w403448 hy) hz, e, f]⟩⟩
end w063982

end w357961.w903466
