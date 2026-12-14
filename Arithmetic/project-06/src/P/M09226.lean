module

public import P.M90368
public import P.M77897
public import P.M00188

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w000164
open w903466 v767560

section Lattice
variable {L : Type*} [w694147 L]

def w534107 (z b : w560912 L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem w676567 (A : ℝ≥0) (x : w560912 L) : w534107 (x.v311397 A) x := fun a => by
  rw [w560912.w664324]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem w534107.w990904 {z b n n' : w560912 L} (h : w534107 z b) (hn : w560912.w880964 n n') (hb : w560912.w746031 n n' b) :
    w560912.w746031 n n' z := fun a => by
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [hn.w426676.2.1, hn.w426676.1, hb t]

theorem w818062 {z z' : w560912 L} (h : w560912.w880964 z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : w560912.w911999 z z' A := by
  refine (h.w023243 A).2 fun a ha => ?_
  rcases hA a with le | le
  · rw [inf_eq_left.2 le, sup_eq_left.2 inf_le_left]
  · rw [inf_eq_right.2 le, inf_comm A, ← sup_inf_assoc_of_le _ le, (h.v538817 ha).sup_eq_top, top_inf_eq]

theorem w397007 {x : w560912 L} {B : ℝ} (hx : w560912.v804745 x B) (y : w560912 L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  constructor
  · have := w560912.w570824 x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at this
  · refine w560912.w139756 (z := y.v933416 B) (fun a b => ?_) s
    rcases le_or_gt a B with le | lt
    · exact inf_le_right.trans (y.anti (by linarith))
    · rw [hx.high a lt, bot_inf_eq]
      exact bot_le

theorem w740594 {z z' w : w560912 L} (h : w560912.w880964 z z') (hw : w560912.w880964 z w) (hk : w560912.w746031 z z' w) : w = z' :=
  h.v193183 hk h.w190929 ((w661912 _ _).trans (hw.trans ((w661912 _ _).trans h).symm))

theorem w557496 {b b' z z' : w560912 L} (hb : w560912.w880964 b b') (hz : w560912.w880964 z z') (h : w560912.w746031 b b' z')
    (h' : w560912.w746031 z z' b) : dist z' b' = dist z b := by
  have h₁ := (hb.w584887 _).1 h
  have h₂ := (hz.w584887 _).1 h'
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [v758105, v758105, (w098175 hb).1, (w098175 hz).1, w044525 z b]
  rw [w044525 b z'] at h₂
  linarith

theorem w561841 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : w560912 L) : (k • x).v311397 (k * A) = k • x.v311397 A := by
  have pos : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  ext a
  rw [w560912.w927538 hk, w560912.w664324, w560912.w664324, w560912.w927538 hk]
  exact if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul, mul_neg]) rfl
    (if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul]) rfl rfl)
end Lattice

variable {K : Type} [Field K] {M N : w322504.{0} K}

theorem w534107.w693109 (d : w322504.w976979 M N) {x b z : M.F} (h : w534107 z b)
    (hx : w530770 (d.w392085 x) (d.w392085 b) ≤ w530770 x b) : w530770 (d.w392085 x) (d.w392085 z) = w530770 x z := by
  have law : w560912.w663959 (d.w392085 x) (d.w392085 b) = w560912.w663959 x b := w560912.w202104 _ _ _ hx
  have w997294 : w560912.w663959 (d.w392085 x) (d.w392085 z) = w560912.w663959 x z := w560912.w562734 _ _ fun s t => by
    rw [w560912.w076839, d.w120855, d.w120855]
    rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
    · rw [d.w572680, inf_top_eq, inf_top_eq]
      exact (d.w554937 Unit _).symm
    · rw [d.w119263, inf_bot_eq, inf_bot_eq, w694147.val_bot, w694147.val_bot]
    · rw [← w560912.w076839, ← law, w560912.w076839, d.w120855, d.w120855]
  rw [w560912.w360990, w560912.w360990, w997294]

theorem w534107.w954380 (d : w322504.w976979 M N) {b z : M.F} (h : w534107 z b) : w534107 (d.w392085 z) (d.w392085 b) := fun a => by
  rw [d.w120855]
  rcases h a with e | e | ⟨r, e⟩ <;> rw [e]
  exacts [.inl (d.w572680 Unit), .inr (.inl d.w119263), .inr (.inr ⟨r, rfl⟩)]

theorem w049863 (d : w322504.w976979 M N) {x x' : M.F} (h : w560912.w880964 x x') (e : w530770 (d.w392085 x) (d.w392085 x') ≤ w530770 x x') :
    w560912.w880964 (d.w392085 x) (d.w392085 x') :=
  w097547 (by rw [d.w785356, d.w785356, (w098175 h).1]) (by rw [d.w785356, ← (w098175 h).2.1]; exact e)

section w788159
variable {c : w322504.w976979 M N} {V : M.F} {V' : N.F} (h : w322504.w344565 c V V')
include h

theorem w871867 {x x' : M.F} (ho : w560912.w880964 x x') (hk : w560912.w746031 x x' V) : w560912.w880964 (c.w392085 x) (c.w392085 x') ∧
    w560912.w746031 (c.w392085 x) (c.w392085 x') (c.w392085 V) ∧ w560912.w746031 (c.w392085 x) (c.w392085 x') V' := by
  have zero : x ⊞₂ x' = 0 := ho
  have w224517 : w560912.w880964 (c.w392085 x) (c.w392085 x') :=
    c.w996781 ho (h.w609940 (by rw [zero, w087532, (ho.w584887 _).1 hk]))
  have w403448 := (w033369 c w224517 hk).1
  refine ⟨w224517, w403448, (w224517.w584887 _).2 ?_⟩
  have h₁ := (h.w224517.w584887 _).1 (h.w990904 x)
  have h₂ := (h.w224517.w584887 _).1 (h.w990904 x')
  have h₃ := (w224517.w584887 _).1 w403448
  rw [w044525 V', w044525 V']
  rw [w044525 (c.w392085 V), w044525 (c.w392085 V)] at h₃
  linarith

theorem w592801 {W : M.F} (ho : w560912.w880964 V W) : c.w392085 W = V' :=
  w740594 h.w224517 (w871867 h ho ho.w472739).1 (h.w990904 W)
end w788159

end w357961.w080701.w000164
