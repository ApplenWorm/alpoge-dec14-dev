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

theorem w676567 (A : ℝ≥0) (x : w560912 L) : w534107 (x.v311397 A) x := by
  intro a; rw [w560912.w664324]; split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem w534107.w990904 {z b n n' : w560912 L} (h : w534107 z b) (hn : w560912.w880964 n n')
    (hb : w560912.w746031 n n' b) : w560912.w746031 n n' z := by
  intro a; obtain ⟨k₀, k₁, -⟩ := hn.w426676
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [k₁, k₀, hb t]

theorem w818062 {z z' : w560912 L} (h : w560912.w880964 z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : w560912.w911999 z z' A := by
  refine (h.w023243 A).2 fun a ha => ?_
  have c := h.v538817 ha
  rcases hA a with l | l
  · rw [inf_eq_left.2 l, sup_eq_left.2 inf_le_left]
  rw [inf_eq_right.2 l]
  refine (w919496.w088851 (sup_le l inf_le_left) ?_).symm
  have m₁ := w919496.w391512 (z.step a) (A ⊓ z'.step (-a))
  rw [← inf_assoc, inf_eq_left.2 l, c.inf_eq_bot, w694147.val_bot] at m₁
  have m₂ := w919496.w391512 (z.step a) (z'.step (-a))
  rw [c.sup_eq_top, c.inf_eq_bot, w694147.val_bot] at m₂
  linarith [w919496.w391512 A (z'.step (-a)), w919496.w472769 (le_top : A ⊔ z'.step (-a) ≤ ⊤)]

theorem w397007 {x : w560912 L} {B : ℝ} (hx : w560912.v804745 x B) (y : w560912 L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  refine ⟨?_, w560912.w139756 (z := y.v933416 B) (fun a b => ?_) s⟩
  · have e := w560912.w570824 x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at e
  rw [w560912.w328518]; rcases le_or_gt a B with l | l
  · exact inf_le_right.trans (y.anti (by linarith))
  · rw [hx.high a l, bot_inf_eq]; exact bot_le

theorem w740594 {z z' w : w560912 L} (h : w560912.w880964 z z') (hw : w560912.w880964 z w) (hk : w560912.w746031 z z' w) :
    w = z' := h.v193183 hk h.w190929 (Eq.trans hw.symm (Eq.symm h.symm))

theorem w557496 {b b' z z' : w560912 L} (hb : w560912.w880964 b b') (hz : w560912.w880964 z z') (h : w560912.w746031 b b' z')
    (h' : w560912.w746031 z z' b) : dist z' b' = dist z b := by
  have e₁ := (hb.w584887 z').1 h; have e₂ := (hz.w584887 b).1 h'
  obtain ⟨n₁, -, -⟩ := w098175 hb; obtain ⟨n₂, -, -⟩ := w098175 hz
  simp only [w530770, dist_comm b, n₁, n₂] at e₁ e₂
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

theorem w561841 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : w560912 L) :
    (k • x).v311397 (k * A) = k • x.v311397 A := by
  have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  refine w560912.ext (funext fun a => ?_)
  simp only [w560912.w664324, w560912.w927538 hk, NNReal.coe_mul, div_le_iff₀ hk', neg_mul,
    mul_comm (A : ℝ)]
end Lattice

variable {K : Type} [Field K] {M N : w322504.{0} K}

theorem w534107.w693109 (d : w322504.w976979 M N) {x b z : M.F} (h : w534107 z b)
    (hx : w530770 (d.w392085 x) (d.w392085 b) ≤ w530770 x b) : w530770 (d.w392085 x) (d.w392085 z) = w530770 x z := by
  have l := w560912.w202104 _ _ _ hx
  rw [w560912.w360990, w560912.w360990, w560912.w562734 x z (μ := w560912.w663959 (d.w392085 x) (d.w392085 z)) fun s t => ?_]
  simp only [w560912.w076839, w322504.w976979.w120855]; rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
  · simp only [d.w572680, inf_top_eq]; exact d.w554937 Unit _
  · simp only [d.w119263, inf_bot_eq, w694147.val_bot]
  have := congrArg (fun μ : Measure (ℝ × ℝ) => μ.real (Set.Ici s ×ˢ Set.Ici r)) l
  simp only [w560912.w076839] at this; exact this

theorem w534107.w954380 (d : w322504.w976979 M N) {b z : M.F} (h : w534107 z b) :
    w534107 (d.w392085 z) (d.w392085 b) := by
  intro a; simp only [w322504.w976979.w120855]; rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [.inl (d.w572680 Unit), .inr (.inl d.w119263), .inr (.inr ⟨t, rfl⟩)]

theorem w049863 (d : w322504.w976979 M N) {x x' : M.F} (h : w560912.w880964 x x')
    (e : w530770 (d.w392085 x) (d.w392085 x') ≤ w530770 x x') : w560912.w880964 (d.w392085 x) (d.w392085 x') := by
  rw [w560912.w880964, ← w739792 d e, h, d.w401747]

section w788159
variable {c : w322504.w976979 M N} {V : M.F} {V' : N.F} (h : w322504.w344565 c V V')
include h

theorem w871867 {x x' : M.F} (ho : w560912.w880964 x x') (hk : w560912.w746031 x x' V) :
    w560912.w880964 (c.w392085 x) (c.w392085 x') ∧ w560912.w746031 (c.w392085 x) (c.w392085 x') (c.w392085 V) ∧
      w560912.w746031 (c.w392085 x) (c.w392085 x') V' := by
  have o : w560912.w880964 (c.w392085 x) (c.w392085 x') := c.w996781 ho (h.w609940 (by
    rw [show x ⊞₂ x' = 0 from ho, w087532, (ho.w584887 V).1 hk]))
  have k := (w033369 c o hk).1
  have e₁ := (h.w224517.w584887 _).1 (h.w990904 x); have e₂ := (h.w224517.w584887 _).1 (h.w990904 x')
  have e₃ := (o.w584887 _).1 k
  refine ⟨o, k, (o.w584887 _).2 ?_⟩
  rw [w044525 (c.w392085 V), w044525 (c.w392085 V)] at e₃; rw [w044525 V', w044525 V']; linarith

theorem w592801 {W : M.F} (ho : w560912.w880964 V W) : c.w392085 W = V' :=
  w740594 h.w224517 (w871867 h ho ho.w472739).1 (h.w990904 W)
end w788159

end w357961.w080701.w000164
