module

public import P.M58821

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w855494
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560 Module

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

theorem w237055 {d d' : ℕ} (h : d ≤ d') : w691908 p d ≤ w691908 p d' := w703576.w237055 h

theorem w139535 {d : ℕ} {v : v954643 p} : v ∈ w691908 p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset

theorem w200376 {i d : ℕ} (h : i < d) : e p i ∈ w691908 p d :=
  w139535.2 <| Finsupp.support_single_subset.trans <| by simpa using h

theorem w961784 (v : v954643 p) : ∀ᶠ d in atTop, v ∈ w691908 p d :=
  eventually_atTop.2 ⟨v.support.sup id + 1, fun _ hd => w139535.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)⟩

instance w648885 (d : ℕ) : Module.Finite (ZMod p) (w691908 p d) := by
  rw [w691908, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)

theorem w603535 {d : ℕ} {w053045 : Submodule (ZMod p) (v954643 p)} (hB : w053045 ≤ w691908 p d) {φ : w042895 p}
    {v : v954643 p} (w573381 : v ∈ w053045) (hφ : φ v ≠ 0) : w053045 ⊔ LinearMap.ker φ ⊓ w691908 p d = w691908 p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  rw [show w = (φ w / φ v) • v + (w - (φ w / φ v) • v) by abel]
  refine Submodule.add_mem_sup (w053045.smul_mem _ w573381)
    (Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hB w573381))⟩)
  simp [LinearMap.mem_ker, hφ]

def w521941 (w053045 w815867 : Submodule (ZMod p) (v954643 p)) : ℝ :=
  (finrank (ZMod p) w053045 + finrank (ZMod p) w815867 -
    2 * finrank (ZMod p) (w053045 ⊓ w815867 : Submodule (ZMod p) (v954643 p))) * Real.log p

abbrev w457586 (j d : ℕ) (u : W.M.F) : Prop := v050344 (w886509 (w490805 (p ^ (j + 1)) w509575 d)) u

theorem w457586.mono {d d' : ℕ} {u : W.M.F} (h : w457586 j d u) (hd : d ≤ d') : w457586 j d' u :=
  v050344.mono h <| w703576.w945478 fun _ _ e => funext fun n =>
    e n (Finset.image_subset_image (Finset.range_mono hd) n.2)

theorem w457586.box {d : ℕ} {u u' : W.M.F} (h : w457586 j d u) (h' : w457586 j d u') :
    w457586 j d (u ⊞₂ u') := fun g hg => by rw [w497732, h g hg, h' g hg]

omit [Fact p.Prime] in
theorem w981815 (d : ℕ) : Indep (w864189 (v663444 d : w617383 p j)) (w886509 (w490805 (p ^ (j + 1)) w509575 d)) :=
  w188743 (w703576.w896041 w509575 Finsupp.support_single_subset)
    (w703576.w866709 _)
    (w703576.w258113 (s := {d}) (t := Finset.range d) (by simp))

theorem w140190 (d : ℕ) : w135277 (v663444 d : w617383 p j) ≠ 0 := by
  rw [w703576.w688438]; exact Finsupp.single_ne_zero.2 one_ne_zero

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)} {d₀ d : ℕ}

include h hG

theorem w375686 (hB : w053045 ≤ w691908 p d) : w457586 j d (w332852 G w053045 d) := (w386418 h hG hB).2.1

private theorem w400138 (hB : w053045 ≤ w691908 p d) {u : W.M.F} (hu : w457586 j d u) :
    w530770 (w332852 G w053045 (d + 1)) u = w530770 (w332852 G w053045 d) u ∧
      w332852 G w053045 (d + 1) ⊞₂ u = G.up (j + 1) (w864189 (v663444 d)) ⊞₂ (w332852 G w053045 d ⊞₂ u) := by
  have read := (hG.w649889 h j.le_succ).1
  have hN : w521195 (G.up (j + 1) (w864189 (v663444 d))) := read.w252960 _ (w703576.w142250 1 d)
  have := w986775 (w981815 d) hN (fun q _ => (w468558 q).le) (by rwa [w360789])
    (read.eqv.v062926 (w703576.w142250 1 d)) (fun g _ => w834850 g) (w375686 h hG hB) hu
  rw [w305512, w087532, zero_add, w360789] at this
  rw [w394180 h hG hB, w661912 (w332852 G w053045 d)]
  exact this.2

theorem w441741 (hB : w053045 ≤ w691908 p d₀) {u : W.M.F} (hu : w457586 j d₀ u) (hd : d₀ ≤ d) :
    w530770 (w332852 G w053045 d) u = w530770 (w332852 G w053045 d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih => rw [(w400138 h hG (hB.trans (w237055 hd)) (w457586.mono hu hd)).1, ih]

theorem w261232 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) {u u' : W.M.F} (hu : w457586 j d₀ u)
    (hu' : w457586 j d₀ u') (e : w332852 G w053045 d₀ ⊞₂ u = w332852 G w815867 d₀ ⊞₂ u') (hd : d₀ ≤ d) :
    w332852 G w053045 d ⊞₂ u = w332852 G w815867 d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    rw [(w400138 h hG (hB.trans (w237055 hd)) (w457586.mono hu hd)).2,
      (w400138 h hG (hB'.trans (w237055 hd)) (w457586.mono hu' hd)).2, ih]

theorem w279778 (hB : w053045 ≤ w691908 p d) (hB' : w815867 ≤ w691908 p d) :
    dist (w332852 G w053045 d) (w332852 G w815867 d) = √(w521941 w053045 w815867) := by
  have h1 := (w945061 h hG hB hB').1
  have h2 := (w945061 h hG hB hB).1
  have h3 := (w945061 h hG hB' hB').1
  rw [w357961.w903466.w206583, inf_idem] at h2 h3
  rw [w530770] at h1
  have e : dist (w332852 G w053045 d) (w332852 G w815867 d) ^ 2 = w521941 w053045 w815867 := by
    rw [w521941]; linear_combination h2 + h3 - 2 * h1
  rw [← e, Real.sqrt_sq dist_nonneg]

omit [W.IsDense] h hG in
theorem w800538 (hB : w053045 ≤ w691908 p d) (hB' : w815867 ≤ w691908 p d) : 0 ≤ w521941 w053045 w815867 := by
  have := Submodule.finiteDimensional_of_le hB
  have := Submodule.finiteDimensional_of_le hB'
  have f1 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_left : w053045 ⊓ w815867 ≤ w053045))
  have f2 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_right : w053045 ⊓ w815867 ≤ w815867))
  refine mul_nonneg ?_ (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  linarith

theorem w110241 (hB : w053045 ≤ w691908 p d₀) (hd : d₀ ≤ d) :
    w530770 (w071100 G d) (w332852 G w053045 d₀) = d₀ * (j * v489123 η) := by
  rw [← w710765 h hG, w441741 h hG bot_le (w375686 h hG hB) hd, (w945061 h hG bot_le hB).1,
    bot_inf_eq, finrank_bot]
  simp

theorem w522977 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (hd : d₀ ≤ d) :
    w530770 (w071100 G d) (w332852 G w053045 d₀ ⊞₂ w332852 G w815867 d₀) =
      w530770 (w071100 G d) (w332852 G w053045 d₀) + w530770 (w071100 G d) (w332852 G w815867 d₀) := by
  rw [← w710765 h hG, w441741 h hG bot_le (w457586.box (w375686 h hG hB) (w375686 h hG hB')) hd,
    w441741 h hG bot_le (w375686 h hG hB) hd, w441741 h hG bot_le (w375686 h hG hB') hd, w710765 h hG]
  exact w184241 h hG hB hB'

theorem w161295 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (w231040 : w053045 ⊓ w815867 = ⊥)
    (hd : d₀ ≤ d) : w332852 G w053045 d ⊞₂ w332852 G w815867 d₀ = w332852 G (w053045 ⊔ w815867) d₀ ⊞₂ w071100 G d ∧
    w530770 (w071100 G d) (w332852 G w053045 d ⊞₂ w332852 G w815867 d₀) =
      w530770 (w071100 G d) (w332852 G w053045 d) + w530770 (w071100 G d) (w332852 G w815867 d₀) := by
  have one : w332852 G w053045 d ⊞₂ w332852 G w815867 d₀ = w332852 G (w053045 ⊔ w815867) d₀ ⊞₂ w071100 G d := by
    induction d, hd using Nat.le_induction with
    | base => rw [(w945061 h hG hB hB').2, w231040, w710765 h hG]
    | succ d hd ih =>
      rw [← w710765 h hG] at ih ⊢
      rw [(w400138 h hG (hB.trans (w237055 hd)) (w457586.mono (w375686 h hG hB') hd)).2, ih,
        w661912 (w332852 G (w053045 ⊔ w815867) d₀) (w332852 G ⊥ (d + 1)),
        (w400138 h hG bot_le (w457586.mono (w375686 h hG (sup_le hB hB')) hd)).2,
        w661912 (w332852 G ⊥ d)]
  refine ⟨one, ?_⟩
  have bs : ∀ x y : W.M.F, w530770 x (x ⊞₂ y) = w225675 x ^ 2 + w530770 x y := fun x y => by
    rw [w530770, w809199, w909958]; ring
  rw [one, w661912, bs, ← w357961.w903466.w206583, ← w710765 h hG,
    (w945061 h hG bot_le bot_le).1, (w945061 h hG bot_le (hB.trans (w237055 hd))).1, w710765 h hG,
    w110241 h hG (sup_le hB hB') hd, w110241 h hG hB' hd, bot_inf_eq, bot_inf_eq]

omit [Fact p.Prime] h hG in
theorem w492106 (d : ℕ) : w666990.w231743 (1 : w234091 p j) d := w703576.w008213 d

theorem w222377 (d₀ : ℕ) : w100423 D η l (1 : w234091 p j) d₀ ⊞₂ w385731 G d₀ = 0 :=
  (w661912 _ _).trans (w521168 h hG (w703576.w008213 d₀)).1

theorem w053063 (hB : w053045 ≤ w691908 p d₀) (hd : d₀ ≤ d) :
    w560912.w746031 (w385731 G d₀) (w100423 D η l (1 : w234091 p j) d₀) (w332852 G w053045 d) :=
  (w521168 h hG (w703576.w008213 d₀)).2.2.2.1 w053045 d hB hd

theorem w864496 (hB : w053045 ≤ w691908 p d₀) (hd : d₀ ≤ d) :
    w903466.w478944 (w100423 D η l (1 : w234091 p j) d₀) (w385731 G d₀) (w332852 G w053045 d) :=
  ((w521168 h hG (w703576.w008213 d₀)).1.w083920.1 (w053063 h hG hB hd)).symm

theorem w131631 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (hd : d₀ ≤ d) :
    w530770 (w332852 G w053045 d) (w332852 G w815867 d₀ ⊞₂ w100423 D η l (1 : w234091 p j) d₀) =
      w530770 (w332852 G w053045 d) (w332852 G w815867 d₀) + w530770 (w332852 G w053045 d) (w100423 D η l (1 : w234091 p j) d₀) :=
  (w521168 h hG (w703576.w008213 d₀)).1.symm.w828581 (w053063 h hG hB' le_rfl).symm
    (w053063 h hG hB hd).symm

theorem w217303 (hB : w053045 ≤ w815867) (hB' : w815867 ≤ w691908 p d₀) (hd : d₀ ≤ d) :
    w530770 (w332852 G w053045 d) (w332852 G w815867 d₀ ⊞₂ w100423 D η l (1 : w234091 p j) d₀) = 0 := by
  have hB₀ := hB.trans hB'
  have par : w530770 (w332852 G w053045 d) (w100423 D η l (1 : w234091 p j) d₀) + w530770 (w332852 G w053045 d) (w385731 G d₀) = 0 :=
    w864496 h hG hB₀ hd
  rw [w131631 h hG hB₀ hB' hd, w441741 h hG hB₀ (w375686 h hG hB') hd,
    eq_neg_of_add_eq_zero_left par, w385731, w441741 h hG hB₀ (w375686 h hG le_rfl) hd,
    (w945061 h hG hB₀ hB').1, (w945061 h hG hB₀ le_rfl).1, inf_eq_left.2 hB, inf_eq_left.2 hB₀]
  ring

end w357961.w534253.w357961.w080701.w855494
