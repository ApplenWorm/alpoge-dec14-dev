module

public import P.M85788
public import P.M28404
public import P.M76533
public import P.M27881
public import P.M65867
public import P.M22305
public import P.M99968
public import P.M96269
public import P.M39365
public import P.M92575
public import P.M94311
public import P.M00706
public import P.M07926

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w929464

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def w383697 {M : w322504.{0} (w702044 p)} (L : w617383 p m → w816164 M) (D : ℕ) : w617383 p m → List (w617383 p m × w702044 p) → (v879065 M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then w383697 L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * w383697 L D (v + l.1) u

variable {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ)

theorem w729154 (D : ℕ) (v : w617383 p m) (u : List (w617383 p m × w702044 p)) : X.v034202 D v u = w383697 X.v836415 D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [w248723.v034202, w383697, ih]

theorem w964493 {M M' : w322504.{0} (w702044 p)} {Φ : M.tov747052.Hom M'.tov747052} (hΦ : w322504.w289513 Φ) (L : w617383 p m → w816164 M)
    (D : ℕ) (v : w617383 p m) (u : List (w617383 p m × w702044 p)) :
    Units.map (w520144 Φ).toMonoidHom (w383697 L D v u) = w383697 (fun w => w816164.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [w383697]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, w816164.w383202, w816164.w383202, ih]

theorem w182584 {M : w322504.{0} (w702044 p)} (L L' : w617383 p m → w816164 M) (g : w234091 p m) (P : AddSubmonoid (w617383 p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (w617383 p m × w702044 p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, w383697 L D v u = w383697 L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v w573381
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem w573381 (hu l List.mem_cons_self)
    simp only [List.map_cons, w383697]
    split_ifs
    · exact ih v w573381
    · rw [hL v w573381, hL _ hl, ih _ hl, map_add]

theorem w399916 (g : w234091 p m) (u : List (w617383 p m × w702044 p)) : v764731 (u.map fun l => (g.1 l.1, l.2)) = g.1 (v764731 u) := by
  rw [v764731, v764731, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem w185185 {P : AddSubmonoid (w617383 p m)} {u : List (w617383 p m × w702044 p)} (h : ∀ l ∈ u, l.1 ∈ P) : v764731 u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem w465138 (D : ℕ) (u : List (w617383 p m × w702044 p)) : X.w857491 D u = w287216 (X.v034202 D 0 u) • (X.v836415 (v764731 u)).up := by
  have h := X.w909045 D 0 u
  rwa [w222168, map_one, one_smul, zero_add] at h

theorem w703080 {M : w322504.{0} (w702044 p)} {Φ : Ω.tov747052.Hom M.tov747052} (hΦ : w322504.w289513 Φ) (D : ℕ)
    (u : List (w617383 p m × w702044 p)) :
    w169362 hΦ (X.w857491 D u) = w287216 (w383697 (fun w => w816164.map hΦ (X.v836415 w)) D 0 u) • (w816164.map hΦ (X.v836415 (v764731 u))).up := by
  rw [w465138, w166058, w729154, w964493]
  rfl

theorem w195504 {M : w322504.{0} (w702044 p)} {Φ : Ω.tov747052.Hom M.tov747052} (hΦ : w322504.w289513 Φ) (g : w234091 p m) (x : Ω.F) :
    w169362 hΦ (X.a g • x) = w169362 ((X.act.w880008 g).comp hΦ) x :=
  w560912.ext (funext fun _ => rfl)

theorem w023657 {M M' M'' : w322504.{0} (w702044 p)} {Φ : M.tov747052.Hom M'.tov747052} {Ψ : M'.tov747052.Hom M''.tov747052}
    (hΦ : w322504.w289513 Φ) (hΨ : w322504.w289513 Ψ) (x : M.F) : w169362 (hΦ.comp hΨ) x = w169362 hΨ (w169362 hΦ x) :=
  w560912.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem w072408 {s : w234091 p m} {i : ℕ} (hs : w151472 s i) {w : w617383 p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have w308160 : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne w308160 hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem w433493 {s : w234091 p m} {i : ℕ} (hs : w151472 s i) : v481252 s (hyp 1 0) = hyp 1 i := by
  rw [w035008, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (v663444 _) = v663444 l
      rw [hs, Equiv.swap_apply_self]

theorem w919895 {M : w322504.{0} (w702044 p)} {φ : Ω.tov747052.Hom M.tov747052} (hφ : w322504.w289513 φ) (z : w943200 p m → M.F)
    (hz : ∀ N, w480725 N → w169362 hφ (X.ζ N) = z N) {s : w234091 p m} {i : ℕ} (hs : w151472 s i) {w : w617383 p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    w169362 ((X.act.w880008 s).comp hφ) (X.v836415 w).up = z (v657442 (v663444 i + w)) ∧
      w169362 ((X.act.w880008 s).comp hφ) (X.v836415 w).w807418 = z (hyp 1 i) := by
  constructor
  · change w169362 _ (X.ζ (v657442 (v663444 0 + w.erase 0))) = _
    rw [← w195504, X.w217645 s (.inl (Submodule.fg_span_singleton _)), w002690, Set.image_singleton, map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), w072408 hs h0 hi, hs, Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change w169362 _ (X.ζ (hyp 1 0)) = _
    rw [← w195504, X.w217645 s (.inr (w804277.w079863 0)), w433493 hs]
    exact hz _ (.inr (w804277.w079863 i))

omit [Fact p.Prime] in
theorem w248379 (ι : ℕ ↪ ℕ) (a b : w617383 p m) : w357546 ι (a + b) = w357546 ι a + w357546 ι b := by
  funext ω
  simp [w357546, w080701.v489398, Finsupp.sum_add_index', add_mul]

def w372299 (h : w354531) (g : w234091 p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (w617383 p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ w205776 h (w357546 ι w) = w357546 ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, w465623, w378859, w036828, ha⟩ ⟨w277002, bi, w167613, w391545, hb⟩
    refine ⟨by simp [a0, w277002], by simp [w465623, bi], by simp [w378859, w167613], by simp [w036828, w391545], ?_⟩
    rw [map_add, w248379, w248379, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [w357546, w080701.v489398]

end w929464

open w929464 in
theorem w435981 : w929464 := by
  intro w523757 w950969 p _ _ W _ D S U lam m hU hUI w034648 ι Ω κ X φ hφ w966771 h g s i E u hs w802658 hu w429416 hfix
  let K := (X.act.w880008 s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ w372299 h g ι i := hu
  have hL : ∀ w ∈ w372299 h g ι i, w816164.map (K.comp (W.w610832 h)) (X.v836415 w) = w816164.map K (X.v836415 (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, w573381⟩
    obtain ⟨up, w807418⟩ := w919895 X hφ _ w966771 hs h0 hi
    obtain ⟨up', w573091⟩ := w919895 X hφ _ w966771 hs hg0 hgi
    refine w816164.ext ?_ ?_
    · change w169362 (K.comp (W.w610832 h)) (X.v836415 w).up = w169362 K (X.v836415 (g.1 w)).up
      rw [w023657 K (W.w610832 h), up, up']
      have e := w950969 p W D S U lam m hU hUI w034648 ι h (v663444 i + w) (v663444 i + g.1 w) (m + 1)
        (w616397 (l := i) (by simp [hi])) (w616397 (l := i) (by simp [hgi])) le_rfl
        (by rw [w248379, w248379, ← w573381]; exact congrArg (· + w205776 h (w357546 ι w)) w429416)
      rwa [w103036, w103036] at e
    · change w169362 (K.comp (W.w610832 h)) (X.v836415 w).w807418 = w169362 K (X.v836415 (g.1 w)).w807418
      rw [w023657 K (W.w610832 h), w807418, w573091]
      exact hfix _ (w523757 p W D S U lam m ι i hU hUI w034648).2
  rw [w195504, w195504, show h • w169362 K (X.w857491 E u) = w169362 (K.comp (W.w610832 h)) (X.w857491 E u) from
    w560912.ext (funext fun _ => rfl), w703080, w703080, w182584 _ (fun w => w816164.map K (X.v836415 w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    w399916, hL _ (w185185 hu')]

end w920300.w296662.w565755.v084879
