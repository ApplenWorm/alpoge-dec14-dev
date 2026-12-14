import P.M84916
import P.M33362
import P.M14970

section

open Filter
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w050706

variable {p m : ℕ}

theorem w020045 {s : w234091 p m} {i a : ℕ} (hs : w151472 s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (v663444 a) =
    v663444 a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem w433493 {s : w234091 p m} {i a : ℕ} (hs : w151472 s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    v481252 s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [w035008, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (v663444 _) = v663444 l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : w322504.{0} (w702044 p)} {κ : ℝ}

theorem w565287 (X : w248723 m Ω κ) {s : w234091 p m} {i a : ℕ} (hs : w151472 s i) (ha0 : a ≠ 0)
    (hai : a ≠ i) :
    X.w677758 s (X.w110838 a) = X.w110838 a := by
  refine w816164.ext ?_ ?_
  · change X.act.w392085 s (X.w110838 a).up = (X.w110838 a).up
    rw [X.w778701, X.w163620 s _ (.inl (Submodule.fg_span_singleton _)), v657442, w002690,
        Set.image_singleton,
      w020045 hs ha0 hai]
  · change X.act.w392085 s (X.w110838 a).w807418 = (X.w110838 a).w807418
    rw [X.w198644, X.w163620 s _ (.inr (w804277.w079863 a)), w433493 hs ha0 hai]

end w050706

open w050706 in
theorem w482920 : w050706 := by
  intro w188591 p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • w287216 ((X.w110838 a).tor p D (w717125 D t)) • y =
      w287216 ((X.w110838 a).tor p D (w717125 D t)) • y := fun D => by
    rw [smul_smul, X.w434651, w565287 X hs ha0 hai, mul_smul, hy]
  have hT' : w775657 p (fun D => w287216 ((X.w110838 a).tor p D (w717125 D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((w188591 p Ω _).2.1 _ _ hT hT').symm

end w439130.w906888.w565755.v084879

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w740812 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ)
    (X : w248723 m Ω κ) (Λ : w199645 X) (s : w234091 p m) (i : ℕ)
  (v : w844553 p) (j : ℕ), w151472 s i → v 0 = 0 → v i = 0 → v.v522967 → j ≤ m + 1 →
  X.Over {N | w858603 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (v642264 (v663444 i) (m + 1 - j))) ⊞₂ X.ζ (v657442 (v663444 i)) =
      X.a s • Λ.pt ((p : v608917 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (v657442 (v663444 i))

def w544697 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : w234091 p m, w151472 s i

def w898345 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : w234091 p m) (v : w844553 p) (i : ℕ),
    v 0 = 0 →
  g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 → v.v522967 →
  (w988010 g v) 0 = 0 ∧ (w988010 g v).v522967 ∧
      ((∀ l, v l ≠ 0 → g.1 (v663444 l) i = 0) → (w988010 g v) i = 0) ∧
    ∀ c : v608917 p, w988010 g (c • v) = c • w988010 g v

def w560690 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (m : ℕ) (ι : ℕ ↪ ℕ)
    (h : w354531) (L : Finset ℕ),
  ∃ i ∉ L, w205776 h (w357546 ι (v663444 i : w617383 p m)) = w357546 ι (v663444 i) ∧ ∀ x : W.M.F,
      w080701.w964890 {w573943 p m ι i} x → h • x = x

def w075859 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense]
    (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    w080701.w964890 {w573943 p m ι i} (S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) k)) ∧
      w080701.w964890 {w573943 p m ι i} (S.w966821 (w868153 U) lam ι (v657442 (v663444 i : w617383 p m)))

def w854879 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense]
    (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : w354531) (a a' : w617383 p m) (j : ℕ), w820074 a → w820074 a' → j ≤ m + 1 → w205776 h (w357546 ι a) =
      w357546 ι a' →
    h • S.w966821 (w868153 U) lam ι (v642264 a j) = S.w966821 (w868153 U) lam ι (v642264 a' j)

def w694712 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : w844553 p),
  ∃ u : List (w617383 p m × w702044 p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 =
      (p : ZMod (p ^ (m + 1))) ^ c • v663444 k) ∧
    (w658767 u).v341837 (m + 1) w

def w575546 : Prop := w327954 → w694712

def w929464 : Prop := w268939 → w854879 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : w630197 p) [W.IsDense] (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ)
  (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ),
      (∀ N, w480725 N → w169362 hφ (X.ζ N) = S.w966821 (w868153 U) lam ι N) →
  ∀ (h : w354531) (g s : w234091 p m) (i E : ℕ) (u : List (w617383 p m × w702044 p)), w151472 s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ w205776 h (w357546 ι l.1) =
        w357546 ι (g.1 l.1)) →
    w205776 h (w357546 ι (v663444 i : w617383 p m)) = w357546 ι (v663444 i) →
            (∀ x : W.M.F, w080701.w964890 {w573943 p m ι i} x → h • x = x) →
    h • w169362 hφ (X.a s • X.w857491 E u) = w169362 hφ (X.a s • X.w857491 E (u.map fun l => (g.1 l.1, l.2)))

def w347164 : Prop :=
  w521680 → w694712 → w929464 → w268939 → w854879 → ∀ (p : ℕ) [Fact p.Prime]
      [NeZero p] (W : w630197 p) [W.IsDense] (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ)
  (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ),
      (∀ N, w480725 N → w169362 hφ (X.ζ N) = S.w966821 (w868153 U) lam ι N) →
  ∀ (O : w585063 X) (h : w354531) (g s : w234091 p m) (i : ℕ) (w : w844553 p), w151472 s i → i ≠ 0 → w 0 =
      0 → w i = 0 →
    g.1 (v663444 0) = v663444 0 → v481252 g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (v663444 l) i = 0 ∧ w205776 h (w357546 ι (v663444 l : w617383 p m)) = w357546 ι (g.1 (v663444 l))) →
    w205776 h (w357546 ι (v663444 i : w617383 p m)) = w357546 ι (v663444 i) →
            (∀ x : W.M.F, w080701.w964890 {w573943 p m ι i} x → h • x = x) →
    h • w169362 hφ (X.a s • O.pt w) = w169362 hφ (X.a s • O.pt (w988010 g w))

def w115611 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense]
    (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w248723 m Ω κ)
  (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ),
      (∀ N, w480725 N → w169362 hφ (X.ζ N) = S.w966821 (w868153 U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : w816164 W.M), X.Over {N | w858603 1 i N} y →
      w080701.w964890 {w573943 p m ι i} n.up →
    w080701.w964890 {w573943 p m ι i} n.w807418 → n.w746031 (w169362 hφ y)

def w876072 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (h : w354531),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : w816164 W.M) (x : W.M.F), h • n.up = n.up → h • n.w807418 = n.w807418 → n.w746031 x → n.w746031 (h • x)

def w820635 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) [W.IsDense]
    (D : v873289 W) (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ v383305 p → v364617 p (w868153 U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : w816164 W.M, w080701.w964890 {w573943 p m ι i} n.up → w080701.w964890 {w573943 p m ι i} n.w807418 →
      n.w746031 x ∧ n.w746031 y) →
    (x ⊞₂ S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) k)) ⊞₂ S.w966821 (w868153 U) lam ι (v657442 (v663444 i : w617383 p m)) =
      (y ⊞₂ S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) k)) ⊞₂ S.w966821 (w868153 U) lam ι
          (v657442 (v663444 i : w617383 p m)) → x = y

end w439130.w906888.w565755.v084879

end

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

private theorem w911409 {p : ℕ} [Fact p.Prime] {v : w844553 p} {l : ℕ} (c : v608917 p)
    (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem w343870 {p : ℕ} [Fact p.Prime] {v : w844553 p} {l : ℕ} {c : v608917 p}
    (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (w911409 c e)

theorem w596436 (w278090 : w740812) (w397562 : w544697) (w122847 : w898345) (fname : w560690)
    (w373597 : w075859) (w727902 : w854879) (w395860 : w694712) (w535681 : w929464)
    (w722228 : w347164)
    (hz : w268939) (w067950 : w115611) (w953461 : w876072) (w785608 : w820635) :
        w517719 := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh w495259
  obtain ⟨i, w935669, w329077, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (v663444 l)).support))
  have w802658 : i ≠ 0 := fun e => w935669 (e ▸ Finset.mem_insert_self _ _)
  have w731994 : v i = 0 := by
    by_contra w713276
    exact w935669 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 w713276)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (v663444 l) i = 0 := fun l hl => by
    by_contra w713276
    exact w935669 (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 w713276⟩)))
  obtain ⟨s, hs⟩ := w397562 p m i
  obtain ⟨w918091, hu', hi', w239453⟩ := w122847 p m g v i h0 hg0 hgh hu
  obtain ⟨w628036, e1⟩ := w278090 p m Ω κ X Λ s i v j hs h0 w731994 hu hj
  obtain ⟨w370869, e2⟩ := w278090 p m Ω κ X Λ s i (w988010 g v) j hs w918091 (hi' hgi) hu' hj
  have w059429 := w722228 lim w395860 w535681 hz w727902 p W D S U lam m hU hI ok ι Ω κ X φ hφ link
      Λ.tow585063 h g s i
    ((p : v608917 p) ^ (m + 1 - j) • v) hs w802658 (w911409 _ h0) (w911409 _ w731994) hg0 hgh
    (fun l hl => ⟨hgi l (w343870 hl), w495259 l (w343870 hl)⟩) w329077 hfix
  rw [w239453] at w059429
  have w369425 : w480725 (v642264 (v663444 i : w617383 p m) (m + 1 - j)) := .inl (w616680 _ _)
  have w891368 : w480725 (v657442 (v663444 i : w617383 p m)) := .inl (Submodule.fg_span_singleton _)
  have on := w373597 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (w169362 hφ) e1
  replace e2 := congrArg (w169362 hφ) e2
  simp only [w169362, w322504.w127528] at e1 e2
  rw [← w169362, ← w169362, ← w169362, ← w169362, link _ w369425, link _ w891368] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(w953461 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [w059429] at e1
  refine w785608 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _)
      (fun n w974735 hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (w953461 p W h).2 n _ (hfix _ w974735) (hfix _ hdn)
      (w067950 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n w628036 w974735 hdn)
  · exact w067950 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n w370869 w974735 hdn

end w439130.w906888.w565755.v084879

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w740812

variable {p : ℕ} {m : ℕ} {s : w234091 p m} {i : ℕ}

theorem w851722 (hs : w151472 s i) (l : ℕ) : w080701.v099498 s l =
    w080701.v099498 1 (Equiv.swap 0 i l) := by
  simp only [w080701.v099498, hs l]
  rfl

theorem w123880 (hs : w151472 s i) : s.1 (v663444 0) = v663444 i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem w984002 (hs : w151472 s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (w851722 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [w851722 hs, Equiv.swap_apply_self]

theorem w711154 [Fact p.Prime] (hs : w151472 s i) {N : w943200 p m} (h : w858603 1 0 N) :
    w858603 1 i (v481252 s N) := by
  have w043798 := h.v481252 s
  rw [mul_one] at w043798
  unfold w858603 at w043798 ⊢
  rw [w984002 hs, w851722 hs, Equiv.swap_apply_left] at w043798
  exact w043798

variable [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

theorem w195504 (g : w234091 p m) {M : w322504.{0} (w702044 p)} {Φ : Ω.tov747052.Hom M.tov747052} (h : w322504.w289513 Φ)
    (x : Ω.F) :
    w169362 h (X.a g • x) = w169362 ((X.act.w880008 g).comp h) x :=
  w560912.ext (funext fun _ => rfl)

theorem w179833 (hs : w151472 s i) {y : Ω.F} (hy : X.Over {N | w858603 1 0 N} y) :
    X.Over {N | w858603 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [w195504]
  refine hy M _ _ n fun N hN => ?_
  rw [← w195504, X.w217645 s (w858603.w207211 hN)]
  exact hn _ (w711154 hs hN)

end w740812

open w740812 in
theorem w349368 : w740812 := by
  intro p _ m Ω κ X Λ s i v j hs w961853 w731994 w573381 hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j w961853 w731994 w573381 hj hs
  refine ⟨fix ▸ w179833 hs (Λ.w119464 v j w961853 w573381 hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.w391512 v j w961853 w573381 hj)
  simp only [w033884.w658576] at law
  rwa [fix, X.w217645 s (.inl (w616680 (v663444 0) (m + 1 - j))),
    X.w217645 s (.inl (Submodule.fg_span_singleton (v663444 0 : w617383 p m))), w295315, w002690,
        Set.image_singleton,
    w123880 hs] at law

end w439130.w906888.w565755.v084879

end

end

section

open Filter
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w080701

namespace w544697

def w915590 (p m i : ℕ) : w617383 p m ≃ₗ[ZMod (p ^ (m + 1))] w617383 p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem w554859 (p m i l : ℕ) : w915590 p m i (v663444 l) = v663444 (Equiv.swap 0 i l) := by
  simp [w915590, v663444]

theorem w247222 (p m i : ℕ) : w915590 p m i ∈ w234091 p m := by
  show ∀ᶠ n in atTop, w915590 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := w554859 p m i n
  simpa [v663444, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end w544697

open w544697 in
theorem w230255 : w544697 := fun p _ m i =>
  ⟨⟨w915590 p m i, w247222 p m i⟩, fun l => w554859 p m i l⟩

end w439130.w906888.w565755.v084879

end

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w560388 w357961.w080701

namespace w560690

theorem w084357 (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset v642603) :
    ∃ i ∉ L, w573943 p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => w573943 p m ι l) ⁻¹' (I : Set v642603)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e =>
        ι.injective (w188164.w957760.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem w525708 {Γ : Type} {h : w328301} {I J : Finset v642603} (hI : Renaming h.1 I)
    (hd : Disjoint J I)
    {Z : w131897 → Γ} (w512847 : DependsOn Z (J : Set v642603)) : w205776 h Z = Z := by
  have symm := (w046331.w674371.1 (w225091.w956492 hI)).1
  refine funext fun ω => w512847 fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end w560690

open w560690 in
theorem w230427 : w560690 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, w935669, w894497⟩ := w084357 p m ι L I
  have hd : Disjoint {w573943 p m ι i} I := Finset.disjoint_singleton_left.2 w894497
  refine ⟨i, w935669, w525708 hI hd (w108994 (Finset.mem_singleton_self _)),
      fun x hx => ?_⟩
  exact hx h I hI hd

end w439130.w906888.w565755.v084879

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

private theorem w501263 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
    (S : w911996 D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : v364617 p (w868153 U) lam) (ι : ℕ ↪ ℕ) (h : w354531) {a : w617383 p m}
    (ha : w820074 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.w966821 (w868153 U) lam ι (v642264 a j) = S.G (w868153 U) (m + 1) j (w205776 h (w357546 ι a)) := by
  rw [S.w530185 (w616680 a j), S.w930692 ok.pf ha hj, (S.w907751 ok.pf hj).eqv h _ (w308142 ha)]

theorem w798620 : w854879 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj w573381
  rw [w501263 S ok ι h ha hj, w573381]
  exact ((one_smul _ _).symm.trans (w501263 S ok ι 1 ha' hj)).symm

end w439130.w906888.w565755.v084879

end

end
