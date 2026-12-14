module

public import P.M31024

import P.M19421

namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (move v480196)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w745077)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.w975521
export _root_.w357961.w080701.w975521 (w851228)
end w357961.w534253.w357961.w080701.w975521
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w839758 w374223)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w352282
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w352282

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

section Frames

omit [Fact p.Prime]

def w381272 (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : w234091 p j :=
  let t : w617383 p j →ₗ[ZMod (p ^ (j + 1))] w617383 p j :=
    (Finsupp.lapply a).smulRight (v663444 b) + (Finsupp.lapply c).smulRight (v663444 d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt])
      (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩

theorem w192244 {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : w617383 p j) :
    (w381272 p j h).1 x = x + (x a • v663444 b + x c • v663444 d) := rfl

def w598421 (p j a b : ℕ) : w234091 p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem w860378 (a b l : ℕ) : (w598421 p j a b).1 (v663444 l) = v663444 (Equiv.swap a b l) := by
  simp [w598421]

def w229827 (p j i : ℕ) : w234091 p j :=
  w381272 p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

def w470425 (p j i : ℕ) : w234091 p j :=
  w381272 p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)

def w987911 (p j i : ℕ) : w234091 p j := w598421 p j 0 (2 * i + 2) * w598421 p j 1 (2 * i + 3)

theorem w875652 (g h : w234091 p j) (l : ℕ) : v099498 (g * h) l = g.1 (v099498 h l) := rfl

theorem w299053 (i : ℕ) : v099498 (w229827 p j i) (2 * i + 2) = v663444 0 + v663444 (2 * i + 2) ∧
    v099498 (w229827 p j i) (2 * i + 3) = v663444 1 + v663444 (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → v099498 (w229827 p j i) l = v663444 l := by
  have a₁ : 2 + 2 * i ≠ 2 * i + 3 := by omega
  have a₂ : 2 * i + 3 ≠ 2 + 2 * i := by omega
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;>
    simp [v099498, w229827, w192244, Finsupp.single_apply, a₁, a₂, add_comm]
  rw [if_neg (by omega), if_neg h₂, add_zero]

theorem w822786 (i : ℕ) :
    v099498 (w470425 p j i) 0 = v663444 0 + v663444 (2 * i + 2) ∧ v099498 (w470425 p j i) 1 = v663444 1 + v663444 (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → v099498 (w470425 p j i) l = v663444 l := by
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;> simp [v099498, w470425, w192244, *]

theorem w124516 (i : ℕ) :
    v099498 (w987911 p j i) 0 = v663444 (2 * i + 2) ∧ v099498 (w987911 p j i) 1 = v663444 (2 * i + 3) ∧
    v099498 (w987911 p j i) (2 * i + 2) = v663444 0 ∧ v099498 (w987911 p j i) (2 * i + 3) = v663444 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → v099498 (w987911 p j i) l = v663444 l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h₁ h₂ h₃ h₄ => ?_⟩ <;>
    simp [w987911, w875652, w860378, Equiv.swap_apply_def, *]

end Frames

theorem w574996 (g : w234091 p j) (a : w617383 p j) : w205776 (w687699 _ w509575 g) (w864189 a) = w864189 (g.1 a) :=
  w257700 w509575 (w176721 p j) g a

def w308885 (g : w234091 p j) (a b : ℕ) : w036615 := ⟨w687699 _ w509575 g, w112442 p j a b⟩

private theorem w570000 (g : w234091 p j) (a b : ℕ) :
    w205776 (w687699 _ w509575 g) (v908891 (w694725 p j a) (w694725 p j b)) = v908891 (w864189 (v099498 g a)) (w864189 (v099498 g b)) := by
  simp only [v099498, ← w574996]; rfl

theorem w348624 (g : w234091 p j) {a b : ℕ} (h : a ≠ b) :
    (w308885 g a b).Is (v908891 (w864189 (v099498 g a)) (w864189 (v099498 g b))) := by
  simpa [w036615.move, w036615.v114596, w308885, w570000] using
    w063112.w745077 (w928487 (p := p) (j := j) h).is (w687699 _ w509575 g)

theorem w806593 (g : w234091 p j) {a b : ℕ} (h : a ≠ b) :
    (w308885 g a b).v480196 W = (w636091 w509575 g a).v480196 W ⊞₂ (w636091 w509575 g b).v480196 W := by
  simp only [w036615.v480196, w308885, w636091, w112442]
  rw [w839758 (by simpa [w325307 (p := p) (j := j)] using h)]
  exact W.w648701 _ _ _

theorem w988908 (g : w234091 p j) {a b : ℕ} (h : a ≠ b) :
    w369767 (v908891 (w864189 (v099498 g a)) (w864189 (v099498 g b))) :=
  w570000 g a b ▸ (w928487 (p := p) (j := j) h).w405995.w205776 (w687699 _ w509575 g)

theorem w409777 (i : ℕ) : (w308885 (w229827 p j i) 0 1).v480196 W = w112213 W j (2 * i + 2) (2 * i + 3) := by
  have w513829 := w928487 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have hd : Disjoint (w112442 p j 0 1) (w112442 p j (2 * i + 2) (2 * i + 3)) :=
    w288986 (by omega)
  have hR : Renaming (w687699 _ w509575 (w229827 p j i)).1
      (w112442 p j 0 1 ∪ w112442 p j (2 * i + 2) (2 * i + 3)) := by
    refine (w374223 w509575 (w176721 p j) (s := {0, 1, 2 * i + 2, 2 * i + 3})
      fun l hl => ?_).mono ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact (w299053 i).2.2 l (by omega) (by omega)
    · intro n hn
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hn
      obtain ⟨l, hl, rfl⟩ | ⟨l, ⟨k, hk, hl⟩, rfl⟩ := hn
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [w112442, w652317]
      · simp only [w229827, w192244, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_singleton] at hk hl
        rcases hk with rfl | rfl | rfl | rfl <;> split_ifs at hl <;> simp_all [w112442, w652317]
  simp only [w036615.v480196, w308885]
  rw [w513829.w841144 hd]
  have w086941 : w687699 _ w509575 (w229827 p j i) • w457746 W (w112442 p j 0 1 ∪ w112442 p j (2 * i + 2) (2 * i + 3)) =
      w457746 W (w112442 p j 0 1 ∪ w112442 p j (2 * i + 2) (2 * i + 3)) :=
    (w036615.w787614 (B := ⟨_, _⟩) (B' := w036615.v114596 _) hR.w901088.2).trans (one_smul _ _)
  rw [show ∀ (g : w328301) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.w648701, w086941,
    w700113 _ w513829.is.v807956, w112213, w654201]
  congr 2
  rw [w570000, (w299053 i).1, (w299053 i).2.1]
  funext ω
  exact Prod.ext (by simp [w964112]) (by simp [w964112])

theorem w778791 (i : ℕ) : (w308885 (w229827 p j i) 0 1).Is (w835325 p j 0 1) := by
  have := w348624 (w229827 p j i) (a := 0) (b := 1) zero_ne_one
  rwa [(w299053 i).2.2 0 (by omega) (by omega), (w299053 i).2.2 1 (by omega) (by omega)] at this

theorem w851228 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : w131897) :
    v724479 q l x = v724479 q l y ↔ x (v558972 q l) = y (v558972 q l) :=
  w975521.w851228 hq

theorem w697222 {g : w234091 p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : v099498 g m = v663444 0)
    (h₁ : v099498 g m' = v663444 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → v099498 g l = v663444 l) :
    (w308885 g 0 1).w511153 = v187697 (w112442 p j m m') := by
  obtain ⟨d, hd⟩ := (w666990.w902114 g).exists
  set σ := (w687699 _ w509575 g).1.symm
  have w434291 : ∀ n, (∀ l, w652317 p j l ≠ n) → ∀ z, σ z n = z n := fun n hn z =>
    congrFun ((w480470 w509575 (w176721 p j) hd).v308409.1 z) ⟨n, fun hm => by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm; exact hn l e⟩
  have w043798 : ∀ {l l'}, v099498 g l = v663444 l' → ∀ x y : w131897,
      (σ x (w652317 p j l) = σ y (w652317 p j l) ↔ x (w652317 p j l') = y (w652317 p j l')) := fun {l l'} e x y => by
    rw [← w851228 (w176721 p j), ← w851228 (w176721 p j), ← w077818, ← w077818]
    have t := w574996 g (v663444 l)
    rw [show g.1 (v663444 l) = v663444 l' from e] at t
    rw [w694725, w694725, ← t]; rfl
  have w678282 : ∀ {a b n}, (∀ l, w652317 p j l ≠ n) → n ∉ w112442 p j a b := fun hn => by
    simp [w112442, fun l => (hn l).symm]
  have out : ∀ {a b l}, w652317 p j l ∉ w112442 p j a b ↔ l ≠ a ∧ l ≠ b := by simp [w112442, w325307]
  ext x y
  constructor <;> intro e <;> funext ⟨n, hn⟩ <;>
    rcases em (∃ l, w652317 p j l = n) with ⟨l, rfl⟩ | hl <;>
    try (push_neg at hl; simpa [w308885, σ, w434291 n hl] using congrFun e ⟨n, w678282 hl⟩)
  · obtain ⟨la, lb⟩ := out.1 hn
    rcases eq_or_ne l 0 with rfl | w702372
    · exact (w043798 h₀ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l1
    · exact (w043798 h₁ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (w043798 (h l w702372 l1 la lb) x y).1 (congrFun e ⟨_, out.2 ⟨w702372, l1⟩⟩)
  · obtain ⟨w702372, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (w043798 h₀ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | w424811
    · exact (w043798 h₁ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (w043798 (h l w702372 l1 lm w424811) x y).2 (congrFun e ⟨_, out.2 ⟨lm, w424811⟩⟩)

omit [Fact p.Prime] in
theorem w084357 (I : Finset v642603) :
    ∃ m, ∀ i ≥ m, Disjoint (w112442 p j (2 * i + 2) (2 * i + 3)) I := by
  have hE : ∀ l, w509575 l = 2 * l := fun _ => rfl
  refine ⟨I.sup Prod.snd + 1, fun i hi => Finset.disjoint_left.2 fun n hn hI => ?_⟩
  have h₁ : n.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hI
  simp only [w112442, Finset.mem_union, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp only [w652317, v558972, hE] at h₁ <;> omega

theorem w055356 (g : w234091 p j) (a : ℕ) (θ : ℝ≥0) :
    v821188 W w509575 g (Finsupp.single a (-(θ : ℝ))) = θ • (w636091 w509575 g a).v480196 W := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [v821188, w381257]
  · rw [v821188, Finsupp.support_single_ne_zero _ (by simpa using hθ)]
    simp [w381257, w499190, Real.toNNReal_eq_zero.2 (by simp : -(θ : ℝ) ≤ 0)]

def w496734 (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem w995095 (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    w496734 s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [w496734, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem w886486 {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    w496734 {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  simp [w496734, Finset.sum_pair h]

abbrev w467740 (g : w234091 p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s)

omit [Fact p.Prime] in
theorem w493899 {g g' : w234091 p j} {a b a' b' : ℕ} (h : v099498 g a = v099498 g' a') (h' : v099498 g b = v099498 g' b') :
    w467740 g {a, b} = w467740 g' {a', b'} := by
  simp [w467740, Set.image_insert_eq, h, h']

omit [Fact p.Prime] in
theorem w094216 (g : w234091 p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : v099498 g l ∈ w467740 g s :=
  Submodule.subset_span ⟨l, h, rfl⟩

omit [Fact p.Prime] in
theorem w460078 {g g' : w234091 p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, v099498 g l ∈ w467740 g' s')
    (h' : ∀ l ∈ s', v099498 g' l ∈ w467740 g s) : w467740 g s = w467740 g' s' :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl)
    (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h' l hl)

def w685684 (G : w583508 W j) (g : w234091 p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F :=
  closure {x | w160238 G g (w496734 s ϱ) x}

theorem w685684.w314685 {G : w583508 W j} {g : w234091 p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ w685684 G g s ϱ) : x ∈ w996485 G g :=
  closure_mono (fun y (hy : w160238 G g (w496734 s ϱ) y) => (⟨w496734 s ϱ, hy⟩ : ∃ β, w160238 G g β y)) h

theorem w669379 {G : w583508 W j} {g : w234091 p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : w160238 G g β x) :
    x ∈ w996485 G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {g g' : w234091 p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

theorem w703280 (e : w467740 g s = w467740 g' s') (hx : w160238 G g (w496734 s ϱ) x) : w160238 G g' (w496734 s' ϱ) x :=
  hx.congr h hG (w302057 h hG g g' s s' e ϱ _ _ (w995095 s ϱ) (w995095 s' ϱ))

theorem w685684.v657442 (e : w467740 g s = w467740 g' s') (hx : x ∈ w685684 G g s ϱ) : x ∈ w685684 G g' s' ϱ :=
  closure_mono (fun _ hy => w703280 h hG e hy) hx

theorem w685684.move (hx : x ∈ w685684 G g s ϱ) (g' : w234091 p j) : w687699 _ w509575 g' • x ∈ w685684 G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F (w687699 _ w509575 g')).continuous hx fun y hy =>
    hy.move h hG g'

theorem w685684.box (hd : Disjoint s s') (hx : x ∈ w685684 G g s ϱ) (hy : y ∈ w685684 G g s' ϱ) :
    x ⊞₂ y ∈ w685684 G g (s ∪ s') ϱ := by
  rw [w685684, show w496734 (s ∪ s') ϱ = w496734 s ϱ + w496734 s' ϱ by simp [w496734, Finset.sum_union hd]]
  exact map_mem_closure₂ w327532 hx hy fun a ha b hb => ha.box h hG hb

end w357961.w534253.w357961.w080701.w352282
