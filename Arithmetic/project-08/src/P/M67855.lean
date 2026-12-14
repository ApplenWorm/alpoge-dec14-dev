module

public import P.M24654

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w352282
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

section Frames
omit [Fact p.Prime]
def w381272 (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : w234091 p j :=
  let t : w617383 p j →ₗ[ZMod (p ^ (j + 1))] w617383 p j :=
    (Finsupp.lapply a).smulRight (v663444 b) + (Finsupp.lapply c).smulRight (v663444 d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt]) (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩
theorem w192244 {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : w617383 p j) :
    (w381272 p j h).1 x = x + (x a • v663444 b + x c • v663444 d) := rfl
def w598421 (p j a b : ℕ) : w234091 p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩
theorem w860378 (a b l : ℕ) : (w598421 p j a b).1 (v663444 l) = v663444 (Equiv.swap a b l) := by simp [w598421]

def w229827 (p j i : ℕ) : w234091 p j := w381272 p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)
def w470425 (p j i : ℕ) : w234091 p j := w381272 p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)
def w987911 (p j i : ℕ) : w234091 p j := w598421 p j 0 (2 * i + 2) * w598421 p j 1 (2 * i + 3)

theorem w875652 (g h : w234091 p j) (l : ℕ) : v099498 (g * h) l = g.1 (v099498 h l) := rfl
theorem w299053 (i : ℕ) : v099498 (w229827 p j i) (2 * i + 2) = v663444 0 + v663444 (2 * i + 2) ∧
    v099498 (w229827 p j i) (2 * i + 3) = v663444 1 + v663444 (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → v099498 (w229827 p j i) l = v663444 l :=
  ⟨by rw [add_comm (v663444 0)]; simp [w229827, w192244], by rw [add_comm (v663444 1)]; simp [w229827, w192244], fun l h h' => by
    simp [w229827, w192244, h.symm, h'.symm]⟩
theorem w822786 (i : ℕ) : v099498 (w470425 p j i) 0 = v663444 0 + v663444 (2 * i + 2) ∧ v099498 (w470425 p j i) 1 = v663444 1 + v663444 (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → v099498 (w470425 p j i) l = v663444 l :=
  ⟨by simp [w470425, w192244], by simp [w470425, w192244], fun l h h' => by
    simp [w470425, w192244, h.symm, h'.symm]⟩
theorem w124516 (i : ℕ) : v099498 (w987911 p j i) 0 = v663444 (2 * i + 2) ∧ v099498 (w987911 p j i) 1 = v663444 (2 * i + 3) ∧
    v099498 (w987911 p j i) (2 * i + 2) = v663444 0 ∧ v099498 (w987911 p j i) (2 * i + 3) = v663444 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → v099498 (w987911 p j i) l = v663444 l := by
  simp +contextual [w987911, w875652, w860378, Equiv.swap_apply_def]
end Frames

theorem w574996 (g : w234091 p j) (a : w617383 p j) : w205776 (w687699 _ w509575 g) (w864189 a) = w864189 (g.1 a) := w257700 w509575 (w176721 p j) g a
def w308885 (g : w234091 p j) (a b : ℕ) : w036615 := ⟨w687699 _ w509575 g, w112442 p j a b⟩
theorem w348624 (g : w234091 p j) {a b : ℕ} (h : a ≠ b) : (w308885 g a b).Is (v908891 (w864189 (v099498 g a)) (w864189 (v099498 g b))) := by
  rw [w036615.Is, ← w574996, ← w574996]
  exact (w651897 (w687699 _ w509575 g) (w835325 p j a b)).trans (congrArg _ (w928487 h).is)
theorem w806593 (g : w234091 p j) {a b : ℕ} (h : a ≠ b) :
    (w308885 g a b).v480196 W = (w636091 w509575 g a).v480196 W ⊞₂ (w636091 w509575 g b).v480196 W :=
  (w765380 (w687699 _ w509575 g) (by simpa [w325307] using h)).w076362.2.1
theorem w988908 (g : w234091 p j) {a b : ℕ} (h : a ≠ b) : w369767 (v908891 (w864189 (v099498 g a)) (w864189 (v099498 g b))) := by
  rw [← w574996, ← w574996]
  exact (w928487 h).w405995.w205776 _

theorem w409777 (i : ℕ) : (w308885 (w229827 p j i) 0 1).v480196 W = w112213 W j (2 * i + 2) (2 * i + 3) := by
  have w876644 : Renaming (w687699 _ w509575 (w229827 p j i)).1 (w112442 p j 0 1 ∪ w112442 p j (2 * i + 2) (2 * i + 3)) := by
    refine (w374223 w509575 (w176721 p j) (s := {2 * i + 2, 2 * i + 3}) fun l hl =>
      (w299053 i).2.2 l (fun e => hl (by simp [e])) fun e => hl (by simp [e])).mono ?_
    have s₁ := Finsupp.support_add (g₁ := (v663444 0 : w617383 p j)) (g₂ := v663444 (2 * i + 2))
    have s₂ := Finsupp.support_add (g₁ := (v663444 1 : w617383 p j)) (g₂ := v663444 (2 * i + 3))
    have s₃ := fun l : ℕ => Finsupp.support_single_subset (a := l) (b := (1 : ZMod (p ^ (j + 1))))
    rw [← (w299053 i).1] at s₁
    rw [← (w299053 i).2.1] at s₂
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hn
    obtain ⟨l, rfl | rfl, rfl⟩ | ⟨l, ⟨_, rfl | rfl, hl⟩, rfl⟩ := hn
    · simp [w112442]
    · simp [w112442]
    · rcases Finset.mem_union.1 (s₁ hl) with h | h <;> simp [w112442, Finset.mem_singleton.1 (s₃ _ h)]
    · rcases Finset.mem_union.1 (s₂ hl) with h | h <;> simp [w112442, Finset.mem_singleton.1 (s₃ _ h)]
  have s := (w765380 (w687699 _ w509575 (w229827 p j i))
    (w288986 (p := p) (j := j) (a := 0) (b := 1) (c := 2 * i + 2) (d := 2 * i + 3) (by omega))).w076362 (W := W)
  rw [w308885, s.2.2, ← w308885, (w348624 _ (by omega)).top,
    w036615.w787614 (B := ⟨_, _⟩) (B' := w036615.v114596 _) w876644.w901088.2,
    w953222, (w299053 i).1, (w299053 i).2.1, w864189, w864189, w964112, w964112]
  rfl
theorem w778791 (i : ℕ) : (w308885 (w229827 p j i) 0 1).Is (w835325 p j 0 1) := by
  have := w348624 (w229827 p j i) zero_ne_one
  rwa [(w299053 i).2.2 0 (by omega) (by omega), (w299053 i).2.2 1 (by omega) (by omega)] at this

theorem w851228 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : w131897) : v724479 q l x = v724479 q l y ↔ x (v558972 q l) = y (v558972 q l) := by
  have : Setoid.ker (v724479 q l) x y ↔ w253013 {v558972 q l} x y := by rw [w583069 hq l]; rfl
  exact this.trans ⟨fun e => congrFun e ⟨_, Finset.mem_singleton_self _⟩,
    fun e => funext fun ⟨n, hn⟩ => by obtain rfl := Finset.mem_singleton.1 hn; exact e⟩

theorem w697222 {g : w234091 p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : v099498 g m = v663444 0) (h₁ : v099498 g m' = v663444 1)
    (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → v099498 g l = v663444 l) : (w308885 g 0 1).w511153 = v187697 (w112442 p j m m') := by
  obtain ⟨d, hd⟩ := (w666990.w902114 g).exists
  have w876644 := (w480470 w509575 (w176721 p j) hd).v308409
  ext x y
  have named : ∀ l l', v099498 g l = v663444 l' → ((w687699 _ w509575 g).1.symm x (w652317 p j l) = (w687699 _ w509575 g).1.symm y (w652317 p j l) ↔
      x (w652317 p j l') = y (w652317 p j l')) := fun l l' e => by
    rw [← w851228 (w176721 p j), ← w851228 (w176721 p j), ← w077818, ← w077818]
    have := w574996 g (v663444 l)
    rw [show g.1 (v663444 l) = v663444 l' from e] at this
    rw [w694725, w694725, ← this]
    rfl
  have other : ∀ n, (∀ l, w652317 p j l ≠ n) → ∀ z, (w687699 _ w509575 g).1.symm z n = z n := fun n hn z =>
    congrFun (w876644.1 z) ⟨n, fun h => let ⟨l, _, e⟩ := Finset.mem_image.1 h; hn l e⟩
  have w278090 : ∀ a b n, (∀ l, w652317 p j l ≠ n) → n ∉ w112442 p j a b := fun a b n hn h =>
    (Finset.mem_union.1 h).elim (fun e => hn a (Finset.mem_singleton.1 e).symm) fun e =>
      hn b (Finset.mem_singleton.1 e).symm
  have mem : ∀ a b l, w652317 p j l ∉ w112442 p j a b ↔ l ≠ a ∧ l ≠ b := fun a b l => by simp [w112442, w325307]
  refine ⟨fun e => funext fun n => ?_, fun e => funext fun n => ?_⟩ <;> obtain ⟨n, hn⟩ := n <;>
    by_cases hl : ∀ l, w652317 p j l ≠ n
  · exact (other n hl x).symm.trans ((congrFun e ⟨n, w278090 0 1 n hl⟩).trans (other n hl y))
  · obtain ⟨l, rfl⟩ : ∃ l, w652317 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l 0 with rfl | l₀
    · exact (named m 0 h₀).1 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l₁
    · exact (named m' 1 h₁).1 (congrFun e ⟨_, (mem  _ _ _).2 (by omega)⟩)
    · exact (named l l (h l l₀ l₁ hn.1 hn.2)).1     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
  · exact (other n hl x).trans ((congrFun e ⟨n, w278090 m m' n hl⟩).trans (other n hl y).symm)
  · obtain ⟨l, rfl⟩ : ∃ l, w652317 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l m with rfl | l₀
    · exact (named l 0 h₀).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | l₁
    · exact (named l 1 h₁).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    · exact (named l l (h l hn.1 hn.2 l₀ l₁)).2     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)

omit [Fact p.Prime] in
theorem w084357 (I : Finset v642603) : ∃ m, ∀ i ≥ m, Disjoint (w112442 p j (2 * i + 2) (2 * i + 3)) I := by
  refine ⟨I.sup Prod.snd, fun i hi => ?_⟩
  have : ∀ l, i < l → w652317 p j l ∉ I := fun l hl h => by
    have : 2 * l ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    omega
  simp [w112442, this (2 * i + 2) (by omega), this (2 * i + 3) (by omega)]

theorem w055356 (g : w234091 p j) (a : ℕ) (θ : ℝ≥0) :
    v821188 W w509575 g (Finsupp.single a (-(θ : ℝ))) = θ • (w636091 w509575 g a).v480196 W := by
  rcases eq_or_ne θ 0 with rfl | h
  · simp [v821188, w381257]
  · rw [v821188, Finsupp.support_single _ (by simpa using h), w191323 (Finset.mem_singleton_self a) (by simp)]
    simp [w499190, Real.toNNReal_of_nonpos]

def w496734 (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)
theorem w995095 (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) : w496734 s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [w496734, Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem w886486 {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) : w496734 {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) :=
  Finset.sum_pair h
abbrev w467740 (g : w234091 p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' s)
omit [Fact p.Prime] in
theorem w493899 {g g' : w234091 p j} {a b a' b' : ℕ} (h : v099498 g a = v099498 g' a') (h' : v099498 g b = v099498 g' b') :
    w467740 g {a, b} = w467740 g' {a', b'} := by simp only [w467740, Finset.coe_pair, Set.image_pair, h, h']
omit [Fact p.Prime] in
theorem w094216 (g : w234091 p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : v099498 g l ∈ w467740 g s := Submodule.subset_span ⟨l, h, rfl⟩
omit [Fact p.Prime] in
theorem w460078 {g g' : w234091 p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, v099498 g l ∈ w467740 g' s') (h' : ∀ l ∈ s', v099498 g' l ∈ w467740 g s) :
    w467740 g s = w467740 g' s' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl))
    (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h' l hl))
def w685684 (G : w583508 W j) (g : w234091 p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F := closure {x | w160238 G g (w496734 s ϱ) x}

theorem w685684.w314685 {G : w583508 W j} {g : w234091 p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F} (h : x ∈ w685684 G g s ϱ) : x ∈ w996485 G g :=
  closure_mono (fun _ hx => by exact ⟨_, hx⟩) h
theorem w669379 {G : w583508 W j} {g : w234091 p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : w160238 G g β x) : x ∈ w996485 G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) {G : w583508 W j} (hG : w767388 D η l j G)
  {g g' : w234091 p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}
include h hG
theorem w703280 (e : w467740 g s = w467740 g' s') (hx : w160238 G g (w496734 s ϱ) x) : w160238 G g' (w496734 s' ϱ) x :=
  hx.congr h hG (w302057 h hG g g' s s' e ϱ _ _ (w995095 s ϱ) (w995095 s' ϱ))
theorem w685684.v657442 (e : w467740 g s = w467740 g' s') (hx : x ∈ w685684 G g s ϱ) : x ∈ w685684 G g' s' ϱ :=
  closure_mono (fun _ hx => w703280 h hG e hx) hx
theorem w685684.move (hx : x ∈ w685684 G g s ϱ) (g' : w234091 p j) : w687699 _ w509575 g' • x ∈ w685684 G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul _ (w687699 _ w509575 g')).continuous hx fun _ hx => hx.move h hG g'
theorem w685684.box (hd : Disjoint s s') (hx : x ∈ w685684 G g s ϱ) (hy : y ∈ w685684 G g s' ϱ) : x ⊞₂ y ∈ w685684 G g (s ∪ s') ϱ :=
  map_mem_closure₂ (f := (· ⊞₂ ·)) w327532 hx hy fun _ hx _ hy => by
    rw [Set.mem_ofPred_eq, w496734, Finset.sum_union hd]
    exact hx.box h hG hy

end w357961.w080701.w352282
