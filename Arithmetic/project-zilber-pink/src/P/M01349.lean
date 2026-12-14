module

public import P.M37203

namespace w357961.w534253.w357961.w080701.w696799
export _root_.w357961.w080701.w696799 (w392085)
end w357961.w534253.w357961.w080701.w696799
namespace w357961.w534253.w357961.w080701.w036615
export _root_.w357961.w080701.w036615 (w662836)
end w357961.w534253.w357961.w080701.w036615
namespace w357961.w534253.w357961.w080701.w352282
export _root_.w357961.w080701.w352282 (w670696 w673262 w078698)
end w357961.w534253.w357961.w080701.w352282
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w890365)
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
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {η l : ℝ} {D : v873289 W} {G : w583508 W j}

section w052702
variable {M : w322504.{0} (w702044 p)} {B : w052702 p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : v954643 p}
theorem w823771 (i : ℕ) : w736061 p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, (eventually_ne_atTop i).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun h (Finsupp.single i 1)
  · simp [e, Finsupp.single_apply, hn.symm]
theorem w304307 (hγ : w485894 p γ) (hy : B.w543273 y) {i : ℕ} (hd : d i ≠ 0) :
    w903466.w478944 (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  ((B.w224517 hγ (w823771 i) hd).w584887 y).1 ((hy.w740982 hγ).2.2 d _ (w823771 i) hd)
theorem w354719 (hγ : w485894 p γ) (hy : B.w543273 y) (hy' : B.w543273 y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h0
    exact hd (Finsupp.ext h0)
  have o := B.w224517 hγ (w823771 i) hi
  rw [w661912 _ y', ← w903466.w478944.v084743 o (w304307 hγ hy' hi) (w304307 hγ hy hi),
    w661912 y' y]
theorem w271259 (hγ : w485894 p γ) (hy : B.w543273 y) (hy' : B.w543273 y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have w030349 : d' ≠ 0 := by simpa using ind.ne_zero 1
  have o := B.w224517 hγ (w823771 i) hd
  have q : w903466.w478944 (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [w903466.w478944, w044525, B.w219161 hγ hγ ind,
      B.w620473 hγ hγ (w823771 i) w030349 (by simpa using hd'), add_zero]
  have hz := w903466.w478944.box o (w304307 hγ hy' hd) q
  have w315725 := w903466.w478944.box o (w304307 hγ hy' hd) (w304307 hγ hy hd)
  rw [w661912 (y ⊞₂ B.F γ d), ← w903466.w478944.v084743 o hz (w304307 hγ hy hd),
    w354719 hγ hy' hy w030349, w903466.w478944.v084743 o w315725 q, w661912 y' y, w661912 (B.F γ d')]
end w052702

private theorem w924013 {I : Finset v642603} {a b : w131897} : v187697 I a b ↔ ∀ n ∉ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩
private theorem w583192 {I : Finset v642603} {a b : w131897} : w253013 I a b ↔ ∀ n ∈ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem w149423 {γ : w328301} {J : Finset v642603} (hγ : Renaming γ.1 J) (I : Finset v642603) :
    Renaming γ.1 (J ∪ I) := by
  refine ⟨fun ω => w924013.2 fun n hn =>
    w924013.1 (hγ.1 ω) n fun h => hn (Finset.mem_union_left _ h),
    fun ω ω' e => w583192.2 fun n hn => ?_⟩
  by_cases w513829 : n ∈ J
  · exact w583192.1 (hγ.2 ω ω' (w583192.2 fun m hm =>
      w583192.1 e m (Finset.mem_union_left _ hm))) n w513829
  · rw [w924013.1 (hγ.1 ω) n w513829, w924013.1 (hγ.1 ω') n w513829]
    exact w583192.1 e n hn

omit [Fact p.Prime] in
theorem w408325 {γ : w328301} {I J : Finset v642603} (hγ : Renaming γ.1 I) (hd : Disjoint J I)
    {a b : w131897}
    (h : v187697 J a b) : v187697 J (γ.1 a) (γ.1 b) := by
  rw [w924013] at h ⊢
  intro n hn
  by_cases hI : n ∈ I
  · have hf : w253013 I a b := w583192.2 fun m hm => h m (Finset.disjoint_right.1 hd hm)
    exact w583192.1 (hγ.2 a b hf) n hI
  · rw [w924013.1 (hγ.1 a) n hI, w924013.1 (hγ.1 b) n hI]
    exact h n hn
private theorem w585121 (a b : w617383 p j) : w864189 (a + b) = fun ω => w864189 a ω + w864189 b ω := w964112 w509575 a b
private theorem w221433 (i : ℕ) : v099498 (w229827 p j i * w987911 p j i) 0 = v663444 0 + v663444 (2 * i + 2) ∧
    v099498 (w229827 p j i * w987911 p j i) 1 = v663444 1 + v663444 (2 * i + 3) ∧
    v099498 (w229827 p j i * w987911 p j i) (2 * i + 2) = v663444 0 ∧ v099498 (w229827 p j i * w987911 p j i) (2 * i + 3) = v663444 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → v099498 (w229827 p j i * w987911 p j i) l = v663444 l := by
  rw [w875652, w875652, w875652, w875652, (w124516 i).1, (w124516 i).2.1, (w124516 i).2.2.1,
    (w124516 i).2.2.2.1]
  exact ⟨(w299053 i).1, (w299053 i).2.1, (w299053 i).2.2 0 (by omega) (by omega),
    (w299053 i).2.2 1 (by omega) (by omega), fun l a b c d => by
      rw [w875652, (w124516 i).2.2.2.2 l a b c d]
      exact (w299053 i).2.2 l c d⟩
variable [W.IsDense] {O : w787681 D η l G} (h : w478944 p η l) (hG : w767388 D η l j G) {u Φ : W.M.F}
omit h hG in
theorem w977758.w252960 (hΦ : w977758 O u Φ) : w521195 Φ := by
  obtain ⟨Ξ, w264715, R⟩ := w996925 W j 2
  have zero : w485894 p 0 := w485894.const 0
  have n₀ := w309439 (D := D) (j := j + 1)
    (w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η l) (w107884 η l))
  have n₁ := w309439 (D := D) (j := j + 1)
    (w935758 (η := η) (l := l) (j := j) (ϱ := w452652 η l) zero)
  have u₀ := (w288083 (p := p) (j := j) 0).w405995
  have u₁ := (w288083 (p := p) (j := j) 1).w405995
  have on : w964890 (w112442 p j 0 1) (w964934 D η l j) :=
    (w070183 _).1.box _ (((w288083 0).w658189 (n₀.eqv.v062926 u₀)).mono Finset.subset_union_left) _
      (((w288083 1).w658189 (n₁.eqv.v062926 u₁)).mono Finset.subset_union_right)
  have w305471 : w623087 Ξ Φ (w964934 D η l j) := by
    rw [w623087, R.two 0 (by norm_num) 1 (by norm_num) zero_ne_one Φ _ hΦ.on on]
    exact hΦ.w305471
  have w403448 : w560912.w746031 Ξ w264715 (w964934 D η l j) :=
    (w543049 R.w224517).box _
      (R.w367966 D (w935758 (w107884 η l)) (a := 0) (by norm_num)) _
      (R.w367966 D (w935758 zero) (a := 1) (by norm_num))
  have := w623087.w252960 R.w224517 w403448 w305471 (w973160 n₀ n₁ (w928487 zero_ne_one).w405995) R.inv 0
  simpa using this
include h hG
theorem w472086 (g : w234091 p j) {a : w617383 p j} (ha : w135277 a ≠ 0) :
    O.T.b.w392085 g (O.G' a) = O.G' (g.1 a) := by
  rw [w787681.G', w787681.G', w787681.w779923, w787681.w779923, O.T.w250846, w482659,
    (w231176 h hG).eqv.w371603 g ha]
theorem w977758.move (hΦ : w977758 O u Φ) (g : w234091 p j) : w687699 _ w509575 g • Φ ∈ w685684 G g {0, 1} (w452652 η l) ∧
    O.w779923 (w687699 _ w509575 g • Φ) = w549718 O (v099498 g 0) (v099498 g 1) ∧ (w308885 g 0 1).w662836 (w687699 _ w509575 g • Φ) := by
  refine ⟨by simpa using w685684.move h hG hΦ.w144888 g, ?_, ?_⟩
  · have hb : ∀ x y, O.T.b.w392085 g (x ⊞₂ y) = O.T.b.w392085 g x ⊞₂ O.T.b.w392085 g y := fun x y => by
      simp only [w696799.w392085, w127528]
    have hs : ∀ (c : ℝ≥0) x, O.T.b.w392085 g (c • x) = c • O.T.b.w392085 g x := fun c x => by
      simp only [w696799.w392085, w919229]
    simp only [w787681.w779923]
    rw [← w482659, ← O.T.w250846, ← w787681.w779923, hΦ.w779923, w549718, w549718, hb, hs, hb,
      w472086 h hG g (w140190 0), w472086 h hG g (w140190 1),
      O.w844495 h hG (w107884 η l) g (w140190 0)]
  · simp only [w036615.w662836, w308885, inv_smul_smul]
    exact hΦ.on
theorem w142192 (O : w787681 D η l G) (g : w234091 p j) (a : ℕ) :
    G.up (j + 1) (w864189 (v099498 g a)) ∈ w996485 G g :=
  w669379 (w787681.w769052 h hG g a)
theorem w323053 (g : w234091 p j) (a b c d : ℕ) :
    (O.G' (v099498 g a) ⊞₂ O.G' (v099498 g b)) ⊞₂ (O.G' (v099498 g c) ⊞₂ O.G' (v099498 g d)) =
    O.w779923 ((G.up (j + 1) (w864189 (v099498 g a)) ⊞₂ G.up (j + 1) (w864189 (v099498 g b))) ⊞₂
      (G.up (j + 1) (w864189 (v099498 g c)) ⊞₂ G.up (j + 1) (w864189 (v099498 g d)))) := by
  have m := w142192 h hG O g
  have k := (w536074 h hG g).1
  simp only [w787681.G', w787681.w779923]
  rw [(w526243 h hG O.T (k.box _ (m a) _ (m b)) (k.box _ (m c) _ (m d))).2.1,
    (w526243 h hG O.T (m a) (m b)).2.1, (w526243 h hG O.T (m c) (m d)).2.1]
private theorem w786592 (g : w234091 p j) (s : Finset ℕ) :
    ∃ K : Set W.M.F, w062227 K ∧ ∀ l ∈ s, G.up (j + 1) (w864189 (v099498 g l)) ∈ K := by
  obtain ⟨K, f, m, -⟩ := w525773 (w703576.w618105 g s)
    (x := fun i : s => G.up (j + 1) (w864189 (v099498 g i))) fun i =>
      ⟨(w231176 h hG).w252960 _ (w439512.w858698 g i), (w231176 h hG).eqv.v062926 (w439512.w858698 g i)⟩
  exact ⟨K, f, fun l hl => m ⟨l, hl⟩⟩
theorem w591387 (i : ℕ) :
    w549718 O (v663444 0 + v663444 (2 * i + 2)) (v663444 1 + v663444 (2 * i + 3)) ⊞₂
      w549718 O (v663444 (2 * i + 2)) (v663444 (2 * i + 3)) =
      w549718 O (v663444 0) (v663444 1) ⊞₂ w549718 O (v663444 (2 * i + 2)) (v663444 (2 * i + 3)) := by
  have hψ := w107884 (p := p) η l
  have b₂ : v099498 (w470425 p j i) (2 * i + 2) = v663444 (2 * i + 2) := (w822786 i).2.2 _ (by omega) (by omega)
  have b₃ : v099498 (w470425 p j i) (2 * i + 3) = v663444 (2 * i + 3) := (w822786 i).2.2 _ (by omega) (by omega)
  have w806917 : ∀ {a b : w617383 p j}, w135277 a ≠ 0 → w135277 b ≠ 0 → O.Z.w543273 (w452652 η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.w338977.cone.smul _ _ (w102173 O h hG ha hb)
  have k₂ := w806917 (w140190 (2 * i + 2)) (w140190 (2 * i + 3))
  have w707688 : LinearIndependent (ZMod p) ![w135277 (v663444 0 : w617383 p j), w135277 (v663444 (2 * i + 2) : w617383 p j)] :=
    w618105 1 (show 0 ≠ 2 * i + 2 by omega)
  have li : LinearIndependent (ZMod p)
      ![w135277 (v663444 0 + v663444 (2 * i + 2) : w617383 p j), w135277 (v663444 (2 * i + 2) : w617383 p j)] := by
    simpa only [(w822786 i).1, b₂] using w618105 (w470425 p j i) (show 0 ≠ 2 * i + 2 by omega)
  have hB : w135277 (v663444 1 + v663444 (2 * i + 3) : w617383 p j) ≠ 0 := (w822786 i).2.1 ▸ w479567 (w470425 p j i) 1
  obtain ⟨K, f, m⟩ := w786592 h hG (w470425 p j i) {0, 1, 2 * i + 2, 2 * i + 3}
  obtain ⟨K₀, f₀, m₀⟩ := w786592 h hG 1 {0, 1, 2 * i + 2, 2 * i + 3}
  have le := (hG.w649889 h j.le_succ).2.1
  have e₁ := w323053 h hG (O := O) (w470425 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have e₀ := w323053 h hG (O := O) 1 0 1 (2 * i + 2) (2 * i + 3)
  rw [w062227.w573246 f (m 0 (by simp)) (m 1 (by simp)) (m (2 * i + 2) (by simp))
      (m (2 * i + 3) (by simp)),
    (w822786 i).1, (w822786 i).2.1, b₂, b₃, w585121, w585121,
    le _ _ (w928487 (p := p) (j := j) (a := 0) (b := 2 * i + 2) (by omega)).w405995,
    le _ _ (w928487 (p := p) (j := j) (a := 1) (b := 2 * i + 3) (by omega)).w405995] at e₁
  rw [w062227.w573246 f₀ (m₀ 0 (by simp)) (m₀ 1 (by simp)) (m₀ (2 * i + 2) (by simp))
    (m₀ (2 * i + 3) (by simp))] at e₀
  simp only [w549718]
  rw [w271259 hψ (w806917 (by simpa using li.ne_zero 0) hB) k₂ li (i := 0)
      (by simp [w486378, w688438])
      (by simp [w688438, Finsupp.single_apply]),
    w271259 hψ (w806917 (w140190 0) (w140190 1)) k₂ w707688 (i := 0) (by simp [w688438])
      (by simp [w688438, Finsupp.single_apply]),
    w486378, O.Z.w357752 hψ w707688, ← w658576, ← w658576, e₁.trans e₀.symm]
  rfl
theorem w977758.flat (hΦ : w977758 O u Φ) (i : ℕ) :
    w687699 _ w509575 (w229827 p j i * w987911 p j i) • Φ ⊞₂ w687699 _ w509575 (w987911 p j i) • Φ =
    Φ ⊞₂ w687699 _ w509575 (w987911 p j i) • Φ := by
  have f := w221433 (p := p) (j := j) i
  have b₂ : v099498 (w470425 p j i) (2 * i + 2) = v663444 (2 * i + 2) := (w822786 i).2.2 _ (by omega) (by omega)
  have b₃ : v099498 (w470425 p j i) (2 * i + 3) = v663444 (2 * i + 3) := (w822786 i).2.2 _ (by omega) (by omega)
  have w636913 := hΦ.move h hG (w229827 p j i * w987911 p j i)
  have w922812 := hΦ.move h hG (w987911 p j i)
  rw [f.1, f.2.1] at w636913
  rw [(w124516 i).1, (w124516 i).2.1] at w922812
  have hd : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  have xA :=
    w685684.v657442 h hG (w493899 (f.1.trans (w822786 i).1.symm) (f.2.1.trans (w822786 i).2.1.symm)) w636913.1
  have xC := w685684.v657442 h hG (w493899 ((w124516 i).1.trans b₂.symm) ((w124516 i).2.1.trans b₃.symm)) w922812.1
  have w146665 := w685684.v657442 h hG (g' := 1) (w493899 (w124516 i).1 (w124516 i).2.1) w922812.1
  have s₄ : w467740 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      w467740 (w470425 p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have m := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => w094216 (w470425 p j i) hl
    have m₁ := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
      w094216 (1 : w234091 p j) hl
    refine w460078 (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | (rfl | rfl)
    · have := sub_mem (m 0 (by simp)) (m (2 * i + 2) (by simp))
      rwa [(w822786 i).1, b₂, add_sub_cancel_right] at this
    · have := sub_mem (m 1 (by simp)) (m (2 * i + 3) (by simp))
      rwa [(w822786 i).2.1, b₃, add_sub_cancel_right] at this
    · exact (show v663444 (2 * i + 2) ∈ _ from b₂ ▸ m (2 * i + 2) (by simp))
    · exact (show v663444 (2 * i + 3) ∈ _ from b₃ ▸ m (2 * i + 3) (by simp))
    · rw [(w822786 i).1]
      exact add_mem (m₁ 0 (by simp)) (m₁ (2 * i + 2) (by simp))
    · rw [(w822786 i).2.1]
      exact add_mem (m₁ 1 (by simp)) (m₁ (2 * i + 3) (by simp))
    · rw [b₂]
      exact m₁ _ (by simp)
    · rw [b₃]
      exact m₁ _ (by simp)
  apply dist_eq_zero.1
  rw [← (w526243 h hG O.T (w685684.w314685 (w685684.box h hG hd xA xC))
      (w685684.w314685 (w685684.v657442 h hG s₄ (w685684.box h hG hd hΦ.w144888 w146665)))).1,
    (w526243 h hG O.T (w685684.w314685 xA) (w685684.w314685 xC)).2.1,
    (w526243 h hG O.T (w685684.w314685 hΦ.w144888) (w685684.w314685 w146665)).2.1,
    show O.T.w779923.w392085 _ = _ from w636913.2.1, show O.T.w779923.w392085 _ = _ from w922812.2.1,
    show O.T.w779923.w392085 _ = _ from hΦ.w779923,
    w591387 h hG i,
    dist_self]

omit h hG in
private theorem w769084 {γ : w328301} {I : Finset v642603} (hγ : Renaming γ.1 I) {l : ℕ}
    (hl : w652317 p j l ∉ I)
    (ω : w131897) : w864189 (v663444 l : w617383 p j) (γ.1 ω) = w864189 (v663444 l) ω := by
  have := (w851228 (w176721 p j) (w509575 l) (γ.1 ω) ω).2 (w924013.1 (hγ.1 ω) _ hl)
  rw [← w077818] at this
  exact this
theorem w977758.v062926 (hΦ : w977758 O u Φ) : v050344 (w835325 p j 0 1) Φ := by
  intro γ hγ
  have w573381 : ∀ ω, w835325 p j 0 1 (γ.1 ω) = w835325 p j 0 1 ω := fun ω => by
    simpa using (congrFun hγ (γ.1 ω)).symm
  obtain ⟨J, w513829⟩ := γ.2
  obtain ⟨m, hm⟩ := w084357 (p := p) (j := j) (J ∪ w112442 p j 0 1)
  have w035422 := hm m le_rfl
  have w278090 := Finset.disjoint_union_right.1 w035422
  have f := w221433 (p := p) (j := j) m
  have mem₂ : w652317 p j (2 * m + 2) ∈ w112442 p j (2 * m + 2) (2 * m + 3) := by simp [w112442]
  have w497311 : w652317 p j (2 * m + 3) ∈ w112442 p j (2 * m + 2) (2 * m + 3) := by simp [w112442]
  have w892530 : ∀ (δ : w328301) (I : Finset v642603), Renaming δ.1 I →
      Disjoint (w112442 p j (2 * m + 2) (2 * m + 3)) I →
      ∀ (g : w234091 p j) {y : W.M.F}, (w308885 g 0 1).w662836 y →
      (w308885 g 0 1).w511153 = v187697 (w112442 p j (2 * m + 2) (2 * m + 3)) →
      (∀ ω, w864189 (v099498 g 0) (δ.1 ω) = w864189 (v099498 g 0) ω) → (∀ ω, w864189 (v099498 g 1) (δ.1 ω) = w864189 (v099498 g 1) ω) →
      δ • y = y := by
    intro δ I hδ hd g y hy hc e₀ e₁
    refine w670696 hy (fun ω => ?_) (fun a b hab => ?_)
    · have e := w348624 g (zero_ne_one (α := ℕ))
      rw [w036615.Is] at e
      rw [← e]
      show v908891 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) (δ.1 ω) = v908891 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) ω
      simp only [v908891, e₀, e₁]
    · rw [hc] at hab ⊢
      exact w408325 hδ hd hab
  have w₂ := w769084 w513829 (fun h => Finset.disjoint_left.1 w278090.1 mem₂ h)
  have w₃ := w769084 w513829 (fun h => Finset.disjoint_left.1 w278090.1 w497311 h)
  have w729448 : γ • w687699 _ w509575 (w229827 p j m * w987911 p j m) • Φ = w687699 _ w509575 (w229827 p j m * w987911 p j m) • Φ :=
    w892530 γ J w513829 w278090.1 _ (hΦ.move h hG _).2.2
      (w697222 ⟨by omega, by omega⟩ f.2.2.1 f.2.2.2.1 f.2.2.2.2)
      (fun ω => by
        rw [f.1, w585121]
        exact congrArg₂ (· + ·) (congrArg Prod.fst (w573381 ω)) (w₂ ω))
      (fun ω => by
        rw [f.2.1, w585121]
        exact congrArg₂ (· + ·) (congrArg Prod.snd (w573381 ω)) (w₃ ω))
  have w592825 := w697222 (g := w987911 p j m) ⟨by omega, by omega⟩ (w124516 m).2.2.1 (w124516 m).2.2.2.1
    (w124516 m).2.2.2.2
  have w690391 : w964890 (w112442 p j (2 * m + 2) (2 * m + 3)) (w687699 _ w509575 (w987911 p j m) • Φ) :=
    fun δ I hδ hd =>
    w892530 δ I hδ hd _ (hΦ.move h hG _).2.2 w592825
      (fun ω => by
        rw [(w124516 m).1]
        exact w769084 hδ (fun h => Finset.disjoint_left.1 hd mem₂ h) ω)
      (fun ω => by
        rw [(w124516 m).2.1]
        exact w769084 hδ (fun h => Finset.disjoint_left.1 hd w497311 h) ω)
  have w986581 : γ • w687699 _ w509575 (w987911 p j m) • Φ = w687699 _ w509575 (w987911 p j m) • Φ :=
    w690391 γ J w513829 w278090.1
  have fl := hΦ.flat h hG m
  have e : γ • Φ ⊞₂ w687699 _ w509575 (w987911 p j m) • Φ = Φ ⊞₂ w687699 _ w509575 (w987911 p j m) • Φ := by
    have := congrArg (γ • ·) fl
    simp only [w497732, w729448, w986581] at this
    rw [← this, fl]
  have w586238 : w117804 W (w112442 p j (2 * m + 2) (2 * m + 3)) (γ • Φ) :=
    ((hΦ.on.mono (Finset.subset_union_right (s₁ := J))).renaming (w149423 w513829 _)).v187697 w035422
  have := (w890365 (B := w036615.v114596 _) ((w977758.w252960 hΦ).g _) (w078698.2 w690391) (w673262.2 w586238)
    (w673262.2 (hΦ.on.v187697 w278090.2))).1
  rw [w661912 _ (γ • Φ), w661912 _ Φ, e, dist_self] at this
  exact dist_eq_zero.1 this.symm
end w357961.w534253.w357961.w080701.w352282
