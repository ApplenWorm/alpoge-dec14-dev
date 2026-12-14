module

public import P.M69231
public import P.M03333
public import P.M87922
import P.M40697

namespace w357961.w534253.w357961.w080701.w063112
export _root_.w357961.w080701.w063112 (w020749)
end w357961.w534253.w357961.w080701.w063112
namespace w357961.w534253.w357961.w080701.Loc
export _root_.w357961.w080701.Loc (w966344)
end w357961.w534253.w357961.w080701.Loc
namespace w357961.w534253.w357961.w080701.w181844
export _root_.w357961.w080701.w181844 (w564940 w918754 w667195)
end w357961.w534253.w357961.w080701.w181844
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w322661 w665127 w579453 w445814 w784210 w248799)
export _root_.w357961.w080701 (w148281 w676027)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w565168
export _root_.w357961.w080701.w565168 (w866709 w342624)
end w357961.w534253.w357961.w080701.w565168
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w565168
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w565168
open w903466

section w648824
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem w409855 {s : Sc} (B : Box q q') {E₀ : w131897 → ZMod m} (h₀ : w648824 s E₀ (w136914 B.Y)) :
    ∃ E : w131897 → ZMod m, w648824 s E (w136914 B.Y) ∧ Indep B.X (v908891 B.Y E) ∧ ∀ v, w205776 (B.g v) E = E := by
  obtain ⟨E, U, hd, hu, -, hp, hf⟩ := w445814 (Z := fun _ => ()) (V := w398963 m (w136914 B.Y))
    (Loc.w966344 (Z := B.Y) ⟨_, w542097 _ _⟩ fun ω ω' h => by simp [w398963, w136914, h]) h₀.1
    ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun _ _ => by simp [v780494]⟩ B.I
  have hF : w704569 E (v908891 B.Y (w886509 U)) := fun ω ω' h => hf ω ω' (by simp_all [w398963, w136914, Prod.ext_iff])
  have w660390 : Disjoint {v558972 q B.w688841} ({v558972 q' B.w369714} ∪ U) := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_singleton.2 B.ne, Finset.disjoint_of_subset_left (by simp) hd⟩
  refine ⟨E, ⟨hu, hp.trans h₀.2⟩, w181844.w667195 (w188743 (w542097 _ _)
    (w063112.w020749 (w542097 _ _) (w866709 U)) w660390)
    (w810160 (w181844.w918754 _ _) hF), fun v => w849039.w999899 ?_ hF⟩
  show v908891 (w205776 (B.g v) B.Y) (w205776 (B.g v) (w886509 U)) = _
  rw [B.w188252, Renaming.w238273 (B.w876644 v) hd (w866709 U)]

theorem w268309 {A B C : w131897 → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : v780494 A ≤ v780494 B + v780494 C :=
  (measureReal_mono fun ω hω => h ω hω).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem w462708 {X : w131897 → ZMod q} {Y : w131897 → ZMod q'} {E : w131897 → ZMod m} (hX : w369767 X)
    (hi : Indep X Y) (v : ℕ) :
    v780494 (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠
      ((v156606 X (fun ω => v * w136914 Y ω) ω).val : ZMod m)) ≤
      v780494 (fun ω => E ω ≠ w398963 m (w136914 Y) ω) + v * q' / q := by
  refine (w268309 fun ω h => ?_).trans (add_le_add le_rfl
    (w401992 (V := fun ω => (v : ℤ) * w136914 Y ω) hX (w181844.w667195 hi fun ω ω' h => by
      simp [w136914, h]) fun ω => ?_))
  · by_contra! hc
    have h2 := congrArg (fun z : ℤ => (z : ZMod m)) hc.2
    simp only [w136914, w398963] at h2 hc ⊢
    push_cast at h2
    exact h (by rw [hc.1]; exact_mod_cast h2.symm)
  · rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (w181844.w564940 Y ω) (Nat.cast_nonneg v)

end w648824

theorem w300440 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (k : ℕ),
    k ≠ 0 → ∀ B : Box (s.v115716 n C₀ (k + 1)) (s.v115716 n C₀ k), ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n),
      w648824 s E (w136914 B.Y) ∧ Indep B.X (v908891 B.Y E) ∧ (∀ v, w205776 (B.g v) E = E) ∧ ∀ v ≤ s.w253057 C₀ + 1,
      v780494 (fun ω => v163401 p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠
        v163401 p.1 n (v156606 B.X (fun ω => v * w136914 B.Y ω) ω)) ≤ s.J⁻¹ ^ 3 := by
  filter_upwards [w742222 n (C₀ := C₀) (by omega), w323743.hat, w457071 n h₀, w163605 2]
    with s w604799 w441161 hw w513829 p k hk B
  have : ∀ k, NeZero (s.v115716 n C₀ k) := fun k => ⟨by have := s.w361384 n C₀ k; omega⟩
  obtain ⟨hX, hY, hXY⟩ := w250976.1 (B.w405995 (s.w361384 ..) (s.w361384 ..))
  obtain ⟨E₀, w636585⟩ := w441161 (w604799 _ B.Y (Nat.le_add_right_of_le (Nat.le_self_pow hk _)) hY) p
  obtain ⟨E, hE, hi, hg⟩ := w409855 B w636585
  refine ⟨E, hE, hi, hg, fun v w573381 => (w462708 hX hXY v).trans ?_⟩
  have hx : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact w513829)
  have := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w573381)
    (Nat.cast_nonneg (s.v115716 n C₀ k))) (Nat.cast_nonneg _)).trans (hw k)
  nlinarith [hE.2, mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ s.J⁻¹ ^ 3)]

theorem w687746 (n C₀ : ℕ) : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (T : v298554 W n s.lam s.v066965), ∀ j < n, ∀ L L', w369767 L → w369767 L' →
    v780494 (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 → dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [w213420 1, w336786 n C₀, w123383, w163605 2, w194841 8]
    with s hf w463900 hw w513829 hl p W _ T j hj L L' hL hL' hτ
  have hJ' : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact w513829)
  have hd := w670055 (T.w146884 j hj).eqv (ϱ := w999028 s.v066965 s.lam)
    (fun E E' hE => by rw [T.w213170 j hj E E' hE, dist_self]) hL hL' hτ
    ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans hJ')
  have h1 := hf _ _ (by positivity) le_rfl (w463900 p)
  have hR := mul_le_mul_of_nonneg_right hw.2 (Real.sqrt_nonneg
    (Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * Real.log (((p.1 : ℕ) ^ n : ℕ))))
  have hi : s.lam⁻¹ ≤ 1 / 8 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hl)
  push_cast [ZMod.card, Sc.w109547, pow_one] at hd hR h1 ⊢
  nlinarith

theorem w751384 (n C₀ : ℕ) : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (T : v298554 W n s.lam s.v066965), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 →
    ∀ E₁ E₂ c, w369767 (v908891 E₁ E₂) →
    dist (w389865 T j E₁ E₂ c) ((w389865 T j E₁ E₂ c).v311397 a) ≤ s.w109547 17 := by
  filter_upwards [w067572 17, w123383, w028810 (1600 * ((n : ℝ) + 1)), w194841 0, w028810 0]
    with s hc hw w147913 hl ht p W _ T j hj a ha ha' E₁ E₂ c h
  have hE := w250976.1 (w926828 h c)
  have w875819 : w225675 (T.G j E₂) ≤ √(n + 1) := (Real.le_sqrt (w603083 _) (by positivity)).2 (by
    rw [(T.w804817 j hj.le E₂ hE.2.1).1]
    nlinarith [mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      (Nat.cast_le.2 hj.le : (j : ℝ) ≤ n)])
  have hn : w225675 (w389865 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := (w342624 _ _).trans (by
    rw [w889675]
    nlinarith [T.w215372 j hj _ hE.1, mul_le_mul hw.2 w875819 (w603083 _) (by linarith)])
  have hs : 40 * √(n + 1 : ℝ) ≤ √s.t :=
    (Real.le_sqrt (by positivity) ht).2 (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  have h3 : s.lam * (√s.t * √s.t) = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
  exact hc _ a (T.w371964 j hj _ _ (w926828 h c)) ha' (by
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 10 * √s.t),
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith : 0 ≤ s.lam) (Real.sqrt_nonneg s.t))])

theorem w885340 : ∀ᶠ s : Sc in v620471, ∀ {L : Type} [w694147 L] (x : w560912 L) (a : ℝ≥0), w523772 x →
    (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * w225675 x ^ 2 ≤ a ^ 2 → w999028 s.v066965 s.lam * dist x (x.v311397 a) ≤ s.w109547 17 := by
  filter_upwards [w067572 19, w123383, w665127 2 1 17, w028810 0, w194841 1]
    with s hc hw hti ht hl L _ x a hx ha h
  have := w603083 x
  have hd := hc x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (pow_le_pow_iff_left₀ (by positivity) a.2 two_ne_zero).1 (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num; exact h)
  calc (w999028 s.v066965 s.lam : ℝ) * dist x (x.v311397 a) ≤ 2 * s.lam * s.w109547 19 :=
        mul_le_mul hw.2 hd dist_nonneg (by linarith)
    _ ≤ s.w109547 17 := by simpa using hti

theorem v113546 {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n : ℕ} {lam η : ℝ}
    (S : w379801 w103826 n lam η) (L : w326873 S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι]
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0} {r : ℕ} {π R : ℝ} (w370961 : 0 < ϑ) (hν : v234420 ν π)
    (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (g : ι → w328301)
    {w : S.W.M.F} (hw : w032032 w R) {w965372 : w103826.M.F} (hz : w322661 w965372 ϑ (r * ϑ)) {ξ : w560912 L.S}
    (hξ : L.v210510 ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) →
        dist (w784210 w103826.mass ν ϑ r (fun i => g i • w965372) σ 0) (S.v133105 (L.w649606 0 ξ)) ≤
        √(err σ) + dist w965372 (S.v133105 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := w579453 w103826.M w103826.mass
  have w208193 : (0 : ℝ) < ϑ := w370961
  have w347094 : (r : ℝ) ≤ r ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
  have w998593 : 2 * r * π ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right w347094 hπ₀]
  have h2 : 2 * (r * (ϑ : ℝ)) * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_left w998593 w208193.le]
  have h2' : 2 * R * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_right hr hπ₀]
  have w172296 : ∀ i, w322661 (g i • w965372) ϑ (r * ϑ) := fun i => (w840213 (g i)).2 hz
  have hwr : ∀ i, w032032 (g i • w) R := fun i => (w840213 (g i) (δ := 0)).1 hw
  obtain ⟨w471388, ha, -⟩ := L'.v413367 hν w208193 (by positivity) h2 _ fun i => (w172296 i).2
  obtain ⟨w478759, hb, -⟩ := L'.v413367 hν w208193 hR h2' (fun i => w322504.w842033 S.φ S.w553964 (g i • w))
    fun i => (w676027 _ S.w553964 (S.φ.app Unit).map_top' (δ := 0)).1 (hwr i)
  obtain ⟨err, e0, w038366, w121947⟩ := w148281 w103826.mass L' w370961 hν hπ w172296 ha
  refine ⟨err, e0, w038366, fun σ hσ => (dist_triangle4 _ (L'.w649606 0 w471388) (L'.w649606 0 w478759) _).trans ?_⟩
  have d2 : dist (L'.w649606 0 w471388) (L'.w649606 0 w478759) ≤ dist w965372 (S.v133105 w) :=
    (L'.w536773 0 w471388 w478759).trans <| (ha.w994276 hb).trans_eq <| by
      simp only [S.w436187, _root_.dist_smul]; exact Finset.expect_const Finset.univ_nonempty _
  have d3 : dist (L'.w649606 0 w478759) (S.v133105 (L.w649606 0 ξ)) ≤ 9 * √r * ϑ := (dist_comm _ _).trans_le
    (w248799 S.W.mass w103826.mass S.φ S.w553964 L L' w370961 hν hπ hR hr hwr hξ hb 0)
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt (w121947 σ hσ 0))]

end w357961.w534253.w357961.w080701.w565168
