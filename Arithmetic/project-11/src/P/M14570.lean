module

public import P.M78143
public import P.M07549
public import P.M88393
import P.M40697

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466

section w648824
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem w409855 {s : Sc} (B : Box q q') {E₀ : w131897 → ZMod m} (h₀ : w648824 s E₀ (w136914 B.Y)) :
    ∃ E : w131897 → ZMod m, w648824 s E (w136914 B.Y) ∧ Indep B.X (v908891 B.Y E) ∧ ∀ v, w205776 (B.g v) E = E := by
  classical
  have w442218 : Loc B.Y := ⟨_, w542097 _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [v780494]⟩
  obtain ⟨E, U, hd, hE, -, w305471, w864189⟩ := w445814 (V := w398963 m (w136914 B.Y))
    (w442218.w966344 fun _ _ e => by simp only [w398963, w136914, e]) h₀.1 unit B.I
  have w767909 : w704569 E (v908891 B.Y (w886509 U)) := fun _ _ e => w864189 _ _ <| by
    simp only [v908891, w398963, w136914, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, w305471.trans h₀.2⟩, ?_, fun v => w948667 w767909 (funext fun ω => Prod.ext
    (congrFun (B.w188252 v) ω) (congrFun (Renaming.w238273 (B.w876644 v) hd (w866709 U)) ω))⟩
  refine (w188743 (Z' := v908891 B.Y (w886509 U)) (I' := insert (v558972 q' B.w369714) U) (w542097 _ _)
    (fun ω ω' h => Prod.ext (w542097 _ _ fun n hn => h n ?_) (w866709 U fun n hn => h n ?_)) ?_).mono
    w656511 (w810160 w918754 w767909)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem w268309 {A B C : w131897 → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : v780494 A ≤ v780494 B + v780494 C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem w462708 {X : w131897 → ZMod q} {Y : w131897 → ZMod q'} {E : w131897 → ZMod m} (hX : w369767 X) (hi : Indep X Y) (v : ℕ) :
    v780494 (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((v156606 X (fun ω => v * w136914 Y ω) ω).val : ZMod m)) ≤
      v780494 (fun ω => E ω ≠ w398963 m (w136914 Y) ω) + v * q' / q := by
  have wrap := w401992 (V := fun ω => v * w136914 Y ω) (m := v * q') hX
    (hi.mono w656511 fun _ _ e => by simp only [w136914, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [w136914, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (w268309 fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [w136914, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, w398963, w136914, Int.cast_natCast, cast])
end w648824

theorem w300440 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.v115716 n C₀ (k + 1)) (s.v115716 n C₀ k), ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w648824 s E (w136914 B.Y) ∧
      Indep B.X (v908891 B.Y E) ∧ (∀ v, w205776 (B.g v) E = E) ∧ ∀ v ≤ s.w253057 C₀ + 1,
      v780494 (fun ω => v163401 p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ v163401 p.1 n (v156606 B.X (fun ω => v * w136914 B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [w742222 n (C₀ := C₀) (by omega), w323743.hat, w457071 n h₀, w163605 2] with s w104601 hat wrap w513829 p k hk B
  obtain ⟨hX, hY, hi⟩ := w250976.1 (B.w405995 (s.w361384 _ _ _) (s.w361384 _ _ _))
  obtain ⟨E₀, w636585⟩ := hat (w104601 _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, w680519, w269027⟩ := w409855 B w636585
  refine ⟨E, hE, w680519, w269027, fun v w573381 => (w462708 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.w253057 C₀ + 1 : ℕ) * (s.v115716 n C₀ k : ℝ)) / s.v115716 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)

theorem w687746 (n C₀ : ℕ) : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (T : v298554 W n s.lam s.v066965), ∀ j < n, ∀ L L', w369767 L → w369767 L' → v780494 (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [w213420 2, w336786 n C₀, w123383, w194841 8, w163605 2] with s w176568 log ⟨_, hi⟩ hl w513829 p W _
    T j hj L L' hL hL' h
  have w755921 : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have w305471 := w670055 (T.w146884 j hj).eqv (v171196.1 (T.w213170 j hj)) hL hL' h w755921
  have w353121 := w176568 _ _ (by positivity) le_rfl (log p)
  have small : s.w109547 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at w305471
  refine w305471.trans (le_trans ?_ (w353121.trans small))
  gcongr
  nlinarith

theorem w751384 (n C₀ : ℕ) : ∀ᶠ s : Sc in v620471, ∀ (p : w353565 C₀ s.J) (W : w630197 p.1) [W.IsDense]
    (T : v298554 W n s.lam s.v066965), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, w369767 (v908891 E₁ E₂) →
    dist (w389865 T j E₁ E₂ c) ((w389865 T j E₁ E₂ c).v311397 a) ≤ s.w109547 17 := by
  filter_upwards [w067572 17, w123383, w580555, w028810 (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := w926828 hE c
  obtain ⟨h₁, h₂, -⟩ := w250976.1 hL
  have hG : w225675 (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.w804817 j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : w225675 (w389865 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (w603083 _) (by linarith)
    linarith [w342624 (T.q j (v642264 E₁ E₂ c)) (w999028 s.v066965 s.lam • T.G j E₂), w889675 (w999028 s.v066965 s.lam) (T.G j E₂),
      T.w215372 j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.w371964 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]

theorem w885340 : ∀ᶠ s : Sc in v620471, ∀ {L : Type} [w694147 L] (x : w560912 L) (a : ℝ≥0), w523772 x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * w225675 x ^ 2 ≤ a ^ 2 → w999028 s.v066965 s.lam * dist x (x.v311397 a) ≤ s.w109547 17 := by
  filter_upwards [w067572 19, w665127 2 1 17, w123383, w580555] with s clip w109547 ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have w305471 := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi w305471 dist_nonneg (by linarith)).trans (by simpa using w109547)

theorem v113546 {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n : ℕ} {lam η : ℝ} (S : w379801 w103826 n lam η)
    (L : w326873 S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (w370961 : 0 < ϑ) (hν : v234420 ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → w328301) {w : S.W.M.F} (hw : w032032 w R) {w965372 : w103826.M.F} (hz : w322661 w965372 ϑ (r * ϑ))
    {ξ : w560912 L.S} (hξ : L.v210510 ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (w784210 w103826.mass ν ϑ r (fun i => g i • w965372) σ 0) (S.v133105 (L.w649606 0 ξ)) ≤
        √(err σ) + dist w965372 (S.v133105 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := w579453 w103826.M w103826.mass
  have pos : (0 : ℝ) < ϑ := w370961
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have w484530 : ∀ i, w322661 (g i • w965372) ϑ (r * ϑ) := fun i => (w840213 (g i)).2 hz
  have range : ∀ i, w032032 (g i • w) R := fun i => (w840213 (δ := 0) (g i)).1 hw
  have range' : ∀ i, w032032 (S.v133105 (g i • w)) (r * ϑ) := fun i => w032032.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.v413367 hν pos (by positivity) width _ fun i => (w484530 i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.v413367 hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := w148281 w103826.mass L' w370961 hν hπ w484530 h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have w994276 : dist ξ₁ ξ₂ ≤ dist w965372 (S.v133105 w) := (h₁.w994276 h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.w787094, _root_.dist_smul]
  have compare : dist (S.v133105 (L.w649606 0 ξ)) (L'.w649606 0 ξ₂) ≤ 9 * √r * ϑ :=
    w248799 S.W.mass w103826.mass S.φ S.w553964 L L' w370961 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (w784210 w103826.mass ν ϑ r (fun i => g i • w965372) σ 0) (S.v133105 (L.w649606 0 ξ)) (L'.w649606 0 ξ₁)
    (L'.w649606 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.w536773 0 ξ₁ ξ₂]

end w357961.w080701.w565168
