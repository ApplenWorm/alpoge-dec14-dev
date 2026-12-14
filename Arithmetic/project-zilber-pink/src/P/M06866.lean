module
public import P.M74610
public import P.M42796
public import P.M25131
public import P.M03085
import P.M88122
import P.M71103
import P.M99878

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

theorem w171829 {K : Type} [Field K] {W : w058570 K} (c : Core W) {σ : Type} (s : Finset σ)
    (u : σ → c.W'.M.F) : c.v133105 (w381257 s u) = w381257 s fun i => c.v133105 (u i) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simpa using c.w272226
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, c.w046540, ih]

theorem w788763 {K : Type} [Field K] {W : w058570 K} (c : Core W) {x : c.W'.M.F}
    (h : w523772 x) : w523772 (c.v133105 x) := by
  intro k
  rw [(c.w823708 x).1, (c.w870966 x x).2]
  exact h k

theorem w638956 {A T : ℝ} (hA : 0 < A) (hT : 100 ≤ T) :
    (A * T ^ 4) ^ 2 * (2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2) ^ 100 ≤ (A / T ^ 200) ^ 2 := by
  have w404670 : 0 < T := by linarith
  have w660186 : 2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2 = 200 / T ^ 6 := by
    field_simp
    ring
  rw [w660186]
  have h2 : 200 / T ^ 6 ≤ 2 / T ^ 5 := by
    have e : 200 / T ^ 6 = (200 / T) / T ^ 5 := by field_simp
    rw [e]
    gcongr
    rw [div_le_iff₀ w404670]
    linarith
  have h3 : (200 / T ^ 6) ^ 100 ≤ (2 / T ^ 5) ^ 100 := by gcongr
  have h4 : (2 : ℝ) ^ 100 ≤ T ^ 92 := by
    calc (2 : ℝ) ^ 100 ≤ 100 ^ 92 := by norm_num
      _ ≤ T ^ 92 := by gcongr
  calc (A * T ^ 4) ^ 2 * (200 / T ^ 6) ^ 100 ≤ (A * T ^ 4) ^ 2 * (2 / T ^ 5) ^ 100 := by gcongr
    _ = A ^ 2 * 2 ^ 100 / T ^ 492 := by field_simp
    _ ≤ A ^ 2 * T ^ 92 / T ^ 492 := by gcongr
    _ = (A / T ^ 200) ^ 2 := by field_simp

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w529982 {P : Nat.Primes} (hP : P ∈ w.w467740) (y : w.W.M.F) : (w.v040221 P y).v008408 = y.v008408 := by
  rw [w.w374367 hP]
  unfold w883580.Field.v166225.w420401 w883580.Field.w507421.w420401
  exact w560912.w311355 _ _ _ _

open Classical in
theorem w619696 {ν : Type} [Fintype ν] {ω : v052466} {n : ℕ}
    {b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hb : ∀ i, w849085 n (b i)) {V : ν → w131897 → 𝓞 L}
    {ε e τ R B A T ζ : ℝ} {y : w.W.M.F} (hy : w.IsRat y R B) (w592256 : w.w062698 ω n ε e τ b V y)
    (hω : w.w231743 ω) (hε : ε < 1)
    (hE : ∀ P ∈ ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n), w.w356504 P n τ E V)
    (w254702 : ∀ P ∈ ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n), w369767 (fun o i => E i o) →
      w225675 (w.v886128.v896483 P n b E) ≤ A * ζ)
    (hA : 1 ≤ A) (hT : 100 ≤ T) (hζ : 0 ≤ ζ) (w495637 : ζ ≤ T) (he : 0 ≤ e) (w703266 : e ≤ A) :
    ∃ z : w.W.M.F, w.w152852 z ∧ w327685 z (⌈2 * A * T ^ 4⌉₊ + 4) ∧ w.v319926 z ≤ w.v319926 y ∧ |z.v463997| ≤ 2 ∧
      dist z y ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
  classical
  have w404670 : 0 < T := by linarith
  have w671926 : 0 < A := by linarith
  have hm1 : v296260 (w.W.M.Sub Unit) = 1 := w.W.mass
  obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists ω w592256 hε
  have hSp : P ∈ w.w467740 := hω hP
  obtain ⟨E, w271495⟩ := hE P hP
  have w904687 : w369767 (fun o i => E i o) := w271495.1
  have hm : dist (w.v040221 P y) (w.v886128.v896483 P n b E) ≤ e := hQ E w271495
  have hnm : w225675 (w.v886128.v896483 P n b E) ≤ A * T :=
    (w254702 P hP E w904687).trans (mul_le_mul_of_nonneg_left w495637 w671926.le)
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  have w266278 : w.v886128.v896483 P n b E =
      (w.v886128.core P).v133105 (Cone.v896483 (w.v886128.sys P h7) n b fun o i => E i o) := by
    unfold w883580.w178017.v896483 Cone.v896483
    rw [w171829]
    congr 1
    funext i
    simp [w883580.w178017.v439092, h7]
  have hsub : w523772 (w.v886128.v896483 P n b E) := by
    rw [w266278]
    exact w788763 _ fun k => Cone.w533841 (w.v886128.sys P h7) hb w904687 k
  set a : ℝ≥0 := ⟨A * T ^ 4, by positivity⟩ with w112074
  have ha : (a : ℝ) = A * T ^ 4 := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_lt_coe, ha, NNReal.coe_zero]
    positivity
  have htail : dist (w.v886128.v896483 P n b E) ((w.v886128.v896483 P n b E).v311397 a) ≤ A / T ^ 200 := by
    have h1 := hsub.w386026 hnm ha0 (k := 100) (by norm_num)
    rw [ha] at h1
    have h2 := w638956 w671926 hT
    have hd := dist_nonneg (x := w.v886128.v896483 P n b E) (y := (w.v886128.v896483 P n b E).v311397 a)
    have hc : 0 ≤ A / T ^ 200 := by positivity
    nlinarith [h1.trans h2]
  have w451795 : dist y (y.v311397 a) = dist (w.v040221 P y) ((w.v040221 P y).v311397 a) := by
    have h1 := w560912.w387374 a y
    have h2 := w560912.w387374 a (w.v040221 P y)
    rw [w.w529982 hSp] at h2
    have hsq : dist y (y.v311397 a) ^ 2 = dist (w.v040221 P y) ((w.v040221 P y).v311397 a) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.v311397 a)
    have d2 := dist_nonneg (x := w.v040221 P y) (y := (w.v040221 P y).v311397 a)
    apply le_antisymm <;> nlinarith
  have w409173 : dist y (y.v311397 a) ≤ 2 * e + A / T ^ 200 := by
    rw [w451795]
    have hl : dist ((w.v886128.v896483 P n b E).v311397 a) ((w.v040221 P y).v311397 a) ≤ e := by
      have := (w560912.w743507 a).dist_le_mul (w.v886128.v896483 P n b E) (w.v040221 P y)
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm (w.v886128.v896483 P n b E) (w.v040221 P y)).trans_le hm)
    calc dist (w.v040221 P y) ((w.v040221 P y).v311397 a)
        ≤ dist (w.v040221 P y) (w.v886128.v896483 P n b E) + dist (w.v886128.v896483 P n b E) ((w.v886128.v896483 P n b E).v311397 a) +
            dist ((w.v886128.v896483 P n b E).v311397 a) ((w.v040221 P y).v311397 a) := dist_triangle4 _ _ _ _
      _ ≤ e + A / T ^ 200 + e := by gcongr
      _ = 2 * e + A / T ^ 200 := by ring
  have w850081 : |(y.v311397 a).v463997| ≤ dist y (y.v311397 a) := by
    have hpy := w560912.w633724 hm1 (y.v311397 a) y
    rw [hy.mean, sub_zero] at hpy
    have hsq : (y.v311397 a).v463997 ^ 2 ≤ dist y (y.v311397 a) ^ 2 := by
      rw [dist_comm, hpy]
      nlinarith [sq_nonneg (dist (y.v311397 a).w219048 y.w219048)]
    have d1 := dist_nonneg (x := y) (y := y.v311397 a)
    rw [abs_le]
    constructor <;> nlinarith
  have w829029 : dist (y.v311397 a).w219048 (y.v311397 a) ≤ |(y.v311397 a).v463997| := by
    have h := w560912.w633724 hm1 (y.v311397 a).w219048 (y.v311397 a)
    rw [w560912.w549154 hm1, dist_self, w560912.w432460 hm1] at h
    have hsq : dist (y.v311397 a).w219048 (y.v311397 a) ^ 2 = |(y.v311397 a).v463997| ^ 2 := by
      rw [h, sq_abs]
      ring
    have d1 := dist_nonneg (x := (y.v311397 a).w219048) (y := y.v311397 a)
    have d2 := abs_nonneg (y.v311397 a).v463997
    nlinarith
  have hy' : w.IsRat y R (w.v319926 y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  have hc := Ext.IsRat.v311397 hy' a
  have w740289 : A / T ^ 200 ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have w216720 : 3 ≤ T ^ 4 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hR' : (a : ℝ) + |(y.v311397 a).v463997| + 2 * 1 ≤ ((⌈2 * A * T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    have hceil := Nat.le_ceil (2 * A * T ^ 4)
    push_cast
    rw [ha]
    nlinarith [w850081, w409173]
  obtain ⟨z, hzf, w988301, w201816, w775185, w305968⟩ := Ext.IsRat.v189190 hc one_pos hR'
  refine ⟨z, hzf, ⟨fun x => by simpa using w988301.1 x, by simpa using w988301.2.1,
    w988301.2.2 _ (by push_cast; linarith)⟩, w201816, by simpa using w305968, ?_⟩
  calc dist z y ≤ dist z (y.v311397 a).w219048 + dist (y.v311397 a).w219048 (y.v311397 a) + dist (y.v311397 a) y :=
        dist_triangle4 _ _ _ _
    _ ≤ 2 * 1 + |(y.v311397 a).v463997| + dist y (y.v311397 a) := by
        rw [dist_comm (y.v311397 a) y]
        gcongr
    _ ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
        have : 2 * A / T ^ 200 = 2 * (A / T ^ 200) := by ring
        rw [this]
        linarith [w850081, w409173]

end w178017

end w883580.Field.v690086
