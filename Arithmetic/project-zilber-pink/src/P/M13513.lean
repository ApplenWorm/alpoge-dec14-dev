module

public import P.M82139

public import P.M25480

namespace w357961.w534253.w357961.w080701.w052702
export _root_.w357961.w080701.w052702 (X w224517)
end w357961.w534253.w357961.w080701.w052702
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w068635 w689043)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560 w151609 w439512

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

section w397902

variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)

include hm

omit [Fact p.Prime] in
theorem w485894.v425929 (hγ : w485894 p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C
    ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm).mono fun μ hμ => by simpa using hC ⟨μ, hμ, rfl⟩)

theorem w485894.w451501 (hγ : w485894 p γ) (hγ' : w485894 p γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have i : ∀ {δ δ' : ℝ → ℝ≥0}, w485894 p δ → w485894 p δ' →
      Integrable (fun μ => (δ μ : ℝ) * δ' μ) m := fun h h' => by
    simpa using w485894.v425929 hm (h.mul h')
  rw [← integral_add (i hγ hγ) (i hγ' hγ'), ← integral_const_mul, ← integral_sub]
  · congr 1 with μ; ring
  · exact (i hγ hγ).add (i hγ' hγ')
  · exact (i hγ hγ').const_mul 2

end w397902

namespace w052702
open _root_.w357961.w080701.w052702

variable {M : w322504.{0} (w702044 p)} (B : w052702 p M) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ)
  (hγ' : w485894 p γ')

theorem w646749 {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa [w903466.v720974] using B.w306921 (w485894.const 1) 0 hd

include hγ hγ'

theorem w407832 {d} (hd : d ≠ 0) :
    dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [v758105, ← w206583, ← w206583, B.w418773 hγ hγ hd, B.w418773 hγ' hγ' hd, B.w418773 hγ hγ' hd,
    w485894.w451501 B.w122488 hγ hγ']

end w052702

theorem w439512.w849349 (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : v954643 p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h0 := congrArg (fun f => f 0) hst; have h1 := congrArg (fun f => f 1) hst
  simp at h0 h1
  exact ⟨h0, by simpa [h0] using h1⟩

theorem w052702.w231238 {M : w322504.{0} (w702044 p)} (B : w052702 p M) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ)
    (hγ' : w485894 p γ') (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  set a : v954643 p := Finsupp.single 0 1
  set b : v954643 p := Finsupp.single 1 1
  have e1 : b ≠ 0 := by simp [b]
  have hδ := hγ'.v121055 hγ.1
  have eq : B.F γ' b = B.F γ b ⊞₂ B.F (γ' - γ) b := by
    rw [← B.w793539 hγ hδ e1]
    exact B.w477003 hγ' (hγ.add hδ) ((show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico 1 (p : ℝ) from B.w122488).mono
      fun μ hμ => by simp [add_tsub_cancel_of_le (le μ hμ)]) e1
  have fin : w736061 p (w864331 p 1 - w864331 p 0) :=
    ⟨fun h0 => by simpa [e, w864331] using LinearMap.congr_fun h0 (e p 1),
      (eventually_gt_atTop 1).mono fun m hm => by simp [show 1 ≠ m by omega, show 0 ≠ m by omega]⟩
  obtain ⟨K, f, k, -⟩ := B.w084757 ![a + b, b]
    ![w864331 p 0, w864331 p 1 - w864331 p 0] (fun α => by fin_cases α <;> simp [w689043, fin])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [w864331, a, b]
  obtain ⟨K', f', k', -⟩ := B.w084757 ![a, b]
    ![w864331 p 0, w864331 p 1] (fun α => by fin_cases α <;> simp [w689043])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [w864331, a, b]
  rw [eq, ← f.v084743 (show B.F γ (a + b) ∈ K from (k γ 0 hγ).1)
    (show B.F γ b ∈ K from (k γ 1 hγ).1)
    (show B.F (γ' - γ) b ∈ K from (k _ 1 hδ).1),
    B.w357752 hγ (by simpa [a, b] using w849349 (p := p) 1),
    f'.v084743 (show B.F γ a ∈ K' from (k' γ 0 hγ).1)
      (show B.F γ b ∈ K' from (k' γ 1 hγ).1)
      (show B.F (γ' - γ) b ∈ K' from (k' _ 1 hδ).1)]

private theorem v532100 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : w903466.w478944 n n' x) (hy : w903466.w478944 n n' y) (hx0 : w530770 n x = 0)
    (hy0 : w530770 n y = 0) (a b : ℝ≥0) :
    w530770 (a • n ⊞₂ x) (b • n ⊞₂ y) = a * b * w530770 n n + w530770 x y ∧
      (a • n ⊞₂ x) ⊞₂ (b • n ⊞₂ y) = (a + b) • n ⊞₂ (x ⊞₂ y) := by
  have hn := w216329 h
  have w958347 := ((hn.smul a).box h hx).v391426 b
  refine ⟨?_, ?_⟩
  · rw [w661912 (b • n), w478944.w828581 (w586972 h b) (hy.v391426 b) w958347, w044525 _ y,
      w044525 _ (b • n), w661912 (a • n),
      w478944.w828581 (w586972 h a) (hx.v391426 a) (hy.v391426 a),
      w478944.w828581 (w586972 h a) (hx.v391426 a) ((hn.smul b).v391426 a)]
    simp only [w126598, w659468]
    rw [w044525 y n, hy0, hx0, w044525 y x]
    ring
  · rw [w661912 (b • n) y, ← w478944.v084743 (w586972 h b) w958347 (hy.v391426 b), w661912 (a • n) x,
      w661912 (x ⊞₂ a • n) y, ← w478944.v084743 (w586972 h a) (hy.v391426 a) (hx.v391426 a),
      (w478944.w920465 h (hy.box h hx) a b).1, w661912 (y ⊞₂ x), w661912 y x]

private theorem w502420 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : w903466.w478944 n n' x) (hy : w903466.w478944 n n' y) (hx0 : w530770 n x = 0)
    (hy0 : w530770 n y = 0) (a : ℝ≥0) : (a • n ⊞₂ x) ⊞₂ y = a • n ⊞₂ (x ⊞₂ y) := by
  simpa [w903466.v720974] using (v532100 h hx hy hx0 hy0 a 0).2

namespace w787681

variable [W.IsDense] (O : w787681 D η l G) (h : w478944 p η l) (hG : w767388 D η l j G) {g : w234091 p j}

def w280460 (g : w234091 p j) (y : O.T.N.F) : Prop :=
  ∀ i, w903466.w478944 (O.G' (v099498 g i)) (O.w186092 g i) y ∧ w530770 (O.G' (v099498 g i)) y = 0

omit [W.IsDense] in
theorem w827884 (c : ℝ≥0) (u : W.M.F) : O.w779923 (c • u) = c • O.w779923 u := O.T.w827884 c u

include h hG

section w996485

variable {u u' : W.M.F} (hu : u ∈ w996485 G g) (hu' : u' ∈ w996485 G g)

include hu hu'

theorem w500710 : O.w779923 (u ⊞₂ u') = O.w779923 u ⊞₂ O.w779923 u' := (w526243 h hG O.T hu hu').2.1

theorem w944127 : w530770 (O.w779923 u) (O.w779923 u') = w530770 u u' := (w526243 h hG O.T hu hu').2.2

theorem w202994 : dist (O.w779923 u) (O.w779923 u') = dist u u' := (w526243 h hG O.T hu hu').1

theorem w208921 (e : O.w779923 u = O.w779923 u') : u = u' := by
  rw [← dist_eq_zero, ← O.w202994 h hG hu hu', e, dist_self]

end w996485

omit O in
theorem w900365 {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w530770 (G.up (j + 1) L) (G.up (j + 1) L) = j * v489123 η := by
  rw [w206583, w583508.up, hG.w803044 h (hL.comp (w884073 j.le_succ))]

omit O in
theorem w769052 (g : w234091 p j) (i : ℕ) :
    w160238 G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (w864189 (v099498 g i))) := by
  simpa using (w083457 h hG g i 1).2

omit O in
theorem w758887 (g : w234091 p j) (i : ℕ) :
    w160238 G g (Finsupp.single i (1 : ℝ≥0)) (w851296 W (w864189 (v099498 g i))) := by
  simpa [v821188, w068635, (w022300 g i).top, w499190, Real.toNNReal_of_nonpos, w903466.v720974]
    using w520398 h hG g (Finsupp.single i 1)

theorem w170861 (g : w234091 p j) (i : ℕ) : w530770 (O.G' (v099498 g i)) (O.G' (v099498 g i)) = j * v489123 η := by
  rw [w206583, O.w864227, ← w206583, w900365 h hG (w858698 g i)]

private theorem w893329 {g : w234091 p j} {k i : ℕ} (hk : k ≠ i) :
    w903466.w478944 (O.G' (v099498 g i)) (O.w186092 g i) (O.G' (v099498 g k)) ∧
      w530770 (O.G' (v099498 g i)) (O.G' (v099498 g k)) = 0 := by
  obtain ⟨w224517, off⟩ := O.w258524 h hG g i
  obtain ⟨w374330, e⟩ := off _ ((hG.w649889 h j.le_succ).1.eqv.w629125 g hk.symm)
  exact ⟨(w224517.w584887 _).1 w374330, e⟩

theorem w721076 (g : w234091 p j) {γ} (hγ : w485894 p γ) {d} (hd : d ≠ 0) : O.w280460 g (O.Z.F γ d) := by
  intro i
  obtain ⟨w224517, -⟩ := O.w258524 h hG g i
  obtain ⟨k, e⟩ := O.w977092 h hG hγ g i hd
  have par : w903466.w478944 _ _ _ := (w224517.w584887 _).1 k
  exact ⟨par, by rw [w903466.w478944, w044525 _ (O.w186092 g i), e, add_zero] at par; rwa [w044525]⟩

theorem w738910 (g : w234091 p j) : w848504 {y | O.w280460 g y} := by
  have w224517 := O.w043128 h hG g
  exact ⟨fun i => ⟨w858241 _ _, w087532 _⟩,
    fun c y hy i => ⟨(hy i).1.smul c, by rw [w659468, (hy i).2, mul_zero]⟩,
    fun y hy y' hy' i => ⟨(hy i).1.box (w224517 i) (hy' i).1, by
      rw [w478944.w772878 (w224517 i) (hy i).1 (hy' i).1, (hy i).2, (hy' i).2, add_zero]⟩⟩

theorem w561948 {y y' : O.T.N.F} (hy : O.w280460 g y) (hy' : O.w280460 g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (v099498 g 0) ⊞₂ b • O.G' (v099498 g 1)
    let x' := a' • O.G' (v099498 g 0) ⊞₂ b' • O.G' (v099498 g 1)
    w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  dsimp only
  have w737203 : O.G' (v099498 g 0) ⊞₂ O.w186092 g 0 = 0 := O.w043128 h hG g 0
  have q := O.w893329 h hG (g := g) one_ne_zero
  have z : ∀ c : ℝ≥0, w530770 (O.G' (v099498 g 0)) (c • O.G' (v099498 g 1)) = 0 := fun c => by
    rw [w659468, q.2, mul_zero]
  have P : ∀ c {w}, w903466.w478944 (O.G' (v099498 g 0)) (O.w186092 g 0) w → w530770 (O.G' (v099498 g 0)) w = 0 →
      w903466.w478944 (O.G' (v099498 g 0)) (O.w186092 g 0) (c • O.G' (v099498 g 1) ⊞₂ w) ∧
        w530770 (O.G' (v099498 g 0)) (c • O.G' (v099498 g 1) ⊞₂ w) = 0 := fun c w hw hw0 =>
    ⟨(q.1.smul c).box w737203 hw, by rw [w478944.w772878 w737203 (q.1.smul c) hw, z, hw0, add_zero]⟩
  have Y := P b (hy 0).1 (hy 0).2
  have Y' := P b' (hy' 0).1 (hy' 0).2
  have l₀ := v532100 w737203 Y.1 Y'.1 Y.2 Y'.2 a a'
  have l₁ := v532100 (O.w043128 h hG g 1) (hy 1).1 (hy' 1).1 (hy 1).2 (hy' 1).2 b b'
  have lx := v532100 w737203 (q.1.smul b) (q.1.smul b') (z b) (z b') a a'
  rw [w502420 w737203 (q.1.smul b) (hy 0).1 (z b) (hy 0).2,
    w502420 w737203 (q.1.smul b') (hy' 0).1 (z b') (hy' 0).2]
  refine ⟨by rw [l₀.1, l₁.1, lx.1, w126598, w659468]; ring, ?_⟩
  rw [l₀.2, l₁.2, lx.2, w224828, w502420 w737203 (q.1.smul _) ((hy 0).1.box w737203 (hy' 0).1) (z _)
    (by rw [w478944.w772878 w737203 (hy 0).1 (hy' 0).1, (hy 0).2, (hy' 0).2, add_zero])]

theorem w992054 {y y' : O.T.N.F} (hy : O.w280460 g y) (hy' : O.w280460 g y') (a a' : ℝ≥0) :
    w530770 (a • O.G' (v099498 g 0) ⊞₂ y) (a' • O.G' (v099498 g 0) ⊞₂ y') = a * a' * (j * v489123 η) + w530770 y y' ∧
    (a • O.G' (v099498 g 0) ⊞₂ y) ⊞₂ (a' • O.G' (v099498 g 0) ⊞₂ y') =
      (a + a') • O.G' (v099498 g 0) ⊞₂ (y ⊞₂ y') := by
  obtain ⟨e₁, e₂⟩ := O.w561948 h hG hy hy' a 0 a' 0
  simp only [w903466.v720974, w360789, w126598, w659468, w224828,
    O.w170861 h hG] at e₁ e₂
  exact ⟨by rw [e₁]; ring, e₂⟩

theorem w416334 {y y' : O.T.N.F} (hy : O.w280460 g y) (hy' : O.w280460 g y') (a b : ℝ≥0) :
    (a • O.G' (v099498 g 0) ⊞₂ y) ⊞₂ (b • O.G' (v099498 g 1) ⊞₂ y') =
      (a • O.G' (v099498 g 0) ⊞₂ b • O.G' (v099498 g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa [w903466.v720974] using (O.w561948 h hG hy hy' a 0 0 b).2

end w787681

end w357961.w534253.w357961.w080701
