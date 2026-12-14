module

public import P.M88106
public import P.M26091

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w151609 w439512
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

section w397902
variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
include hm
omit [Fact p.Prime] in
theorem w485894.v425929 (hγ : w485894 p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem w485894.w451501 (hγ : w485894 p γ) (hγ' : w485894 p γ') : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have int : ∀ {a b : ℝ → ℝ≥0}, w485894 p a → w485894 p b → Integrable (fun μ => (a μ * b μ : ℝ)) m :=
    fun ha hb => (ha.mul hb).v425929 hm
  rw [← integral_const_mul, ← integral_add (int hγ hγ) (int hγ' hγ')]
  refine .trans (integral_congr_ae (.of_forall fun μ => ?_))
    (integral_sub ((int hγ hγ).add (int hγ' hγ')) ((int hγ hγ').const_mul 2))
  simp only
  ring
end w397902

namespace w052702
variable {M : w322504.{0} (w702044 p)} (B : w052702 p M) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
theorem w646749 {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.w306921 (w485894.const 0) 0 hd
include hγ hγ'
theorem w407832 {d} (hd : d ≠ 0) : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [hγ.w451501 B.w122488 hγ', v758105, ← w206583, ← w206583, B.w418773 hγ hγ hd, B.w418773 hγ' hγ' hd,
    B.w418773 hγ hγ' hd]
private theorem w586885 {d d' : v954643 p} (hd : LinearIndependent (ZMod p) ![d, d']) {φ} (hφ : w736061 p φ)
    (h₀ : φ d = 0) (h₁ : φ d' ≠ 0) : B.F γ d ⊞₂ B.F (γ + γ') d' = (B.F γ d ⊞₂ B.F γ d') ⊞₂ B.F γ' d' := by
  have ne : d ≠ 0 := hd.ne_zero 0
  have ne' : d' ≠ 0 := hd.ne_zero 1
  rw [B.w793539 hγ hγ' ne']
  refine (w903466.w478944.v084743 (B.w224517 hγ' hφ h₁) ?_ ?_).symm
  · rw [w903466.w478944, B.w219161 hγ hγ' hd, B.w620473 hγ hγ' hφ ne h₀, add_zero]
  · rw [w903466.w478944, B.w418773 hγ hγ' ne', B.w959880 hγ hγ' hφ h₁, add_neg_cancel]
end w052702

theorem w439512.w849349 (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : v954643 p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  simp at h₀ h₁
  simpa [h₀] using h₁

theorem w052702.w231238 {M : w322504.{0} (w702044 p)} (B : w052702 p M) {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
    (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  have hδ := hγ'.v121055 hγ.1
  have i₀ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : v954643 p), Finsupp.single 1 1] := w598981 zero_ne_one
  have i₁ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 + Finsupp.single 1 1 : v954643 p), Finsupp.single 1 1] := by
    simpa using w849349 (1 : ZMod p)
  have split : γ' =ᵐ[B.m] γ + (γ' - γ) := by
    filter_upwards [mem_ae_iff.2 B.w122488] with μ hμ using (add_tsub_cancel_of_le (le μ hμ)).symm
  have fin : ∀ c : ZMod p, w736061 p (Finsupp.lapply 1 - c • Finsupp.lapply 0) := fun c =>
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single 1 1),
      (eventually_ge_atTop 2).mono fun n hn => by
        simp [e, Finsupp.single_eq_of_ne (show 1 ≠ n by omega), Finsupp.single_eq_of_ne (show 0 ≠ n by omega)]⟩
  rw [B.w477003 hγ' (hγ.add hδ) split (by simp), B.w586885 hγ hδ i₁ (fin 1) (by simp) (by simp),
    B.w586885 hγ hδ i₀ (fin 0) (by simp) (by simp), B.w357752 hγ i₀]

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
  rw [w206583, hG.w803044 h (hL.comp (w884073 j.le_succ))]
omit O in
theorem w769052 (g : w234091 p j) (i : ℕ) : w160238 G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (w864189 (v099498 g i))) :=
  have up := hG.w649889 h j.le_succ
  w800500 h hG g i up.1.eqv (by simpa using up.2.2.1) fun L hL => by simpa using w900365 h hG hL
omit O in
theorem w758887 (g : w234091 p j) (i : ℕ) : w160238 G g (Finsupp.single i (1 : ℝ≥0)) (w851296 W (w864189 (v099498 g i))) :=
  w800500 h hG g i w401404 (by simpa using w291415) fun L hL => by
    simpa using (hG.w649889 h j.le_succ).2.2.2.2.1 L hL
theorem w170861 (g : w234091 p j) (i : ℕ) : w530770 (O.G' (v099498 g i)) (O.G' (v099498 g i)) = j * v489123 η := by
  rw [O.w944127 h hG (w769052 h hG g i).v509008 (w769052 h hG g i).v509008, w900365 h hG (w858698 g i)]

theorem w721076 (g : w234091 p j) {γ} (hγ : w485894 p γ) {d} (hd : d ≠ 0) : O.w280460 g (O.Z.F γ d) := fun i =>
  ⟨((O.w258524 h hG g i).1.w584887 _).1 (O.w977092 h hG hγ g i hd).1,
    ((O.w223809 h hG (w479567 g i)).w740982 hγ).1 d hd⟩
theorem w738910 (g : w234091 p j) : w848504 {y | O.w280460 g y} where
  zero i := ⟨w858241 _ _, w087532 _⟩
  smul c y hy i := ⟨(hy i).1.smul c, by rw [w659468, (hy i).2, mul_zero]⟩
  box x hx y hy i := ⟨w903466.w478944.box (O.w258524 h hG g i).1 (hx i).1 (hy i).1, by
    rw [w903466.w478944.w772878 (O.w258524 h hG g i).1 (hx i).1 (hy i).1, (hx i).2, (hy i).2, add_zero]⟩
theorem w561948 {y y' : O.T.N.F} (hy : O.w280460 g y) (hy' : O.w280460 g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (v099498 g 0) ⊞₂ b • O.G' (v099498 g 1)
    let x' := a' • O.G' (v099498 g 0) ⊞₂ b' • O.G' (v099498 g 1)
    w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine (w243425 (w717349 _ _).w734597 (O.w738910 h hG g) ?_ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ hy hy').2
  rintro _ ⟨a, b, rfl⟩ y hy
  obtain ⟨w224517, off⟩ := O.w258524 h hG g 1
  have w403448 := (w224517.w584887 _).1 (off _ ((hG.w649889 h j.le_succ).1.eqv.w629125 g one_ne_zero)).1
  rw [w044525, w903466.w478944.w828581 (w586972 w224517 b) ((w903466.w478944.smul w403448 a).v391426 b) ((hy 1).1.v391426 b),
    w659468, w659468, w044525 y, w044525 y, (hy 0).2, (hy 1).2]
  simp
theorem w992054 {y y' : O.T.N.F} (hy : O.w280460 g y) (hy' : O.w280460 g y') (a a' : ℝ≥0) :
    w530770 (a • O.G' (v099498 g 0) ⊞₂ y) (a' • O.G' (v099498 g 0) ⊞₂ y') = a * a' * (j * v489123 η) + w530770 y y' ∧
    (a • O.G' (v099498 g 0) ⊞₂ y) ⊞₂ (a' • O.G' (v099498 g 0) ⊞₂ y') = (a + a') • O.G' (v099498 g 0) ⊞₂ (y ⊞₂ y') := by
  simpa [w335579, O.w170861 h hG, w224828] using O.w561948 h hG hy hy' a 0 a' 0
theorem w416334 {y y' : O.T.N.F} (hy : O.w280460 g y) (hy' : O.w280460 g y') (a b : ℝ≥0) :
    (a • O.G' (v099498 g 0) ⊞₂ y) ⊞₂ (b • O.G' (v099498 g 1) ⊞₂ y') =
      (a • O.G' (v099498 g 0) ⊞₂ b • O.G' (v099498 g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa using (O.w561948 h hG hy hy' a 0 0 b).2
end w787681

end w357961.w080701
