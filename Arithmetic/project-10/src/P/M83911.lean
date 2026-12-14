module

public import P.M66984
public import P.M23016
import P.M68778

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → w559729 M) (s : OnePoint K)
theorem w610285 {V : w559729 M} (h : w530770 V (w926984 p N z s) ≤ ∑ v ∈ N, w530770 V (z v)) (a : ℝ) :
    w530770 (w560912.v777704 (V.step a)) (w926984 p N z s) ≤ ∑ v ∈ N, w530770 (w560912.v777704 (V.step a)) (z v) :=
  w560912.w567045 N (fun _ => w510689.w098208 p N z s _) (w931324 p N z s) h a
theorem w390422 (C : M.w392143)
    (h : ∀ j, w530770 (w560912.v777704 (C.c j)) (w926984 p N z s) ≤ ∑ v ∈ N, w530770 (w560912.v777704 (C.c j)) (z v)) :
    C.w267956 (w926984 p N z s) = w926984 p N (fun v => C.w267956 (z v)) s := by
  obtain ⟨ρ, hρ⟩ := w809705 C
  refine w560912.w112386 (w510689.w879115 p N z s _ ρ _ hρ (fun j => h _) _ fun _ _ => rfl) ?_
  have mean : ∀ x, (C.w267956 x).v463997 = x.v463997 := fun x => w560912.w274516 _ _ _ x
  simp only [w931324, mean, le_refl]
theorem w737360 {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : v885827 M, w322504.w553964 O ≤ δ →
    dist (w926984 p N (fun v => w346158 ⊤ O le_top (z v)) s) (w346158 ⊤ O le_top (w926984 p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := w510689.w866923 N z (show 0 < ε / 4 by positivity)
  obtain ⟨w, hw⟩ : ∃ w : OnePoint K → w559729 M, w = fun v => (z v).v311397 A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (N.card * A) * (2 * ∑ v ∈ N, w225675 (w v)) := ⟨_, rfl⟩
  have w858269 : 0 ≤ B := hB ▸ mul_nonneg (by positivity) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => w603083 _))
  refine ⟨((ε / 2) ^ 2 / (B + 1)) ^ 2, by positivity, fun O hO => ?_⟩
  have tail : ∑ v ∈ N, dist (z v) (w v) < ε / 4 := hw ▸ hA
  have h₁ := (w228926 p N (fun v => w346158 ⊤ O le_top (z v)) (fun v => w346158 ⊤ O le_top (w v)) s).trans
    (Finset.sum_le_sum fun v _ => w628005 _ _ _ _ _)
  have h₂ := (w628005 ⊤ O le_top _ _).trans (w228926 p N z w s)
  have h₃ : dist (w346158 ⊤ O le_top (w926984 p N w s)) (w926984 p N (fun v => w346158 ⊤ O le_top (w v)) s) ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((w510689.w171602 p N w s A.coe_nonneg (fun v _ => hw ▸ w560912.w750666 _ _) O).trans ?_)
    have root : √(w322504.w553964 O) ≤ (ε / 2) ^ 2 / (B + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    rw [← hB]
    nlinarith [Real.sqrt_nonneg (w322504.w553964 O)]
  have h₄ := dist_triangle4 (w926984 p N (fun v => w346158 ⊤ O le_top (z v)) s)
    (w926984 p N (fun v => w346158 ⊤ O le_top (w v)) s) (w346158 ⊤ O le_top (w926984 p N w s)) (w346158 ⊤ O le_top (w926984 p N z s))
  rw [dist_comm] at h₂ h₃
  linarith
theorem w526460 (A : ℝ≥0) : dist (w926984 p N z s) ((w926984 p N z s).v311397 (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).v311397 A) := by
  have w694196 : (w926984 p N (fun v => (z v).v311397 A) s).v804745 (N.card * A : ℝ≥0) := by
    simpa using w510689.w659963 p N (fun v => (z v).v311397 A) s fun v _ => w560912.w750666 (z v) A
  exact (w560912.w813828 w694196).trans (mul_le_mul_of_nonneg_left (w228926 p N z _ s) two_pos.le)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → w322504.{0} K} {M' : w322504.{0} K} (U : w322504.v821677 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).v296260 ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem w000455 (hx : ∀ v ∈ N, w307669 𝒰 (x v)) : w307669 𝒰 fun i => w926984 p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := w815501 N hx (show 0 < ε / (2 * N.card + 1) by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (w526460 p N _ s A).trans ?_⟩
  have sum := Finset.sum_le_card_nsmul N _ _ hi
  have e : ε / (2 * N.card + 1) * (2 * N.card + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at sum
  nlinarith [show 0 < ε / (2 * N.card + 1) by positivity]
theorem w598848 (hx : ∀ v ∈ N, w307669 𝒰 (x v)) (y : OnePoint K → w559729 M') (hy : ∀ v ∈ N, w317132 U (x v) (y v)) :
    w317132 U (fun i => w926984 p N (fun v => x v i) s) (w926984 p N y s) := by
  obtain ⟨H, hH⟩ := (w000455 p N s hC x hx).w415851 U hC
  suffices h : ∀ ε > 0, dist H (w926984 p N y s) ≤ 2 * N.card * ε by
    have lim : Tendsto (fun ε : ℝ => 2 * N.card * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 * N.card : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)) ▸ hH
  intro ε hε
  obtain ⟨e, R, w, hw, w305471⟩ := w510689.w435568 p N hC hx hε
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, Q = ((p : ℝ≥0) ^ e)⁻¹ := ⟨_, rfl⟩
  have w828684 : Q ≠ 0 := hQ ▸ inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  choose W hW using fun v => (w147929 fun i => w510689.w093234 (hw v i)).w415851 U hC
  have lim := w510689.w814782 p N s (fun v _ => hw v) (fun v _ => hW v) e
  rw [← hQ] at w305471 lim
  have w615437 : ∀ v, w307669 𝒰 fun i => Q • w v i := fun v =>
    w147929 (R := Q * R) fun i => (w510689.w093234 (hw v i)).smul Q
  have h₁ : dist H (w926984 p N (fun v => Q • W v) s) ≤ N.card * ε :=
    hH.v591684 hC (w000455 p N s hC x hx) (w000455 p N s hC _ fun v _ => w615437 v) lim <| w305471.mono fun i hi =>
      (w228926 p N _ _ s).trans ((Finset.sum_le_card_nsmul N _ _ hi).trans_eq (nsmul_eq_mul _ _))
  have h₂ : dist (w926984 p N y s) (w926984 p N (fun v => Q • W v) s) ≤ N.card * ε :=
    (w228926 p N _ _ s).trans <| (Finset.sum_le_card_nsmul N _ _ fun v w573381 =>
      (hy v w573381).v591684 hC (hx v w573381) (w615437 v) ((hW v).smul w828684) (w305471.mono fun i hi => hi v w573381)).trans_eq
      (nsmul_eq_mul _ _)
  linarith [dist_triangle_right H (w926984 p N y s) (w926984 p N (fun v => Q • W v) s)]
omit hC [Infinite K] in
theorem _root_.w357961.w904492.w960612 {x : ∀ i, (M i).F} (hx : w560912.w307669 𝒰 x) (y : M'.F) : w317132 U x y ↔ y = U.v054060 x := by
  have key : ∀ A : ℝ → (v747052.v361912 fun i => (M i).tov747052).Sub Unit,
      (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
      ∀ b, U.hom.app Unit (A b) = U.v500975 fun i => (x i).step b := fun A hA b => by
    rw [show A b = v747052.w816899 fun i => (x i).step b from v747052.Sub.ext fun w => (hA b w).trans v747052.w383104.symm]; rfl
  constructor
  · intro h
    refine w560912.ext (funext fun a => ?_)
    rw [h (fun b => v747052.w816899 fun i => (x i).step b) (fun _ _ => v747052.w383104) a, (U.w521594 Unit).w269943 hx]
    rfl
  · rintro rfl A hA a
    rw [(U.w521594 Unit).w269943 hx]
    simp only [key A hA, w322504.v821677.w900735]
theorem w844592 (hx : ∀ v ∈ N, w560912.w307669 𝒰 (x v)) :
    w926984 p N (fun v => U.v054060 (x v)) s = U.v054060 fun i => w926984 p N (fun v => x v i) s :=
  (w960612 U (w000455 p N s hC x hx) _).1
    (w598848 p N s U hC x hx _ fun v w573381 => (w960612 U (hx v w573381) _).2 rfl)
end Ultra
theorem w583611 {I : Type} {𝒰 : Ultrafilter I} (C : I → M.w392143) {M' : w322504.{0} K}
    (U : w322504.v821677 𝒰 (fun i => (C i).w779923) M') {V : w559729 M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : w530770 V (w926984 p N z s) ≤ ∑ v ∈ N, w530770 V (z v)) :
    (U.w954380 fun i => (C i).w954380).w392085 (w926984 p N z s) =
      w926984 p N (fun v => (U.w954380 fun i => (C i).w954380).w392085 (z v)) s := by
  simp only [U.w768032]
  rw [w844592 p N s U (fun i => (C i).w954380.v296260.le) (fun v i => (C i).w954380.w392085 (z v))
    fun v _ => w322504.v821677.w988071 _ _]
  congr 1
  funext i
  refine w390422 p N z s (C i) fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  · simp only [w560912.w226703, w560912.w120078, one_mul, w931324, le_refl]
  · simp only [w560912.w390320, w468558, Finset.sum_const_zero, le_refl]
  · exact w610285 p N z s h t
end w357961.w080701
