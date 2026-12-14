module

public import P.M34642
public import P.M48901

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace w357961.w080701.Top
open w903466
variable {K : Type} [Field K] {M N : w322504.{0} K} {c : w322504.w976979 M N} {V' : N.F}

section Shift
variable {V : M.F} (h : w322504.w344565 c V V')
include h
theorem w631735 (x : M.F) : w530770 (c.w392085 x) V' = -w530770 x V := by
  linarith [(h.w224517.w584887 _).1 (h.w990904 x), h.w360990 x]
theorem w335412 (x y : M.F) : w530770 (c.w392085 x) (c.w392085 y ⊞₂ V') = w530770 (c.w392085 x) (c.w392085 y) - w530770 x V := by
  rw [h.w224517.symm.w828581 (h.w990904 y).symm (h.w990904 x).symm, w631735 h x]; ring
theorem w141258 : w225675 V' = w225675 V := by
  rw [(w098175 h.w224517).1, w305770]
theorem w049391 (x y : M.F) : w530770 (c.w392085 x ⊞₂ V') (c.w392085 y ⊞₂ V') =
    w530770 (c.w392085 x) (c.w392085 y) - w530770 x V - w530770 y V + w225675 V ^ 2 := by
  have o := h.w224517.symm
  have w349351 := (h.w990904 x).symm
  have w983981 := (h.w990904 y).symm
  rw [o.w828581 w983981 (o.w867545 w349351 o.w472739), w044525 _ (c.w392085 y), o.w828581 w349351 w983981,
    w044525 (c.w392085 x ⊞₂ V') V', o.w828581 w349351 o.w472739, w206583, w141258 h,
    w044525 V' (c.w392085 x), w631735 h, w631735 h, w044525 (c.w392085 y)]; ring
theorem w451641 {n n' x : M.F} (ho : w560912.w880964 n n') (hV : w560912.w746031 n n' V)
    (hx : w560912.w746031 n n' x) :
    w560912.w880964 (c.w392085 n) (c.w392085 n') ∧ w560912.w746031 (c.w392085 n) (c.w392085 n') (c.w392085 x ⊞₂ V') := by
  obtain ⟨o, -, w806917⟩ := w871867 h ho hV
  exact ⟨o, o.w867545 (w033369 c o hx).1 w806917⟩

end Shift

variable {p : ℕ} [Fact p.Prime] {a : w696799 (w921064 p) M} {Q : w960669 a} (hQ : Q.w518530) {E B B' C : w467740 p}
  [FiniteDimensional (ZMod p) E] (h : w322504.w344565 c (v764731 Q E) V') {u v : v954643 p} {φ ψ : w042895 p}
include hQ h
theorem w977907 (le : B ≤ E) :
    w225675 (c.w392085 (v764731 Q B) ⊞₂ V') ^ 2 = v728589 Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  rw [w909958, w305770, w141258 h, w316553 hQ, w316553 hQ, w631735 h, w237552 hQ le]
  ring
theorem w234409 (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    v728589 Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      w530770 (c.w392085 (v764731 Q B) ⊞₂ V') (c.w392085 (v764731 Q B') ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have : FiniteDimensional (ZMod p) B' := finiteDimensional_of_le le'
  rw [w049391 h, w316553 hQ, w237552 hQ le, w237552 hQ le']
  linarith [(w834650 hQ hC hC').trans (w501434 c (v764731 Q B) (v764731 Q B'))]
theorem w782540 (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) :
    0 ≤ w530770 (c.w392085 (Q.F u)) (c.w392085 (v764731 Q B) ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have hl : v532100 u ≤ B := (span_singleton_le_iff_mem u B).mpr hu
  have h1 := w237552 hQ hl
  have h2 := w237552 hQ (hl.trans le)
  rw [w556676 hQ u0] at h1 h2; rw [w335412 h]
  linarith [w501434 c (Q.F u) (v764731 Q B)]
theorem w058215 (hu : u ∈ E) (hφ : φ u ≠ 0) :
    w560912.w880964 (c.w392085 (Q.F u)) (c.w392085 (v764731 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have hd : u ∉ E ⊓ LinearMap.ker φ := fun m => hφ m.2
  have u0 : u ≠ 0 := fun e => hφ (e ▸ map_zero φ)
  have hsum := w868092 hQ hd
  rw [w337716 hu hφ] at hsum
  have hdim := w908452 (B := E) hu hφ
  have h0 := (w597222 Q _).w775305 hQ hd
  have hu1 := w237552 hQ ((span_singleton_le_iff_mem u E).2 hu)
  rw [w556676 hQ u0, finrank_span_singleton u0] at hu1
  have w315002 : w530770 (v764731 Q E) (Q.F u ⊞₂ v764731 Q (E ⊓ LinearMap.ker φ)) =
      w530770 (v764731 Q E) (Q.F u) + w530770 (v764731 Q E) (v764731 Q (E ⊓ LinearMap.ker φ)) := by
    rw [← hsum, w206583, w316553 hQ, w044525 _ (Q.F u), hu1, w044525 (v764731 Q E),
      w237552 hQ inf_le_left, hdim]; ring
  have hip : w530770 (c.w392085 (Q.F u)) (c.w392085 (v764731 Q (E ⊓ LinearMap.ker φ))) = 0 := by
    simp only [w903466.w530770, w305770, h.w609940 w315002]
    simpa [w903466.w530770] using h0
  refine w097547 ?_ ?_
  · rw [← pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero, w977907 hQ h inf_le_left,
      w305770, w211348 Q u0, hdim]; ring
  · rw [w335412 h, hip, w305770, w211348 Q u0, hu1]; simp
theorem w134410 (hu : u ∈ E) (w573381 : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    w530770 (c.w392085 (Q.F u)) (c.w392085 (Q.F v)) = 0 ∧
      w530770 (c.w392085 (Q.F u)) (c.w392085 (v764731 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have ha := (w448288 Q u0 fun e : v = 0 => h₁ (e ▸ map_zero ψ)).trans
    (w501434 c (Q.F u) (Q.F v))
  have hb := w782540 hQ h inf_le_left (⟨hu, h₀⟩ : u ∈ E ⊓ LinearMap.ker ψ) u0
  have hs := (w058215 hQ h w573381 h₁).w572674 (c.w392085 (Q.F u))
  constructor <;> linarith
theorem w801469 (hu : u ∈ E) (w573381 : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    w530770 (c.w392085 (v764731 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V')
             (c.w392085 (v764731 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.w392085 (v764731 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂
          (c.w392085 (v764731 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.w392085 (v764731 Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have hu' : u ∈ E ⊓ LinearMap.ker ψ := ⟨hu, h₀⟩
  have w128438 := w908452 (B := E) hu hφ
  have w655906 := w908452 (B := E) w573381 h₁
  have w849597 := w908452 hu' hφ
  obtain ⟨w144922, w968083⟩ : E ⊓ LinearMap.ker φ ≤ E ∧ E ⊓ LinearMap.ker ψ ≤ E := ⟨inf_le_left, inf_le_left⟩
  have w013515 : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := inf_le_left.trans w968083
  have w809911 := le_inf w013515 (inf_le_right : _ ≤ LinearMap.ker φ)
  have lo := w234409 hQ h w144922 w968083 w809911 inf_le_left
  have a1 := w234409 hQ h w013515 w144922 le_rfl w809911
  have a2 := w234409 hQ h w013515 w968083 le_rfl inf_le_left
  have n1 := w977907 hQ h w013515
  have w570428 := w977907 hQ h w144922
  have w074350 := w977907 hQ h w968083
  have hs := (w058215 hQ h hu hφ).w572674 (c.w392085 (v764731 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  have h0 := (w134410 hQ h hu w573381 (fun e => hφ (e ▸ map_zero φ)) h₀ h₁).2
  simp only [eq_sub_of_add_eq w849597.symm, eq_sub_of_add_eq w128438.symm,
    eq_sub_of_add_eq w655906.symm] at lo a1 a2 n1 w570428 w074350
  rw [w044525] at h0; rw [h0, zero_add, w044525] at hs
  have ho := le_antisymm hs (by linarith)
  refine ⟨ho, (w966426 (le_of_pow_le_pow_left₀ two_ne_zero (w603083 _) ?_) ?_).symm⟩
  · rw [n1, w909958]; linarith
  · rw [w909958]; linarith

end w357961.w080701.Top
