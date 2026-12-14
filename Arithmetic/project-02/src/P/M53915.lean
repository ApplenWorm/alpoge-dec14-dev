import P.M87277
import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588.Height

open Module v581810
open scoped NNReal Classical

namespace w144417

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

theorem w788411 (hC : w325526) (X : Frame Ω F) (n : ℤ) (D : v211053 Ω F) (q : F) :
    q ∈ X.R n D ↔ ∀ P : w877358 Ω F, P.v494659 (-(n * X.K P) - D P) q := by
  unfold Frame.R
  rw [hC.w335429 Ω F]
  refine forall_congr' fun P => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [neg_add, sub_eq_add_neg]

omit [w030724 Ω F] in
theorem w985406 {P : w877358 Ω F} {a a' : ℤ} {q : F} (h : a = a') : P.v494659 a q ↔ P.v494659 a' q := by
  rw [h]

theorem w182805 (hC : w325526) (w833363 : w186646) (X : Frame Ω F) (x : w877358 Ω F) (n : ℤ)
    (E : v211053 Ω F) (q : F) :
    q ∈ X.R n (-(E + Finsupp.single x 1)) ↔ q ∈ X.R n (-E) ∧ v325187 X n x.v901826 x (E x) q = 0 := by
  have hz := x.w768506 hC.w477299
  obtain ⟨-, -, -, -, h5, -, -, -, w004267, -⟩ := w833363 Ω F X x x.v901826 hz
  have hx : x.v494659 (-(n * X.K x) - (-(E + Finsupp.single x 1) : v211053 Ω F) x) q ↔
      x.v494659 (E x) (q / X.D x.v901826 ^ n) ∧ v325187 X n x.v901826 x (E x) q = 0 := by
    rw [w985406 (a' := (E x + 1) - n * X.K x) (by simp; ring), w004267, h5, h5]
    unfold v325187
    constructor
    · intro h
      exact ⟨fun l hl => h l (by omega), h (E x) (by omega)⟩
    · rintro ⟨h, h'⟩ l hl
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
      · exact h l hl
      · exact h'
  rw [w788411 hC, w788411 hC]
  constructor
  · intro h
    refine ⟨fun P => ?_, (hx.mp (h x)).2⟩
    by_cases hP : P = x
    · subst hP
      rw [w985406 (a' := E P - n * X.K P) (by simp; ring), w004267]
      exact (hx.mp (h P)).1
    · have := h P
      rwa [w985406 (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])] at this
  · rintro ⟨h, h'⟩ P
    by_cases hP : P = x
    · subst hP
      refine hx.mpr ⟨?_, h'⟩
      have := h P
      rwa [w985406 (a' := E P - n * X.K P) (by simp; ring), w004267] at this
    · have := h P
      rwa [w985406 (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])]

theorem w817434 (hC : w325526) (X : Frame Ω F) (n : ℤ) {E : v211053 Ω F} (hE : 0 ≤ E) :
    X.R n (-E) ≤ X.R n 0 := by
  intro q hq
  rw [w788411 hC] at hq ⊢
  intro P
  have h1 := Finsupp.le_def.mp hE P
  exact P.w826404 (by simp at h1 ⊢; omega) (hq P)

theorem w102933 (hC : w325526) (w833363 : w186646) (X : Frame Ω F) (x : w877358 Ω F) (n i : ℤ) :
    ∃ l : F →ₗ[Ω] Ω, ∀ q, l q = v325187 X n x.v901826 x i q := by
  obtain ⟨h1, h2, -⟩ := w833363 Ω F X x x.v901826 (x.w768506 hC.w477299)
  refine ⟨{ toFun := fun q => v325187 X n x.v901826 x i q, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro a a'
    simp only [v325187, add_div]
    exact h1 _ _ _
  · intro c a
    simp only [v325187, smul_div_assoc, RingHom.id_apply]
    exact h2 _ _ _

theorem w833940 (hC : w325526) (w833363 : w186646) (X : Frame Ω F) (x : w877358 Ω F) (n : ℤ)
    (E : v211053 Ω F) (w795580 : 2 * (w236986 Ω F : ℤ) ≤ (n • X.K + -E).v957260) :
    ∃ u ∈ X.R n (-E), v325187 X n x.v901826 x (E x) u ≠ 0 := by
  by_contra w713276
  push Not at w713276
  have hnb := hC.w905596 Ω F (n • X.K + -E) x w795580
  have heq : X.R n (-(E + Finsupp.single x 1)) = X.R n (-E) := by
    apply le_antisymm
    · intro q hq
      exact ((w182805 hC w833363 X x n E q).mp hq).1
    · intro q hq
      exact (w182805 hC w833363 X x n E q).mpr ⟨hq, w713276 q hq⟩
  have hd : n • X.K + -E - Finsupp.single x 1 = n • X.K + -(E + Finsupp.single x 1) := by
    rw [neg_add, ← add_assoc, sub_eq_add_neg]
  unfold Frame.R at heq
  rw [hd, heq] at hnb
  omega

theorem w882743 (hC : w325526) (w833363 : w186646) (X : Frame Ω F) (x : w877358 Ω F) {m : ℤ}
    {E : v211053 Ω F} {u s : F} (hu : u ∈ X.R m (-E)) (hs : s ∈ X.R 3 0) :
    u * s ∈ X.R (m + 3) (-E) ∧
      v325187 X (m + 3) x.v901826 x (E x) (u * s) = v325187 X m x.v901826 x (E x) u * v325187 X 3 x.v901826 x 0 s := by
  have hz := x.w768506 hC.w477299
  obtain ⟨-, -, -, -, -, -, -, w376869, w004267, -⟩ := w833363 Ω F X x x.v901826 hz
  have hD := X.w489988 hC.w041664 hC.w348956 hC.w302471 x hz
  rw [w788411 hC] at hu hs
  refine ⟨?_, ?_⟩
  · rw [w788411 hC]
    intro P
    have := P.w058150 hC.w633397 (hu P) (hs P)
    exact (w985406 (by simp; ring)).mp this
  · have hu' : x.v494659 (E x) (u / X.D x.v901826 ^ m) :=
      (w004267 m (E x) u).mp ((w985406 (by simp; ring)).mp (hu x))
    have hs' : x.v494659 0 (s / X.D x.v901826 ^ (3 : ℤ)) :=
      (w004267 3 0 s).mp ((w985406 (by simp)).mp (hs x))
    have := w376869 (E x) 0 _ _ hu' hs'
    rw [add_zero, div_mul_div_comm, ← zpow_add₀ hD] at this
    exact this

theorem w794362 (hC : w325526) (w833363 : w186646) (X : Frame Ω F) (x : w877358 Ω F) (ν : ℤ → F → ℝ≥0)
    (hν : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, ∀ q' ∈ X.R 3 0, ν (n + 3) (q * q') ≤ ν n q * ν 3 q')
    {m : ℤ} (hm : 2 ≤ m) {E : v211053 Ω F} (hE : 0 ≤ E) {u s : F} (hu : u ∈ X.R m (-E))
    (hs : s ∈ X.R 3 0) (j : ℕ) :
    u * s ^ j ∈ X.R (m + 3 * j) (-E) ∧
      v325187 X (m + 3 * j) x.v901826 x (E x) (u * s ^ j) = v325187 X m x.v901826 x (E x) u * v325187 X 3 x.v901826 x 0 s ^ j ∧
      ν (m + 3 * j) (u * s ^ j) ≤ ν m u * ν 3 s ^ j := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨w456038, w475049⟩ := w882743 hC w833363 X x h1 hs
    have e1 : m + 3 * ((j + 1 : ℕ) : ℤ) = m + 3 * j + 3 := by push_cast; ring
    rw [e1, pow_succ, ← mul_assoc]
    refine ⟨w456038, by rw [w475049, h2, pow_succ, mul_assoc], ?_⟩
    calc ν (m + 3 * j + 3) (u * s ^ j * s) ≤ ν (m + 3 * j) (u * s ^ j) * ν 3 s :=
          hν _ (by omega) _ (w817434 hC X _ hE h1) _ hs
      _ ≤ ν m u * ν 3 s ^ j * ν 3 s := mul_le_mul_of_nonneg_right h3 zero_le
      _ = ν m u * ν 3 s ^ (j + 1) := by rw [pow_succ, mul_assoc]

end w144417

end w439130.w902588.Height
