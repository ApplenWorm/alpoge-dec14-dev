import Mathlib
import P.M52385
import P.M19542
import P.M61749
import P.M14486
import P.M50828
import P.M11101
set_option autoImplicit false

namespace w810138
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma w229953 (A B : v460876 g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma w461544 (A B : v460876 g ℚ) : toR (A - B) = toR A - toR B := by
  ext i j; simp [toR]

private lemma w406579 {𝔩 : Lie g} {A : v460876 g ℚ} (h : A ∈ 𝔩) : toR A ∈ w398963 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma w627527 {𝔩 w431854 : Lie g} (h : 𝔩 ≤ w431854) : w398963 𝔩 ≤ w398963 w431854 :=
  Submodule.span_mono (Set.image_mono h)

private lemma w905870 {τ : w300491 g} {Y : v460876 g ℝ} : Y ∈ v034485 τ ↔ w040329 τ * Y + Y * w040329 τ = 0 := by
  simp [v034485]

private lemma w412480 {𝔞 𝔟 𝔡 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔡)
    {Y Z : v460876 g ℝ} (hY : Y ∈ w398963 𝔞) (w512847 : Z ∈ w398963 𝔟) : Y * Z - Z * Y ∈ w398963 𝔡 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction w512847 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      have := w406579 (h a ha b hb)
      rw [w461544, w229953, w229953] at this
      exact this
    | zero => simp
    | add z w _ _ hz hw =>
      convert add_mem hz hw using 1; noncomm_ring
    | smul c z _ hz =>
      convert Submodule.smul_mem _ c hz using 1
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1; noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

section Identities
variable {R : Type*} [Ring R]

private lemma w219408 {J A Y : R} (h : (J - A) * Y = Y * (J - A)) :
    J * Y - Y * J = A * Y - Y * A := by
  rw [sub_mul, mul_sub] at h
  have e : J * Y - Y * J - (A * Y - Y * A) = (J * Y - A * Y) - (Y * J - Y * A) := by abel
  rw [← sub_eq_zero, e, h, sub_self]

private lemma w597643 {J X : R} (w513829 : J * J = -1) :
    J * (X + J * X * J) + (X + J * X * J) * J = 0 := by
  have e : J * (X + J * X * J) + (X + J * X * J) * J = (J * J + 1) * X * J + J * X * (J * J + 1) := by
    noncomm_ring
  rw [e, w513829]; simp

private lemma w282835 {J X : R} (w513829 : J * J = -1) :
    J * (X - J * X * J) = (X - J * X * J) * J := by
  rw [← sub_eq_zero]
  have e : J * (X - J * X * J) - (X - J * X * J) * J = J * X * (J * J + 1) - (J * J + 1) * X * J := by
    noncomm_ring
  rw [e, w513829]; simp

private lemma w800419 {J k Y : R} (hk : J * k = k * J) (hY : J * Y + Y * J = 0) :
    J * (k * Y - Y * k) + (k * Y - Y * k) * J = 0 := by
  have e : J * (k * Y - Y * k) + (k * Y - Y * k) * J =
      (J * k - k * J) * Y + k * (J * Y + Y * J) - (J * Y + Y * J) * k - Y * (k * J - J * k) := by
    noncomm_ring
  rw [e, hY, hk]; simp

private lemma w387770 {J Y : R} (w513829 : J * J = -1) (hY : J * Y + Y * J = 0) :
    J * (J * Y - Y * J) - (J * Y - Y * J) * J = -(Y + Y + Y + Y) := by
  have e : J * (J * Y - Y * J) - (J * Y - Y * J) * J =
      (J * J + 1) * Y + Y * (J * J + 1) + (J * J + 1) * Y + Y * (J * J + 1) -
        (J * Y + Y * J) * J - J * (J * Y + Y * J) - (Y + Y + Y + Y) := by
    noncomm_ring
  rw [e, w513829, hY]; simp

end Identities

private lemma w306309 {𝔩 w368453 : Lie g} {τ : w300491 g} (hN : w496948 𝔩 τ)
    (hP : w398963 𝔩 ⊓ v034485 τ ≤ w398963 w368453) {X Y : v460876 g ℝ} (hX : X ∈ w398963 𝔩) (hY : Y ∈ w398963 𝔩 ⊓ v034485 τ) :
    X * Y - Y * X ∈ w398963 w368453 := by
  have w513829 : w040329 τ * w040329 τ = -1 := ((w550940 g).1 τ hN.1).1
  have w307118 : w040329 τ * X * w040329 τ ∈ w398963 𝔩 := (w085930 g 𝔩 τ hN).1 X hX
  have hp : X + w040329 τ * X * w040329 τ ∈ w398963 𝔩 ⊓ v034485 τ :=
    Submodule.mem_inf.mpr ⟨add_mem hX w307118, w905870.mpr (w597643 w513829)⟩
  have hk : X - w040329 τ * X * w040329 τ ∈ w398963 𝔩 := sub_mem hX w307118
  have hY' := Submodule.mem_inf.mp hY
  have w917051 : (X - w040329 τ * X * w040329 τ) * Y - Y * (X - w040329 τ * X * w040329 τ) ∈ w398963 w368453 :=
    hP (Submodule.mem_inf.mpr ⟨((w495906 g).2.2 𝔩).2.2.1 _ hk _ hY'.1,
      w905870.mpr (w800419 (w282835 w513829) (w905870.mp hY'.2))⟩)
  have w395747 : (X + w040329 τ * X * w040329 τ) * Y - Y * (X + w040329 τ * X * w040329 τ) ∈ w398963 w368453 :=
    ((w495906 g).2.2 w368453).2.2.1 _ (hP hp) _ (hP hY)
  have e : X * Y - Y * X = (1 / 2 : ℝ) • (((X - w040329 τ * X * w040329 τ) * Y - Y * (X - w040329 τ * X * w040329 τ)) +
      ((X + w040329 τ * X * w040329 τ) * Y - Y * (X + w040329 τ * X * w040329 τ))) := by
    have e2 : ((X - w040329 τ * X * w040329 τ) * Y - Y * (X - w040329 τ * X * w040329 τ)) +
        ((X + w040329 τ * X * w040329 τ) * Y - Y * (X + w040329 τ * X * w040329 τ)) = (2 : ℝ) • (X * Y - Y * X) := by
      rw [two_smul]; noncomm_ring
    rw [e2, smul_smul]; norm_num
  rw [e]
  exact Submodule.smul_mem _ _ (add_mem w917051 w395747)

private lemma w594879 {𝔩 : Lie g} {T : Set (v460876 g ℚ)}
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : v460876 g ℝ) :
    Y ∈ w398963 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have e : (𝔩 : Set (v460876 g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := by
    ext A; exact hT A
  rw [show w398963 𝔩 = w600514 {A | ∀ B ∈ T, (B * A).trace = 0} from congrArg w600514 e]
  exact (w495906 g).2.1 T Y

private lemma w267144 {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n R) : (B * (A * X - X * A)).trace = ((B * A - A * B) * X).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, trace_mul_comm]

private lemma v596585 {𝔩 w368453 : Lie g} {τ : w300491 g} (hN : w496948 𝔩 τ)
    (hP : w398963 𝔩 ⊓ v034485 τ ≤ w398963 w368453) (w159613 : ∀ w431854 : Lie g, w398963 𝔩 ⊓ v034485 τ ≤ w398963 w431854 → w368453 ≤ w431854) :
    𝔩 ≤ w368453.normalizer := by
  intro A hA
  rw [LieSubalgebra.mem_normalizer_iff]
  have key : ∀ U V, U ∈ w368453 → V ∈ w368453 → U * V - V * U ∈ w368453 := fun U V hU hV => by
    simpa [Ring.lie_def] using w368453.lie_mem hU hV
  let 𝔪 : Lie g :=
    { carrier := {X | X ∈ w368453 ∧ A * X - X * A ∈ w368453}
      add_mem' := fun {X Y} hX hY => ⟨w368453.add_mem hX.1 hY.1, by
        have e : A * (X + Y) - (X + Y) * A = (A * X - X * A) + (A * Y - Y * A) := by noncomm_ring
        rw [e]; exact w368453.add_mem hX.2 hY.2⟩
      zero_mem' := ⟨w368453.zero_mem, by simp⟩
      smul_mem' := fun c X hX => ⟨w368453.smul_mem c hX.1, by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact w368453.smul_mem c hX.2⟩
      lie_mem' := fun {X Y} hX hY => ⟨w368453.lie_mem hX.1 hY.1, by
        rw [Ring.lie_def]
        have e : A * (X * Y - Y * X) - (X * Y - Y * X) * A =
            ((A * X - X * A) * Y - Y * (A * X - X * A)) + (X * (A * Y - Y * A) - (A * Y - Y * A) * X) := by
          noncomm_ring
        rw [e]
        exact w368453.add_mem (key _ _ hX.2 hY.1) (key _ _ hX.1 hY.2)⟩ }
  obtain ⟨T, hT⟩ := ((w495906 g).1 w368453.toSubmodule).2
  have hT₀ : ∀ X, X ∈ w368453 ↔ ∀ B ∈ (T : Set (v460876 g ℚ)), (B * X).trace = 0 := fun X => by
    simpa using hT X
  let T' : Set (v460876 g ℚ) := (T : Set (v460876 g ℚ)) ∪ (fun B => B * A - A * B) '' (T : Set (v460876 g ℚ))
  have w846496 : ∀ X, X ∈ 𝔪 ↔ ∀ B ∈ T', (B * X).trace = 0 := fun X => by
    show X ∈ w368453 ∧ A * X - X * A ∈ w368453 ↔ _
    rw [hT₀, hT₀]
    simp only [T', Set.forall_mem_union, Set.forall_mem_image, w267144]
  have hle : w368453 ≤ 𝔪 := w159613 𝔪 (fun Y hY => by
    rw [w594879 w846496]
    have w896554 := (w594879 hT₀ Y).mp (hP hY)
    have w797287 := (w594879 hT₀ _).mp (w306309 hN hP (w406579 hA) hY)
    simp only [T', Set.forall_mem_union, Set.forall_mem_image]
    refine ⟨w896554, fun B hB => ?_⟩
    rw [w461544, w229953, w229953, ← w267144]
    exact w797287 B hB)
  intro X hX
  rw [Ring.lie_def]
  exact (hle hX).2

private lemma w173361 {𝔩 : Lie g} {τ : w300491 g} (hN : w496948 𝔩 τ) :
    ∃ w368453 ≤ 𝔩, v970510 w368453 τ ∧ v460018 w368453 τ = v460018 𝔩 τ ∧ 𝔩 ≤ w368453.normalizer := by
  set 𝒮 : Set (Lie g) := {w431854 | w398963 𝔩 ⊓ v034485 τ ≤ w398963 w431854}
  have hP : w398963 𝔩 ⊓ v034485 τ ≤ w398963 (sInf 𝒮) := by
    rw [(w890549 g).1 𝒮]; exact le_iInf₂ fun 𝔥 h => h
  have w159613 : ∀ w431854 : Lie g, w398963 𝔩 ⊓ v034485 τ ≤ w398963 w431854 → sInf 𝒮 ≤ w431854 := fun w431854 h => sInf_le h
  have hle : sInf 𝒮 ≤ 𝔩 := w159613 𝔩 inf_le_left
  have hnorm := v596585 hN hP w159613
  obtain ⟨A₀, w729200, hA₀⟩ := (w085930 g 𝔩 τ hN).2.2.2.2.1
  have hN₀ : w496948 (sInf 𝒮) τ := by
    refine ⟨hN.1, fun A hA => hN.2.1 A (hle hA), fun B hB => ?_⟩
    rw [w219408 (hA₀ _ (w627527 hle (w406579 hB))).1]
    refine w412480 (fun a ha b hb => ?_) w729200 (w406579 hB)
    have := (LieSubalgebra.mem_normalizer_iff _ _).mp (hnorm ha) b hb
    simpa [Ring.lie_def] using this
  refine ⟨sInf 𝒮, hle, ⟨hN₀, fun w431854 h => w159613 w431854 (le_trans (le_inf hP inf_le_right) h)⟩, ?_, hnorm⟩
  refine Set.Subset.antisymm (fun τ₁ h => ⟨h.1, w627527 hle h.2⟩) ?_
  exact ((w504161 g 𝔩 τ hN).2.2.2.1 _ hN₀).1.mpr hP

private lemma w101346 {𝔩 w431854 : Lie g} {τ τ' : w300491 g} (hT : v970510 𝔩 τ) (hN' : w496948 w431854 τ')
    (hs : v460018 𝔩 τ ⊆ v460018 w431854 τ') : 𝔩 ≤ w431854 := by
  have hτ : τ ∈ v460018 w431854 τ' := hs (w504161 g 𝔩 τ hT.1).1
  obtain ⟨w862039, hws, -⟩ := (w504161 g w431854 τ' hN').2.1 τ hτ
  apply hT.2
  rw [← ((w504161 g 𝔩 τ hT.1).2.2.2.1 w431854 w862039).1, hws]
  exact hs

private lemma w026312 {𝔩 : Lie g} {τ : w300491 g} (hT : v970510 𝔩 τ) (A : v460876 g ℚ) (hA : A ∈ 𝔩) :
    A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A} := by
  set D := Submodule.span ℚ {C : v460876 g ℚ | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}
  have hD : D ≤ 𝔩.toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa [Ring.lie_def] using 𝔩.lie_mem ha hb)
  let 𝔡 : Lie g :=
    { D with lie_mem' := fun {x y} hx hy => Submodule.subset_span ⟨x, hD hx, y, hD hy, Ring.lie_def x y⟩ }
  have hgen : ∀ a ∈ 𝔩, ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔡 := fun a ha b hb =>
    Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  have hN := hT.1
  have w513829 : w040329 τ * w040329 τ = -1 := ((w550940 g).1 τ hN.1).1
  obtain ⟨A₀, w729200, hA₀⟩ := (w085930 g 𝔩 τ hN).2.2.2.2.1
  have hP : w398963 𝔩 ⊓ v034485 τ ≤ w398963 𝔡 := fun Y hY => by
    obtain ⟨w256161, w817816⟩ := Submodule.mem_inf.mp hY
    have w821262 := w905870.mp w817816
    have w512847 : A₀ * Y - Y * A₀ ∈ w398963 𝔩 := ((w495906 g).2.2 𝔩).2.2.1 _ w729200 _ w256161
    have hJY : w040329 τ * Y - Y * w040329 τ = A₀ * Y - Y * A₀ := w219408 (hA₀ Y w256161).1
    have w988594 := w219408 (hA₀ _ w512847).1
    rw [← hJY, w387770 w513829 w821262] at w988594
    have e : Y = (-1 / 4 : ℝ) • (A₀ * (A₀ * Y - Y * A₀) - (A₀ * Y - Y * A₀) * A₀) := by
      rw [← hJY, ← w988594]; module
    rw [e]
    exact Submodule.smul_mem _ _ (w412480 hgen w729200 w512847)
  exact hT.2 𝔡 hP hA

theorem w936678 : w814132 := by
  intro g 𝔩 τ
  refine ⟨w173361, fun hT => ⟨fun τ₁ hτ₁ => ?_, w026312 hT, fun w431854 τ' hN' hs =>
    w101346 hT hN' hs⟩⟩
  obtain ⟨-, hws, -⟩ := (w504161 g 𝔩 τ hT.1).2.1 τ₁ hτ₁
  obtain ⟨w075773, hle, hT₁, w705239, -⟩ := w173361 ((w504161 g 𝔩 τ hT.1).2.1 τ₁ hτ₁).1
  have w112245 : 𝔩 ≤ w075773 := w101346 hT hT₁.1 (by rw [w705239, hws])
  rwa [le_antisymm hle w112245] at hT₁

end w810138
