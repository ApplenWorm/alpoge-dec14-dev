import P.M90018
import P.M19542
import P.M63649
import P.M14486
import P.M57956
import P.M98114

set_option autoImplicit false
noncomputable section
namespace w872523.P.v162158
open Matrix
open w810138 (w300491 v460876 w613553 w499241 w040329)
open w299695 (w524132)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem w856003 {κ : Type} [DecidableEq κ] : v930430 ℝ (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem w453077 {α β : Type} : v930430 ℝ (0 : Matrix α β ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem w891377 {α β γ δ : Type} (A : Matrix α γ ℤ) (B : Matrix α δ ℤ) (C : Matrix β γ ℤ)
    (D : Matrix β δ ℤ) : v930430 ℝ (fromBlocks A B C D) = fromBlocks (v930430 ℝ A) (v930430 ℝ B) (v930430 ℝ C) (v930430 ℝ D) :=
  fromBlocks_map _ _ _ _ _

theorem w918805 {ι κ : Type} (A A' : Matrix ι ι ℤ) (B B' : Matrix ι κ ℤ) (C C' : Matrix κ ι ℤ) (D D' : Matrix κ κ ℤ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem w355121 {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (C : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem w007224 {ι : Type} [Fintype ι] [DecidableEq ι] (L : w911996 Unit ι) (x : Matrix ι ι ℤ) :
    x ∈ Hom L L (⊥ : Subgroup Unit) ↔ v930430 ℝ x * L.j = L.j * v930430 ℝ x := by
  show (v930430 ℝ x * L.j = L.j * v930430 ℝ x ∧ ∀ s ∈ (⊥ : Subgroup Unit), v930430 w603599 x * L.ρ s = L.ρ s * v930430 w603599 x) ↔ _
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun s _ => ?_⟩⟩
  rw [Subsingleton.elim s 1, map_one, Matrix.mul_one, Matrix.one_mul]

theorem w370789 {ι : Type} [Fintype ι] [DecidableEq ι] (L : w911996 Unit ι) (N : ℕ) : Proj (Hom L L ⊥) N ↔ (0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y,
    v930430 ℝ y * L.j = L.j * v930430 ℝ y ∧ ∀ z, v930430 ℝ z * L.j = L.j * v930430 ℝ z → ((N • x - y) * z).trace = 0) := by
  simp only [Proj, w007224]

theorem w951989 {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * -C = -C * A) : A * C = C * A := by
  rwa [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h

theorem w279971 {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * C = C * A) : A * -C = -C * A := by
  rw [Matrix.mul_neg, Matrix.neg_mul, h]

theorem w743614 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {j : Matrix ι ι ℝ} {M : Matrix κ κ ℝ} (a : Matrix κ ι ℤ) (b : Matrix ι κ ℤ)
    (hba : b * a = 1) (ha : v930430 ℝ a * j = M * v930430 ℝ a) (hb : v930430 ℝ b * M = j * v930430 ℝ b) {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, v930430 ℝ y * M = M * v930430 ℝ y ∧
      ∀ z, v930430 ℝ z * M = M * v930430 ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y, v930430 ℝ y * j = j * v930430 ℝ y ∧
      ∀ z, v930430 ℝ z * j = j * v930430 ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨y, hy, hyz⟩ := h.2 (a * x * b)
  refine ⟨b * y * a, ?_, fun z hz => ?_⟩
  · simp only [w099627]
    calc v930430 ℝ b * v930430 ℝ y * v930430 ℝ a * j = v930430 ℝ b * (v930430 ℝ y * M) * v930430 ℝ a := by
          rw [Matrix.mul_assoc _ (v930430 ℝ a), ha]; simp only [Matrix.mul_assoc]
      _ = v930430 ℝ b * M * v930430 ℝ y * v930430 ℝ a := by rw [hy]; simp only [Matrix.mul_assoc]
      _ = j * (v930430 ℝ b * v930430 ℝ y * v930430 ℝ a) := by rw [hb]; simp only [Matrix.mul_assoc]
  · have hw : v930430 ℝ (a * z * b) * M = M * v930430 ℝ (a * z * b) := by
      simp only [w099627]
      calc v930430 ℝ a * v930430 ℝ z * v930430 ℝ b * M = v930430 ℝ a * (v930430 ℝ z * j) * v930430 ℝ b := by
            rw [Matrix.mul_assoc _ (v930430 ℝ b), hb]; simp only [Matrix.mul_assoc]
        _ = v930430 ℝ a * j * v930430 ℝ z * v930430 ℝ b := by rw [hz]; simp only [Matrix.mul_assoc]
        _ = M * (v930430 ℝ a * v930430 ℝ z * v930430 ℝ b) := by rw [ha]; simp only [Matrix.mul_assoc]
    have e1 : (a * x * b * (a * z * b)).trace = (x * z).trace := by
      rw [show a * x * b * (a * z * b) = a * (x * (b * a) * z * b) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, hba, Matrix.mul_one, Matrix.mul_assoc (x * z) b a,
        Matrix.mul_assoc x z (b * a), hba, Matrix.mul_one]
    have e2 : (y * (a * z * b)).trace = (b * y * a * z).trace := by
      rw [show y * (a * z * b) = y * a * z * b by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        show b * (y * a * z) = b * y * a * z by simp only [Matrix.mul_assoc]]
    have key : ((N • (a * x * b) - y) * (a * z * b)).trace = ((N • x - b * y * a) * z).trace := by
      simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, e1, e2]
    rw [← key]; exact hyz _ hw

theorem w341325 {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, v930430 ℝ y * M = M * v930430 ℝ y ∧
      ∀ z, v930430 ℝ z * M = M * v930430 ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ, ∃ y, v930430 ℝ y * fromBlocks M 0 0 M = fromBlocks M 0 0 M * v930430 ℝ y ∧
      ∀ z, v930430 ℝ z * fromBlocks M 0 0 M = fromBlocks M 0 0 M * v930430 ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  choose f hf1 hf2 using h.2
  obtain ⟨x1, w838305, w862646, w023185, rfl⟩ : ∃ a b c d, x = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks x).symm⟩
  refine ⟨fromBlocks (f x1) (f w838305) (f w862646) (f w023185), ?_, fun z hz => ?_⟩
  · simp only [w891377, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hf1]
  · obtain ⟨w617143, w020316, w209388, w574720, rfl⟩ : ∃ a b c d, z = fromBlocks a b c d :=
      ⟨_, _, _, _, (fromBlocks_toBlocks z).symm⟩
    simp only [w891377, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [fromBlocks_smul, w918805, fromBlocks_multiply, w355121, Matrix.trace_add, Matrix.trace_add,
      hf2 _ _ h1, hf2 _ _ h2, hf2 _ _ h3, hf2 _ _ h4]
    simp


theorem w215466 {h : ℕ} (S : Set (v460876 h ℚ)) (x : v460876 h ℚ) :
    x ∈ w230523.w568142 S ((⊥ : Submodule ℚ (v460876 h ℚ)) : Set (v460876 h ℚ)) ↔ ∀ y ∈ S, x * y = y * x := by
  simp only [w230523.w568142, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero]

def w203564 {h : ℕ} (S : Set (v460876 h ℚ)) : Submodule ℚ (v460876 h ℚ) where
  carrier := w230523.w568142 S ((⊥ : Submodule ℚ (v460876 h ℚ)) : Set (v460876 h ℚ))
  add_mem' {x x'} hx hx' := (w215466 S _).2 fun y hy => by
    rw [Matrix.add_mul, Matrix.mul_add, (w215466 S x).1 hx y hy, (w215466 S x').1 hx' y hy]
  zero_mem' := (w215466 S _).2 fun y _ => by rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c x hx := (w215466 S _).2 fun y hy => by
    rw [Matrix.smul_mul, Matrix.mul_smul, (w215466 S x).1 hx y hy]

theorem w627527 {h : ℕ} {a b : w810138.Lie h} (hle : a ≤ b) : w810138.w398963 a ≤ w810138.w398963 b := by
  unfold w810138.w398963 w810138.w600514
  exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 hle))

theorem w923132 {h : ℕ} {τ : w300491 h} (hτ : τ ∈ w499241 h) (x : v460876 h ℚ) :
    x ∈ w203564 (w810138.v804134 τ : Set (v460876 h ℚ)) ↔ w810138.toR x * w040329 τ = w040329 τ * w810138.toR x := by
  obtain ⟨-, -, -, w362383, hmt⟩ := w810138.w890549 h
  obtain ⟨𝔷, w027236, w780194⟩ := w362383 {x}
  obtain ⟨hadm, w159613⟩ := hmt τ hτ
  refine ⟨fun hx => ?_, fun hx => (w215466 _ x).2 fun y hy => ?_⟩
  · have hle : w810138.v804134 τ ≤ 𝔷 := fun y hy => (w027236 y).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact ((w215466 _ x).1 hx y hy).symm
    exact ((w780194 (w040329 τ)).1 (w627527 hle hadm.2.2) x (Set.mem_singleton x)).symm
  · have hcx : w040329 τ ∈ w810138.w398963 𝔷 := (w780194 (w040329 τ)).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact hx.symm
    exact ((w027236 y).1 (w159613 𝔷 hcx hy) x (Set.mem_singleton x)).symm

theorem w920146 {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set (Matrix ι ι ℚ)} {A B : ℝ}
    (h : w230523.v721114 U A) (hAB : A ≤ B) : w230523.v721114 U B := by
  intro x hx
  refine Submodule.span_mono ?_ (h hx)
  rintro y ⟨hy, z, hz, hb⟩
  exact ⟨hy, z, hz, fun i k => (hb i k).trans hAB⟩

theorem w534938 {h : ℕ} (z : v460876 h ℤ) : w810138.toR (w230523.w277309 z) = v930430 ℝ z := by
  ext i k; simp [w810138.toR, w230523.w277309]

theorem w510758 {h : ℕ} (z : v460876 h ℤ) : w810138.toR (w810138.v886128 z) = v930430 ℝ z := by
  ext i k; simp [w810138.toR, w810138.v886128]

theorem w599891 {h : ℕ} (N : ℕ) (x B : v460876 h ℤ) :
    w230523.w277309 (N • x - B) = (N : ℚ) • w230523.w277309 x - w230523.w277309 B := by
  ext i k
  simp only [w230523.w277309, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp

theorem w356960 {h : ℕ} : (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ) = -Matrix.J (Fin h) ℝ := by
  rw [Matrix.map_neg _ Int.cast_neg, Matrix.J, Matrix.J, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_neg _ Int.cast_neg, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem w475089 {h : ℕ} {τ : w300491 h} (hτ : τ ∈ w499241 h) :
    w872523.v601406 (fun _ => (1 : w603599)) (w911996.w708695 (-w040329 τ)) (-Matrix.J (Fin h) ℤ) := by
  obtain ⟨hsq, w217862, hpos, -⟩ := (w810138.w550940 h).1 τ hτ
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · show -w040329 τ * -w040329 τ = -1
    rw [neg_mul_neg]; exact hsq
  · rw [Matrix.transpose_neg, Matrix.J_transpose]
  · show ((-w040329 τ)ᵀ * (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ)).PosDef
    have e : (w040329 τ)ᵀ * Matrix.J (Fin h) ℝ = w810138.w814766 τ := by
      rw [w810138.w814766]; exact eq_neg_of_add_eq_zero_left w217862
    rw [w356960, Matrix.transpose_neg, neg_mul_neg, e]; exact hpos
  · simp [w911996.w708695]

theorem w950087 {h : ℕ} {τ : w300491 h} (adj : w243231) (hτ : τ ∈ w499241 h) :
    w230523.w344292 (w203564 (w810138.v804134 τ : Set (v460876 h ℚ)) : Set (v460876 h ℚ)) := by
  intro x hx w118788
  obtain ⟨m, B, hm, hB⟩ := w230523.Z.v563462 x
  have w838072 := (adj Unit (w613553 h) (w911996.w708695 (-w040329 τ)) (fun _ => 1) (-Matrix.J (Fin h) ℤ) ⊥ (w475089 hτ)).2
  have hxc := (w923132 hτ x).1 hx
  have w552476 : v930430 ℝ B = (m : ℝ) • w810138.toR x := by
    rw [← w534938, hB]; ext i k; simp [w810138.toR]
  have w536209 : B ∈ Hom (w911996.w708695 (-w040329 τ)) (w911996.w708695 (-w040329 τ)) ⊥ := by
    rw [w007224]
    show v930430 ℝ B * -w040329 τ = -w040329 τ * v930430 ℝ B
    rw [w552476, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, hxc]
  have w670538 : ∀ z ∈ Hom (w911996.w708695 (-w040329 τ)) (w911996.w708695 (-w040329 τ)) ⊥, (B * z).trace = 0 := by
    intro z hz
    rw [w007224] at hz
    have hz' : w230523.w277309 z ∈ w203564 (w810138.v804134 τ : Set (v460876 h ℚ)) :=
      (w923132 hτ _).2 (by rw [w534938]; exact w951989 hz)
    have : (((B * z).trace : ℤ) : ℚ) = 0 := by
      rw [← w230523.Z.w023601, hB, Matrix.smul_mul, Matrix.trace_smul, w118788 _ hz', smul_zero]
    exact_mod_cast this
  have hB0 := w838072 B w536209 w670538
  subst hB0
  have h0 : (m : ℚ) • x = 0 := by rw [← hB]; ext i k; simp [w230523.w277309]
  exact (smul_eq_zero.1 h0).resolve_left hm

theorem w706815 {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} {τ : w300491 h} {j : Matrix ι ι ℝ}
    (hτ : τ ∈ w499241 h) (hf : w107230 j τ) (γ : w810138.w467740 h) : w107230 j (w810138.v089970 γ.1 τ) := by
  obtain ⟨a, b, hba, ha, hb⟩ := hf
  obtain ⟨hact, w217862, -, hα⟩ := w810138.w465531 h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : v930430 ℝ (γ⁻¹).1 * v930430 ℝ γ.1 = 1 := by rw [← w099627, h1, w856003]
  have w778600 : ∀ {μ : Type} (Y : Matrix (w613553 h) μ ℝ), v930430 ℝ (γ⁻¹).1 * (v930430 ℝ γ.1 * Y) = Y := by
    intro μ Y; rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]
  have hcx : w040329 (w810138.v089970 γ.1 τ) = v930430 ℝ γ.1 * w040329 τ * v930430 ℝ (γ⁻¹).1 := by
    have := ((hα _ (w217862 γ).1).2 τ hτ).2.1
    rw [← hact] at this
    rw [this, w510758, Matrix.inv_eq_left_inv hgi]
  refine ⟨γ.1 * a, b * (γ⁻¹).1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ⁻¹).1, h1, Matrix.one_mul, hba]
  · rw [w099627, Matrix.mul_assoc, ha, hcx]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, w778600]
  · calc v930430 ℝ (b * (γ⁻¹).1) * -w040329 (w810138.v089970 γ.1 τ) = -(v930430 ℝ b * (w040329 τ * v930430 ℝ (γ⁻¹).1)) := by
          rw [w099627, hcx]; simp only [Matrix.mul_neg, Matrix.mul_assoc, w778600]
      _ = v930430 ℝ b * -w040329 τ * v930430 ℝ (γ⁻¹).1 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = j * v930430 ℝ (b * (γ⁻¹).1) := by rw [hb, w099627, Matrix.mul_assoc]

theorem v537254 {h R X : ℕ} {τ : w300491 h} (adj : w243231) (num : w181703) (hR : w524132 R) (h4 : 4 * h ≤ R)
    (hτ : τ ∈ w499241 h) (hc : w872523.Core τ X) : ∃ N ≤ w857491 4 R X, (0 < N ∧ ∀ x : Matrix (w613553 h) (w613553 h) ℤ, ∃ y,
      v930430 ℝ y * -w040329 τ = -w040329 τ * v930430 ℝ y ∧
        ∀ z, v930430 ℝ z * -w040329 τ = -w040329 τ * v930430 ℝ z → ((N • x - y) * z).trace = 0) := by
  have hcard : Fintype.card (w613553 h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have key := w923132 hτ
  have w387345 : w230523.v721114 (w203564 (w810138.v804134 τ : Set (v460876 h ℚ)) : Set (v460876 h ℚ)) (w857491 2 R X : ℝ) := by
    obtain ⟨c2, w009678, H2⟩ := w230523.Z.w045014 w230523.v385814 (w613553 h) R hR hcard
    have hbot : w230523.v721114 ((⊥ : Submodule ℚ (v460876 h ℚ)) : Set (v460876 h ℚ)) (X : ℝ) := by
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
    have h2 := ((H2 X (Nat.cast_nonneg X)).2.2 (w810138.v804134 τ).toSubmodule ⊥ hc.2 hbot).2.2
    refine w920146 h2 ?_
    have : (X + 2) ^ c2 ≤ w857491 2 R X := by
      show (X + 2) ^ c2 ≤ (X + 2) ^ w299695.E 2 R
      exact Nat.pow_le_pow_right (by omega) w009678
    exact_mod_cast this
  have hnd := w950087 adj hτ
  obtain ⟨c1, hc1, H1⟩ := w230523.Z.w267543 (w613553 h) R hR hcard
  obtain ⟨N, hD, w729679⟩ :=
    (H1 (w203564 (w810138.v804134 τ : Set (v460876 h ℚ))) (w857491 2 R X : ℝ) (Nat.cast_nonneg _) w387345).2 hnd
  have hN : N ≤ w857491 4 R X := by
    have h0 : (w857491 2 R X + 2) ^ c1 ≤ w857491 1 R (w857491 2 R X) := by
      show (w857491 2 R X + 2) ^ c1 ≤ (w857491 2 R X + 2) ^ w299695.E 1 R
      exact Nat.pow_le_pow_right (by omega) hc1
    have h1 : (N : ℝ) ≤ (w857491 1 R (w857491 2 R X) : ℝ) := w729679.trans (by exact_mod_cast h0)
    have w860464 : N ≤ w857491 1 R (w857491 2 R X) := by exact_mod_cast h1
    exact w860464.trans (num.1 1 2 4 R (w857491 2 R X) X hR (by norm_num) (by norm_num) le_rfl)
  refine ⟨N, hN, hD.1, fun x => ?_⟩
  obtain ⟨B, hB, w166854⟩ := hD.2 x
  refine ⟨B, w279971 (by rw [← w534938]; exact (key _).1 hB), fun z hz => ?_⟩
  have hz' : w230523.w277309 z ∈ w203564 (w810138.v804134 τ : Set (v460876 h ℚ)) :=
    (key _).2 (by rw [w534938]; exact w951989 hz)
  have : ((((N • x - B) * z).trace : ℤ) : ℚ) = 0 := by
    rw [← w230523.Z.w023601, w599891]; exact w166854 _ hz'
  exact_mod_cast this

end w872523.P.v162158

open Matrix w872523 w872523.P.v162158
open w810138 (w040329)

theorem w872523.P.w314679 (adj : w872523.w243231) (num : w872523.w181703) : w872523.w191386 := by
  intro ι _ _ h R X τ j hR h4 hfac hτ
  refine ⟨fun γ => w706815 hτ hfac γ, fun hc => ?_⟩
  obtain ⟨N, hN, hP⟩ := v537254 adj num hR h4 hτ hc
  obtain ⟨a, b, hba, ha, hb⟩ := hfac
  have hb' : -(v930430 ℝ b * w040329 τ) = j * v930430 ℝ b := by rw [← Matrix.mul_neg]; exact hb
  refine ⟨N, hN, (w370789 _ N).2 (w743614 a b hba ha hb hP), (w370789 _ N).2 ?_⟩
  exact w743614 (j := fromBlocks j 0 0 (-w040329 τ)) (M := fromBlocks (-w040329 τ) 0 0 (-w040329 τ))
    (fromBlocks a 0 0 1) (fromBlocks b 0 0 1) (by simp [fromBlocks_multiply, hba])
    (by rw [w891377]; simp [fromBlocks_multiply, ha])
    (by rw [w891377]; simp [fromBlocks_multiply, hb]) (w341325 hP)
