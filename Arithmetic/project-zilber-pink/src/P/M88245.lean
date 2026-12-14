import Mathlib
import P.M25747
set_option autoImplicit false
noncomputable section
namespace w581521.w260135
open Matrix
open _root_.w581521.Lie (w059037)

section
variable {n : ℕ} (L : w148367 n) (R : Type) [CommRing R]

theorem w823351 (x x' : w295602 n R) : ad L R (x + x') = ad L R x + ad L R x' := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem w002508 (a : R) (x : w295602 n R) : ad L R (a • x) = a • ad L R x := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem w267255 (x : w295602 n R) (k j : Fin n) : ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem w648318 (i j : Fin n) : (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
    (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
    ∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  exact h'

theorem w525317 (x x' : w295602 n R) : ad L R x * ad L R x' =
    ∑ i, ∑ j, (x i * x' j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) := by
  unfold ad
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]

theorem w446974 (x x' : w295602 n R) : ad L R (ad L R x *ᵥ x') = ad L R x * ad L R x' - ad L R x' * ad L R x := by
  have e2 : ad L R x' * ad L R x = ∑ i, ∑ j, (x i * x' j) • ((L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    rw [w525317, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (x' j)]
  have w573381 : ∀ k, (ad L R x *ᵥ x') k = ∑ i, ∑ j, x i * x' j * (L.c i k j : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, w267255, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [w525317, e2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub, w648318, Finset.smul_sum, smul_smul]
  have hd : ∀ v : w295602 n R, ad L R v = ∑ k, v k • (L.c k).map (Int.cast : ℤ → R) := fun v => rfl
  rw [hd (ad L R x *ᵥ x')]
  simp only [w573381, Finset.sum_smul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

theorem w709094 (x x' : w295602 n R) : x ⬝ᵥ w825663 L R *ᵥ x' = (ad L R x * ad L R x').trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      (((L.c i * L.c j).trace : ℤ) : R) := by
    intro i j
    simp [Matrix.trace, Matrix.mul_apply]
  rw [w525317]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht]
  simp only [w825663, Matrix.of_apply]
  ring

theorem w541802 (x x' : w295602 n R) : x ⬝ᵥ w825663 L R *ᵥ x' = x' ⬝ᵥ w825663 L R *ᵥ x := by
  rw [w709094, w709094, Matrix.trace_mul_comm]

theorem w038094 (x b c : w295602 n R) : x ⬝ᵥ w825663 L R *ᵥ (ad L R b *ᵥ c) = (ad L R x *ᵥ b) ⬝ᵥ w825663 L R *ᵥ c := by
  rw [w709094, w709094, w446974, w446974]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle (ad L R x) (ad L R c) (ad L R b)]
end

theorem w041305 {n : ℕ} (L' : w148367 n) (v x x' : w295602 n ℚ) : v ⬝ᵥ w825663 L' ℚ *ᵥ (x + x') = v ⬝ᵥ w825663 L' ℚ *ᵥ x + v ⬝ᵥ w825663 L' ℚ *ᵥ x' := by
  rw [Matrix.mulVec_add, dotProduct_add]

theorem w245535 {n : ℕ} (p q r : ℤ) (w747348 w583709 w462446 : w295602 n ℤ) :
    w684624 (p • w747348 + q • w583709 + r • w462446) = (p : ℚ) • w684624 w747348 + (q : ℚ) • w684624 w583709 + (r : ℚ) • w684624 w462446 := by
  ext i
  simp [w684624]

theorem w682609 (D : w063846) (Z E U : w508236 D.n) (N N' N'' : ℕ)
    (w802905 : ∀ a ∈ Z, ∀ b ∈ E, a ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0) (w538570 : ∀ a ∈ Z, ∀ b ∈ U, a ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0)
    (w179563 : ∀ a ∈ E, ∀ b ∈ U, a ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0)
    (w512847 : D.v699124 Z N) (hE : D.v699124 E N') (hU : D.v699124 U N'') : D.v699124 (Z ⊔ E ⊔ U) (N * N' * N'') := by
  obtain ⟨p1, f1⟩ := w512847
  obtain ⟨p2, f2⟩ := hE
  obtain ⟨w042049, w207706⟩ := hU
  have s1 : ∀ a ∈ E, ∀ b ∈ Z, a ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [w541802]; exact w802905 b hb a ha
  have s2 : ∀ a ∈ U, ∀ b ∈ Z, a ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [w541802]; exact w538570 b hb a ha
  have w624511 : ∀ a ∈ U, ∀ b ∈ E, a ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [w541802]; exact w179563 b hb a ha
  refine ⟨Nat.mul_pos (Nat.mul_pos p1 p2) w042049, fun a => ?_⟩
  obtain ⟨w747348, m1, w456038⟩ := f1 a
  obtain ⟨w583709, w066881, w475049⟩ := f2 a
  obtain ⟨w462446, w894543, w303567⟩ := w207706 a
  refine ⟨((N' * N'' : ℕ) : ℤ) • w747348 + ((N * N'' : ℕ) : ℤ) • w583709 + ((N * N' : ℕ) : ℤ) • w462446, ?_, ?_⟩
  · rw [w245535]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left m1)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right w066881))))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right w894543))
  · intro x hx
    obtain ⟨y, hy, w766109, hxu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨xz, hxz, w379932, hxe, rfl⟩ := Submodule.mem_sup.mp hy
    rw [w245535, w041305, w041305]
    have hz : (((N * N' * N'' : ℕ) : ℚ) • w684624 a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • w684624 w747348 + (((N * N'' : ℕ) : ℤ) : ℚ) • w684624 w583709 +
        (((N * N' : ℕ) : ℤ) : ℚ) • w684624 w462446)) ⬝ᵥ w825663 D.L ℚ *ᵥ xz = 0 := by
      have h1 := w456038 xz hxz
      have h2 := s1 _ w066881 _ hxz
      have h3 := s2 _ w894543 _ hxz
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N' : ℚ) * N'') * h1
    have he : (((N * N' * N'' : ℕ) : ℚ) • w684624 a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • w684624 w747348 + (((N * N'' : ℕ) : ℤ) : ℚ) • w684624 w583709 +
        (((N * N' : ℕ) : ℤ) : ℚ) • w684624 w462446)) ⬝ᵥ w825663 D.L ℚ *ᵥ w379932 = 0 := by
      have h1 := w475049 w379932 hxe
      have h2 := w802905 _ m1 _ hxe
      have h3 := w624511 _ w894543 _ hxe
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N'') * h1
    have hu : (((N * N' * N'' : ℕ) : ℚ) • w684624 a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • w684624 w747348 + (((N * N'' : ℕ) : ℤ) : ℚ) • w684624 w583709 +
        (((N * N' : ℕ) : ℤ) : ℚ) • w684624 w462446)) ⬝ᵥ w825663 D.L ℚ *ᵥ w766109 = 0 := by
      have h1 := w303567 w766109 hxu
      have h2 := w538570 _ m1 _ hxu
      have h3 := w179563 _ w066881 _ hxu
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N') * h1
    rw [hz, he, hu, add_zero, add_zero]

section
variable {n : ℕ}

def w243004 (n : ℕ) : w295602 n ℚ →ₗ[ℚ] w295602 n ℝ where
  toFun := w729349
  map_add' x x' := by ext i; simp [w729349]
  map_smul' a x := by ext i; simp [w729349, Rat.smul_def]

theorem w798332 (x : w295602 n ℚ) : w243004 n x = w729349 x := rfl

theorem w413598 (x : w295602 n ℚ) : w729349 x = algebraMap ℚ ℝ ∘ x := by
  funext i
  simp [w729349]

theorem w687278 (s : Set (w295602 n ℚ)) : w398963 (Submodule.span ℚ s) = Submodule.span ℝ (w729349 '' s) := by
  unfold w398963
  have h1 : (w729349 '' (Submodule.span ℚ s : Set (w295602 n ℚ))) = ((Submodule.span ℚ (w243004 n '' s) : Submodule ℚ (w295602 n ℝ)) : Set (w295602 n ℝ)) := by
    rw [← Submodule.map_span]
    rfl
  rw [h1, Submodule.span_span_of_tower]
  try rfl

theorem w196423 (W : w508236 n) : Module.finrank ℝ (w398963 W) = Module.finrank ℚ W := by
  let b := Module.finBasis ℚ W
  let v : Fin (Module.finrank ℚ W) → w295602 n ℚ := fun i => (b i : w295602 n ℚ)
  have w573381 : LinearIndependent ℚ v := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hv' : LinearIndependent ℝ (fun i => algebraMap ℚ ℝ ∘ v i) := linearIndependent_algebraMap_comp_iff.mpr w573381
  have hW : Submodule.span ℚ (Set.range v) = W := by
    have : Set.range v = W.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hr : w398963 W = Submodule.span ℝ (Set.range fun i => algebraMap ℚ ℝ ∘ v i) := by
    conv_lhs => rw [← hW]
    rw [w687278, ← Set.range_comp]
    congr 1
  rw [hr, finrank_span_eq_card hv', Fintype.card_fin]

theorem w551674 {A B : w508236 n} (h : A ≤ B) : w398963 A ≤ w398963 B :=
  Submodule.span_mono (Set.image_mono h)

theorem w338539 (A B : w508236 n) : w398963 (A ⊔ B) = w398963 A ⊔ w398963 B := by
  refine le_antisymm ?_ (sup_le (w551674 le_sup_left) (w551674 le_sup_right))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [← w798332, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)

theorem w323644 (A B : w508236 n) : w398963 (A ⊓ B) = w398963 A ⊓ w398963 B := by
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (w551674 inf_le_left) (w551674 inf_le_right)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (w398963 A) (w398963 B)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [← w338539, w196423, w196423, w196423] at h1
  rw [w196423]
  omega

theorem w980185 : w398963 (⊤ : w508236 n) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [w196423, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]
end

theorem w594574 (D : w063846) (y : w295602 D.n ℝ) : D.Sub (D.v804134 y) ∧ y ∈ w398963 (D.v804134 y) := by
  let S : Set (w508236 D.n) := {U | D.Sub U ∧ y ∈ w398963 U}
  have top : (⊤ : w508236 D.n) ∈ S := ⟨fun _ _ _ _ => Submodule.mem_top, by rw [w980185]; exact Submodule.mem_top⟩
  obtain ⟨U₀, h0, w159613⟩ := (wellFounded_lt (α := w508236 D.n)).has_min S ⟨⊤, top⟩
  have key : ∀ U ∈ S, U₀ ≤ U := by
    intro U hU
    have hi : U₀ ⊓ U ∈ S := ⟨fun x hx x' hx' => ⟨h0.1 x hx.1 x' hx'.1, hU.1 x hx.2 x' hx'.2⟩,
      by rw [w323644]; exact ⟨h0.2, hU.2⟩⟩
    have : ¬ U₀ ⊓ U < U₀ := w159613 _ hi
    have e : U₀ ⊓ U = U₀ := by
      by_contra w713276
      exact this (lt_of_le_of_ne inf_le_left w713276)
    rw [← e]
    exact inf_le_right
  have hm : D.v804134 y = U₀ := le_antisymm (sInf_le h0) (le_sInf key)
  rw [hm]
  exact h0

section
variable {n : ℕ} (L : w148367 n) (R : Type) [CommRing R]

theorem w173504 (x x' : w295602 n R) : ad L R x *ᵥ x' = -(ad L R x' *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, w267255, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]
  push_cast
  ring
end

theorem w131112 {n : ℕ} (L : w148367 n) (x x' : w295602 n ℚ) :
    ad L ℂ (v337716 (w729349 x)) *ᵥ v337716 (w729349 x') = v337716 (w729349 (ad L ℚ x *ᵥ x')) := by
  ext k
  simp only [v337716, w729349, Matrix.mulVec, dotProduct, w267255]
  push_cast
  rfl

theorem w038744 {n : ℕ} {x : w295602 n ℚ} (h : v337716 (w729349 x) = 0) : x = 0 := by
  ext i
  have := congrFun h i
  simpa [v337716, w729349] using this

theorem w259865 {D : w063846} {U : w508236 D.n} {z : w295602 D.n ℚ} : z ∈ D.w481399 U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  unfold w063846.w481399
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem w857886 (D : w063846) (U : w508236 D.n) (e b : w295602 D.n ℚ) (he : e ∈ D.w481399 U) (hb : b ∈ D.w107538 U) :
    e ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0 := by
  unfold w063846.w107538 at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    rw [w038094, w173504, w259865.mp he x hx, neg_zero]
    simp
  | zero => simp
  | add u v _ _ hu w573381 => rw [w041305, hu, w573381, add_zero]
  | smul a u _ hu => rw [Matrix.mulVec_smul, dotProduct_smul, hu, smul_zero]

theorem w550722 (D : w063846) (U : w508236 D.n) (hU : w322339 D.L (v015092 U)) : U ⊓ D.w481399 U = ⊥ := by
  have hz : ∀ a ∈ v015092 U, ∀ b ∈ v015092 (U ⊓ D.w481399 U), w059037 D.L ℂ a b = 0 := by
    intro a ha b hb
    unfold v015092 at hb
    induction hb using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨w, hw, rfl⟩ := hw
      unfold v015092 at ha
      induction ha using Submodule.span_induction with
      | mem v w573381 =>
        obtain ⟨v, w573381, rfl⟩ := w573381
        show ad D.L ℂ _ *ᵥ _ = 0
        rw [w131112, w259865.mp hw.2 v w573381]
        ext i
        simp [v337716, w729349]
      | zero => show ad D.L ℂ 0 *ᵥ _ = 0; simp [ad]
      | add u v _ _ hu w573381 =>
        show ad D.L ℂ (u + v) *ᵥ _ = 0
        rw [w823351, Matrix.add_mulVec]
        exact (congrArg₂ (· + ·) hu w573381).trans (add_zero 0)
      | smul a u _ hu =>
        show ad D.L ℂ (a • u) *ᵥ _ = 0
        rw [w002508, Matrix.smul_mulVec]
        exact (congrArg _ hu).trans (smul_zero a)
    | zero => show ad D.L ℂ a *ᵥ 0 = 0; simp
    | add u v _ _ hu w573381 =>
      show ad D.L ℂ a *ᵥ (u + v) = 0
      rw [Matrix.mulVec_add]
      exact (congrArg₂ (· + ·) hu w573381).trans (add_zero 0)
    | smul c u _ hu =>
      show ad D.L ℂ a *ᵥ (c • u) = 0
      rw [Matrix.mulVec_smul]
      exact (congrArg _ hu).trans (smul_zero c)
  have hle : v015092 (U ⊓ D.w481399 U) ≤ v015092 U := Submodule.span_mono (Set.image_mono inf_le_left)
  have hI := hU.2 (v015092 (U ⊓ D.w481399 U)) hle (fun a ha b hb => by rw [hz a ha b hb]; exact Submodule.zero_mem _)
    (fun a ha b hb => hz a (hle ha) b hb)
  rw [eq_bot_iff]
  intro w hw
  have : v337716 (w729349 w) ∈ v015092 (U ⊓ D.w481399 U) := Submodule.subset_span ⟨w, hw, rfl⟩
  rw [hI] at this
  exact (Submodule.mem_bot ℚ).mpr (w038744 ((Submodule.mem_bot ℂ).mp this))

theorem w595932 (D : w063846) (y : w295602 D.n ℝ) (𝔢 U : w508236 D.n) (hm' : D.v804134 y = w476996 y ⊔ (𝔢 ⊔ U)) (w787972 : D.Sub 𝔢)
    (hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0) : D.w107538 (D.v804134 y) ≤ 𝔢 ⊔ D.w107538 U := by
  have hW : 𝔢 ⊔ U ≤ D.v804134 y := by rw [hm']; exact le_sup_right
  have w100591 : ∀ z ∈ w476996 y, ∀ w ∈ D.v804134 y, ad D.L ℚ w *ᵥ z = 0 := fun z hz w hw =>
    w259865.mp (Submodule.mem_inf.mp (show z ∈ D.v804134 y ⊓ D.w481399 (D.v804134 y) from hz)).2 w hw
  have hB : ∀ w ∈ 𝔢 ⊔ U, ∀ w' ∈ 𝔢 ⊔ U, ad D.L ℚ w *ᵥ w' ∈ 𝔢 ⊔ D.w107538 U := by
    intro w hw w' hw'
    obtain ⟨e, he, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨e', w681963, u', hu', rfl⟩ := Submodule.mem_sup.mp hw'
    have h1 : ad D.L ℚ e *ᵥ u' = 0 := (hc e he u' hu').1
    have h2 : ad D.L ℚ u *ᵥ e' = 0 := (hc e' w681963 u hu).2
    rw [w823351, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, add_zero, zero_add]
    exact Submodule.add_mem_sup (w787972 e he e' w681963) (by unfold w063846.w107538; exact Submodule.subset_span ⟨u, hu, u', hu', rfl⟩)
  refine (Submodule.span_le.mpr ?_ : D.w107538 (D.v804134 y) ≤ _)
  rintro _ ⟨x, hx, x', hx', rfl⟩
  rw [hm'] at hx hx'
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z', hz', w', hw', rfl⟩ := Submodule.mem_sup.mp hx'
  have a1 : ad D.L ℚ z *ᵥ (z' + w') = 0 := by
    rw [w173504, w100591 z hz _ (by rw [hm']; exact Submodule.add_mem_sup hz' hw'), neg_zero]
  have a2 : ad D.L ℚ w *ᵥ z' = 0 := w100591 z' hz' w (hW hw)
  rw [w823351, Matrix.add_mulVec, a1, zero_add, Matrix.mulVec_add, a2, zero_add]
  exact hB w hw w' hw'

theorem w216951 (D : w063846) (y : w295602 D.n ℝ) (hy : y ∈ D.X) (hr : D.v804134 y = w476996 y ⊔ D.w107538 (D.v804134 y)) (𝔢 U : w508236 D.n)
    (hd : w070497 y U 𝔢) (hU : w322339 D.L (v015092 U)) (N N' N'' : ℕ) (h1 : D.v699124 (w476996 y) N) (h2 : D.v699124 𝔢 N')
    (h3 : D.v699124 U N'') : D.w632472 y (N * N' * N'') := by
  obtain ⟨hsub, hrs⟩ := w594574 D y
  obtain ⟨hex, htU, hsum, w362383, -⟩ := hd
  obtain ⟨⟨⟨-, w787972, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, w200469, -⟩, -⟩ := htU
  have hm' : D.v804134 y = w476996 y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have w100591 : ∀ z ∈ w476996 y, z ∈ D.w481399 (D.v804134 y) := fun z hz =>
    (Submodule.mem_inf.mp (show z ∈ D.v804134 y ⊓ D.w481399 (D.v804134 y) from hz)).2
  have he : 𝔢 ≤ D.w107538 (D.v804134 y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.w107538 (D.v804134 y) := by rw [← hsum]; exact le_sup_right
  have w802905 : ∀ a ∈ w476996 y, ∀ b ∈ 𝔢, a ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    w857886 D (D.v804134 y) a b (w100591 a ha) (he hb)
  have w538570 : ∀ a ∈ w476996 y, ∀ b ∈ U, a ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    w857886 D (D.v804134 y) a b (w100591 a ha) (hu hb)
  have hbot := w550722 D U hU
  have hdU : D.w107538 U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact w200469 x hx x' hx')
  have w179563 : ∀ a ∈ 𝔢, ∀ b ∈ U, a ⬝ᵥ w825663 D.L ℚ *ᵥ b = 0 := by
    intro a ha b hb
    have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨by rw [w173504, w259865.mp (w362383 ha) b hb, neg_zero], w259865.mp (w362383 ha) b hb⟩
    have hb1 : b ∈ 𝔢 ⊔ D.w107538 U := w595932 D y 𝔢 U hm' w787972 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by
      have := Submodule.sub_mem U hb (hdU hq)
      simpa using this
    have hp0 : p = 0 := by
      have : p ∈ U ⊓ D.w481399 U := Submodule.mem_inf.mpr ⟨hpU, w362383 hp⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℚ).mp this
    rw [hp0, zero_add]
    exact w857886 D U a q (w362383 ha) hq
  refine ⟨D.v804134 y, ⟨hy, hsub, hrs⟩, fun x hx x' hx' => hsub x hx x' hx', ?_⟩
  rw [show D.v804134 y = w476996 y ⊔ 𝔢 ⊔ U by rw [sup_assoc]; exact hm']
  exact w682609 D _ _ _ N N' N'' w802905 w538570 w179563 h1 h2 h3

def w575678 : Prop := ∀ D : w063846, ∀ y ∈ D.X, D.v804134 y = w476996 y ⊔ D.w107538 (D.v804134 y)
def w322175 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y ∈ D.X,
  v015092 (w476996 y) ≤ Submodule.span ℂ {z ∈ v015092 (w476996 y) | w873665 c (ad D.L ℂ z)}
def w526697 : Prop := ∀ D : w063846, ∀ y ∈ D.X, ∃ 𝔢 U, w070497 (D := D) y U 𝔢
def w977135 : Prop := ∀ D : w063846, ∀ y ∈ D.X, ∀ 𝔢 U, w070497 (D := D) y U 𝔢 → w322339 D.L (v015092 𝔢) ∧ w322339 D.L (v015092 U)

theorem w975766 : w575678 → w322175 → w526697 → w977135 → w240711 := by
  intro hr hz he hk D
  obtain ⟨c, hc⟩ := hz D
  exact ⟨c, fun y hy => ⟨he D y hy, hr D y hy, hc y hy, fun 𝔢 U hd => ⟨(hk D y hy 𝔢 U hd).1,
    (hk D y hy 𝔢 U hd).2, fun N N' N'' h1 h2 h3 =>
      w216951 D y hy (hr D y hy) 𝔢 U hd (hk D y hy 𝔢 U hd).2 N N' N'' h1 h2 h3⟩⟩⟩

section
variable {n : ℕ} (L : w148367 n)

theorem w452529 (u v : w295602 n ℚ) : w729349 u ⬝ᵥ w825663 L ℝ *ᵥ w729349 v = ((u ⬝ᵥ w825663 L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp only [w729349, w825663, dotProduct, Matrix.mulVec, Matrix.of_apply]
  push_cast
  rfl

theorem w183913 (x x' : w295602 n ℚ) : ad L ℝ (w729349 x) *ᵥ w729349 x' = w729349 (ad L ℚ x *ᵥ x') := by
  ext k
  simp only [w729349, Matrix.mulVec, dotProduct, w267255]
  push_cast
  rfl

theorem w142875 (V W : w508236 n) (T : Submodule ℝ (w295602 n ℝ)) (h : ∀ x ∈ V, ∀ x' ∈ W, w729349 (ad L ℚ x *ᵥ x') ∈ T) :
    ∀ a ∈ w398963 V, ∀ b ∈ w398963 W, ad L ℝ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold w398963 at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold w398963 at ha
    induction ha using Submodule.span_induction with
    | mem v w573381 =>
      obtain ⟨v, w573381, rfl⟩ := w573381
      rw [w183913]
      exact h v w573381 w hw
    | zero => rw [show ad L ℝ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu w573381 => rw [w823351, Matrix.add_mulVec]; exact T.add_mem hu w573381
    | smul c u _ hu => rw [w002508, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu w573381 => rw [Matrix.mulVec_add]; exact T.add_mem hu w573381
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem w594051 (y a b : w295602 n ℝ) : ad L ℝ y *ᵥ (ad L ℝ a *ᵥ b) =
    ad L ℝ a *ᵥ (ad L ℝ y *ᵥ b) + ad L ℝ (ad L ℝ y *ᵥ a) *ᵥ b := by
  rw [w446974, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel
end

theorem w573613 (D : w063846) (y : w295602 D.n ℝ) (hy : y ∈ D.X) (V : w508236 D.n)
    (hV : ∀ x ∈ w398963 V, ad D.L ℝ y *ᵥ x ∈ w398963 V) (u : w295602 D.n ℚ) (hu : u ∈ V)
    (h0 : ∀ v ∈ V, u ⬝ᵥ w825663 D.L ℚ *ᵥ v = 0) : u = 0 := by
  have hP : y ∈ w715738 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨-, hpd⟩ := hP
  have w745081 : ∀ w ∈ w398963 V, w729349 u ⬝ᵥ w825663 D.L ℝ *ᵥ w = 0 := by
    intro w hw
    unfold w398963 at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, w573381, rfl⟩ := hw
      rw [w452529, h0 v w573381, Rat.cast_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  have hcu : w729349 u ∈ w398963 V := Submodule.subset_span ⟨u, hu, rfl⟩
  have hw : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ w729349 u ∈ w398963 V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (w398963 V).add_mem hcu ((w398963 V).smul_mem _ (hV _ (hV _ hcu)))
  by_contra w713276
  have hx : w729349 u ≠ 0 := by
    intro h
    apply w713276
    ext i
    have := congrFun h i
    simpa [w729349] using this
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, star_trivial, w745081 _ hw, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem w489759 (D : w063846) (y : w295602 D.n ℝ) : ∀ x ∈ w398963 (D.v804134 y), ad D.L ℝ y *ᵥ x ∈ w398963 (D.v804134 y) := by
  obtain ⟨hsub, hrs⟩ := w594574 D y
  have w998494 : ∀ x ∈ D.v804134 y, ∀ x' ∈ D.v804134 y, w729349 (ad D.L ℚ x *ᵥ x') ∈ w398963 (D.v804134 y) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, hsub x hx x' hx', rfl⟩
  exact fun x hx => w142875 D.L _ _ (w398963 (D.v804134 y)) w998494 y hrs x hx

theorem w273721 (D : w063846) (y : w295602 D.n ℝ) : ∀ x ∈ w398963 (D.w107538 (D.v804134 y)), ad D.L ℝ y *ᵥ x ∈ w398963 (D.w107538 (D.v804134 y)) := by
  set M := D.v804134 y with w357003
  have w860516 := w489759 D y
  have w660054 : D.w107538 M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have hgd : ∀ x ∈ M, ∀ x' ∈ M, w729349 (ad D.L ℚ x *ᵥ x') ∈ w398963 (D.w107538 M) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, (by rw [w660054]; exact Submodule.subset_span ⟨x, hx, x', hx', rfl⟩), rfl⟩
  intro x hx
  rw [w660054, w687278] at hx
  rw [w660054, w687278]
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hw
    rw [← w183913, w594051]
    have hca : w729349 a ∈ w398963 M := Submodule.subset_span ⟨a, ha, rfl⟩
    have hcb : w729349 b ∈ w398963 M := Submodule.subset_span ⟨b, hb, rfl⟩
    have e := w687278 (n := D.n) {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'}
    rw [← w660054] at e
    rw [← e]
    exact (w398963 (D.w107538 M)).add_mem (w142875 D.L M M _ hgd _ hca _ (w860516 _ hcb))
      (w142875 D.L M M _ hgd _ (w860516 _ hca) _ hcb)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu w573381 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu w573381
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem w779339 (D : w063846) (y : w295602 D.n ℝ) : ∀ z ∈ w476996 y, z ∈ D.w481399 (D.v804134 y) := fun z hz =>
  (Submodule.mem_inf.mp (show z ∈ D.v804134 y ⊓ D.w481399 (D.v804134 y) from hz)).2

theorem w839675 (D : w063846) (y : w295602 D.n ℝ) (hy : y ∈ D.X) : w476996 y ⊓ D.w107538 (D.v804134 y) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
  exact (Submodule.mem_bot ℚ).mpr (w573613 D y hy _ (w273721 D y) u hu2
    fun v w573381 => w857886 D (D.v804134 y) u v (w779339 D y u hu1) w573381)

theorem w219379 : w575678 := by
  intro D y hy
  obtain ⟨hsub, hrs⟩ := w594574 D y
  have w860516 := w489759 D y
  have w775185 := w839675 D y hy
  set M := D.v804134 y with w357003
  have w660054 : D.w107538 M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have w944241 : D.w107538 M ≤ M := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have w926280 : w476996 y ≤ M := fun z hz => (Submodule.mem_inf.mp (show z ∈ D.v804134 y ⊓ D.w481399 (D.v804134 y) from hz)).1
  let B := Matrix.toBilin' (w825663 D.L ℚ)
  have hK : M ⊓ B.orthogonal (D.w107538 M) ≤ w476996 y := by
    intro u hu
    obtain ⟨w450696, huo⟩ := Submodule.mem_inf.mp hu
    have ho : ∀ v ∈ D.w107538 M, u ⬝ᵥ w825663 D.L ℚ *ᵥ v = 0 := by
      intro v w573381
      have : Matrix.toBilin' (w825663 D.L ℚ) v u = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp huo) v w573381
      rw [Matrix.toBilin'_apply'] at this
      rw [w541802]
      exact this
    refine Submodule.mem_inf.mpr ⟨w450696, w259865.mpr fun a ha => ?_⟩
    refine w573613 D y hy M w860516 _ (hsub a ha u w450696) fun b hb => ?_
    rw [w173504, neg_dotProduct, ← w038094, ho _ (by rw [w660054]; exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩), neg_zero]
  obtain ⟨O, hO⟩ : ∃ O, O = B.orthogonal (D.w107538 M) := ⟨_, rfl⟩
  have hK' : M ⊓ O ≤ w476996 y := by rw [hO]; exact hK
  have f1 := Submodule.finrank_sup_add_finrank_inf_eq (w476996 y) (D.w107538 M)
  rw [w775185, finrank_bot] at f1
  have f2 : Module.finrank ℚ ↥(M ⊔ O) + Module.finrank ℚ ↥(M ⊓ O) = Module.finrank ℚ ↥M + Module.finrank ℚ ↥O :=
    Submodule.finrank_sup_add_finrank_inf_eq M O
  have w207706 : D.n ≤ Module.finrank ℚ (D.w107538 M) + Module.finrank ℚ O := by
    rw [hO]
    have f := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) (D.w107538 M)
    rw [Module.finrank_fin_fun] at f
    exact le_of_le_of_eq (Nat.le_add_right _ _) f.symm
  have w816711 : Module.finrank ℚ ↥(M ⊔ O) ≤ D.n := le_of_le_of_eq (Submodule.finrank_le (M ⊔ O)) (Module.finrank_fin_fun ℚ)
  have w337210 : Module.finrank ℚ ↥(M ⊓ O) ≤ Module.finrank ℚ ↥(w476996 y) := Submodule.finrank_mono hK'
  have hle : w476996 y ⊔ D.w107538 M ≤ M := sup_le w926280 w944241
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

theorem w739161 {n : ℕ} (L : w148367 n) (V W : w508236 n) (T : Submodule ℂ (w295602 n ℂ))
    (h : ∀ x ∈ V, ∀ x' ∈ W, v337716 (w729349 (ad L ℚ x *ᵥ x')) ∈ T) : ∀ a ∈ v015092 V, ∀ b ∈ v015092 W, ad L ℂ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold v015092 at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold v015092 at ha
    induction ha using Submodule.span_induction with
    | mem v w573381 =>
      obtain ⟨v, w573381, rfl⟩ := w573381
      rw [w131112]
      exact h v w573381 w hw
    | zero => rw [show ad L ℂ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu w573381 => rw [w823351, Matrix.add_mulVec]; exact T.add_mem hu w573381
    | smul c u _ hu => rw [w002508, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu w573381 => rw [Matrix.mulVec_add]; exact T.add_mem hu w573381
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem w537591 (D : w063846) (V : w508236 D.n) (hV : D.Sub V) : w581521.Lie.Sub D.L (v015092 V) := fun a ha b hb =>
  w739161 D.L V V (v015092 V) (fun x hx x' hx' => Submodule.subset_span ⟨_, hV x hx x' hx', rfl⟩) a ha b hb

def w938028 : Prop := ∀ D : w063846, ∀ y ∈ D.X, ∀ 𝔢 U, w070497 (D := D) y U 𝔢 →
  (∀ I ≤ v015092 𝔢, (∀ a ∈ v015092 𝔢, ∀ b ∈ I, w059037 D.L ℂ a b ∈ I) → (∀ a ∈ I, w697109 D.L a I) → I = ⊥) ∧
  (∀ I ≤ v015092 U, (∀ a ∈ v015092 U, ∀ b ∈ I, w059037 D.L ℂ a b ∈ I) → (∀ a ∈ I, w697109 D.L a I) → I = ⊥)

theorem w324460 (h : w938028) : w977135 := by
  intro D y hy 𝔢 U hd
  have h2 := h D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨⟨-, w787972, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, w200469, -⟩, -⟩ := htU
  exact ⟨⟨w537591 D 𝔢 w787972, h2.1⟩, ⟨w537591 D U w200469, h2.2⟩⟩

theorem w812456 (hz : w322175) (he : w526697) (hk : w938028) : w240711 :=
  w975766 w219379 hz he (w324460 hk)

theorem w627619 (D : w063846) (V : w508236 D.n) (y : w295602 D.n ℝ) (h : D.w496948 V y) : ∀ x ∈ w398963 V, ad D.L ℝ y *ᵥ x ∈ w398963 V := by
  intro x hx
  unfold w398963 at hx
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, w573381, rfl⟩ := hw
    exact h.2.2 v w573381
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu w573381 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu w573381
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem w137828 (D : w063846) (y : w295602 D.n ℝ) (hy : y ∈ D.X) (𝔢 U : w508236 D.n) (hd : w070497 y U 𝔢) :
    U ⊓ D.w481399 U = ⊥ ∧ 𝔢 ⊓ D.w481399 𝔢 = ⊥ ∧ U ≤ D.w107538 U ∧ 𝔢 ≤ D.w107538 𝔢 := by
  have hr := w219379 D y hy
  have w775185 := w839675 D y hy
  obtain ⟨hsub, -⟩ := w594574 D y
  obtain ⟨hex, htU, hsum, w362383, -⟩ := hd
  obtain ⟨⟨⟨-, w787972, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, w200469, -⟩, -⟩ := htU
  have hm' : D.v804134 y = w476996 y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have w944241 : D.w107538 (D.v804134 y) ≤ D.v804134 y :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have he : 𝔢 ≤ D.w107538 (D.v804134 y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.w107538 (D.v804134 y) := by rw [← hsum]; exact le_sup_right
  have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
    ⟨by rw [w173504, w259865.mp (w362383 ha) b hb, neg_zero], w259865.mp (w362383 ha) b hb⟩
  have key : ∀ c ∈ D.w107538 (D.v804134 y), (∀ a ∈ 𝔢, ad D.L ℚ a *ᵥ c = 0) → (∀ b ∈ U, ad D.L ℚ b *ᵥ c = 0) → c = 0 := by
    intro c hcd h1 h2
    have hcz : c ∈ w476996 y := by
      refine Submodule.mem_inf.mpr ⟨w944241 hcd, w259865.mpr fun x hx => ?_⟩
      rw [hm'] at hx
      obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨e, w681963, u, hu', rfl⟩ := Submodule.mem_sup.mp hw
      have a0 : ad D.L ℚ z *ᵥ c = 0 := by
        rw [w173504, w259865.mp (w779339 D y z hz) c (w944241 hcd), neg_zero]
      rw [w823351, w823351, Matrix.add_mulVec, Matrix.add_mulVec, a0, h1 e w681963, h2 u hu', add_zero, add_zero]
    have : c ∈ w476996 y ⊓ D.w107538 (D.v804134 y) := Submodule.mem_inf.mpr ⟨hcz, hcd⟩
    rw [w775185] at this
    exact (Submodule.mem_bot ℚ).mp this
  have w441057 : U ⊓ D.w481399 U = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, w009678⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (hu hc1) (fun a ha => (hc a ha c hc1).1) (fun b hb => w259865.mp w009678 b hb))
  have w879939 : 𝔢 ⊓ D.w481399 𝔢 = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, w009678⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (he hc1) (fun a ha => w259865.mp w009678 a ha) (fun b hb => (hc c hc1 b hb).2))
  have hdU : D.w107538 U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact w200469 x hx x' hx')
  have w177687 : D.w107538 𝔢 ≤ 𝔢 := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact w787972 x hx x' hx')
  refine ⟨w441057, w879939, fun b hb => ?_, fun b hb => ?_⟩
  · have hb1 : b ∈ 𝔢 ⊔ D.w107538 U := w595932 D y 𝔢 U hm' w787972 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by simpa using Submodule.sub_mem U hb (hdU hq)
    have : p ∈ U ⊓ D.w481399 U := Submodule.mem_inf.mpr ⟨hpU, w362383 hp⟩
    rw [w441057] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq
  · have w304552 : D.v804134 y = w476996 y ⊔ (U ⊔ 𝔢) := by rw [sup_comm U 𝔢]; exact hm'
    have w009678 : ∀ a ∈ U, ∀ b ∈ 𝔢, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨(hc b hb a ha).2, (hc b hb a ha).1⟩
    have hb1 : b ∈ U ⊔ D.w107538 𝔢 := w595932 D y U 𝔢 w304552 w200469 w009678 (he hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have w772245 : p ∈ 𝔢 := by simpa using Submodule.sub_mem 𝔢 hb (w177687 hq)
    have : p ∈ 𝔢 ⊓ D.w481399 𝔢 := Submodule.mem_inf.mpr ⟨w772245, w259865.mpr fun a ha => (hc a ha p hp).1⟩
    rw [w879939] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq

def w705533 : Prop := ∀ D : w063846, ∀ y ∈ D.X, ∀ V : w508236 D.n, D.Sub V → (∀ x ∈ w398963 V, ad D.L ℝ y *ᵥ x ∈ w398963 V) →
  V ≤ D.w107538 V → V ⊓ D.w481399 V = ⊥ → ∀ I ≤ v015092 V, (∀ a ∈ v015092 V, ∀ b ∈ I, w059037 D.L ℂ a b ∈ I) → (∀ a ∈ I, w697109 D.L a I) → I = ⊥

theorem w311740 (h : w705533) : w938028 := by
  intro D y hy 𝔢 U hd
  obtain ⟨w441057, w879939, w821791, pE⟩ := w137828 D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨w425667, -⟩, -⟩ := hex
  obtain ⟨w446949, -⟩ := htU
  exact ⟨h D y hy 𝔢 w425667.2.1 (w627619 D 𝔢 y w425667) pE w879939, h D y hy U w446949.2.1 (w627619 D U y w446949) w821791 w441057⟩

theorem w077640 (hz : w322175) (he : w526697) (hs : w705533) : w240711 := w812456 hz he (w311740 hs)

end w581521.w260135
