import P.M12698
import P.M93495
import P.M09199

set_option autoImplicit false

noncomputable section
namespace w228282.w557246
open Matrix w810138 w228282.w205746 w228282.w205746.I
open w228282.w642562 (w870640 w958879 w851393 w022064 v019152)
open w230523 (v099498 w011396 w062698)
variable {g r : ℕ}

def v364617 {κ : Type} [Fintype κ] (k : w870640) (Z : κ → ℂ) (a b : ℕ) (x : ℂ) : Prop := x ∈ k ∧
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, w793557 ν t → ν x ≤ t ^ a * v558972 ν Z ^ b
section
variable {κ : Type} [Fintype κ] {k : w870640} {Z : κ → ℂ} {a a' b b' : ℕ} {x y : ℂ}
lemma v364617.mul (h : v364617 k Z a b x) (h' : v364617 k Z a' b' y) : v364617 k Z (a + a') (b + b') (x * y) :=
  ⟨mul_mem h.1 h'.1, fun Γ _ ν t p => by
    rw [map_mul, pow_add, pow_add, mul_mul_mul_comm]; exact mul_le_mul' (h.2 Γ ν t p) (h'.2 Γ ν t p)⟩
lemma v364617.v485831 {n : ℕ} (n0 : n ≠ 0) (hk : ex (1 / n) ∈ k) (e : x ^ n = 1) (h : v364617 k Z a b y) : v364617 k Z a b (x * y) := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨i, -, rfl⟩ := (w810138.w557246.w922891 n0).eq_pow_of_pow_eq_one e
  exact ⟨mul_mem (pow_mem hk i) h.1, fun Γ _ ν t p => by rw [map_mul, w645571 ν n0 e, one_mul]; exact h.2 Γ ν t p⟩
lemma v364617.up (h : v364617 k Z a b x) (le : a ≤ a') : v364617 k Z a' b x :=
  ⟨h.1, fun Γ _ ν t p => (h.2 Γ ν t p).trans (mul_le_mul' (pow_le_pow_right₀ p.1 le) le_rfl)⟩
lemma v364617.v078602 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, v364617 k Z a b (f i)) :
    v364617 k Z (a + s.card) b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨add_mem (h i).1 ih.1, fun Γ _ ν t p => (p.2 _ _).trans ?_⟩
    rw [← add_assoc, pow_succ', mul_assoc]
    exact mul_le_mul' le_rfl (max_le (((h i).up (Nat.le_add_right _ _)).2 Γ ν t p) (ih.2 Γ ν t p))
lemma v364617.v227210 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, v364617 k Z a b (f i)) :
    v364617 k Z (s.card * a) (s.card * b) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, add_one_mul, mul_comm (f i)]
    exact ih.mul (h i)
lemma w941240 (h1 : v998734) (w512847 : w851393 Z) {κ' : Type} [Fintype κ'] {x : κ' → ℂ} {s : ℂ} (s0 : s ≠ 0) (x0 : x ≠ 0)
    (h : ∀ i, v364617 k Z a b (s * x i)) : w816339 k x ∧ w958879 x ≤ b * w958879 Z + a := by
  refine ⟨fun i j => by rw [← mul_div_mul_left _ _ s0]; exact div_mem (h i).1 (h j).1, ?_⟩
  obtain ⟨i, -⟩ := Function.ne_iff.1 (w047995 w512847).1
  have : Nonempty κ := ⟨i⟩
  obtain ⟨w617143, w020316⟩ := (h1.2.1 κ Z w512847).2 b
  obtain ⟨a1, a2⟩ := (h1.1 κ' κ (s • x) (Z ^ b) a fun Γ _ ν t p => w539718 fun i => by
    rw [w625244]; exact (h i).2 Γ ν t p).2 w617143 (smul_ne_zero s0 x0)
  have := ((h1.2.1 κ' _ a1).1 s⁻¹ (inv_ne_zero s0)).2
  rw [inv_smul_smul₀ s0] at this
  rw [this, ← w020316]; exact a2
lemma w382528 (h0 : v019152) [FiniteDimensional ℚ k] {v : κ → ℂ} (v0 : v ≠ 0) (h : w816339 k v) : w851393 v ∧ w851393 (w022064 v) := by
  refine ⟨(h0.1 κ v).2.1.2 ⟨v0, fun i j => w580425.v784864 k (h i j)⟩, (h0.1 _ _).2.1.2 ⟨?_, fun i j =>
    w580425.v784864 k (div_mem (h i.1 i.2) (h j.1 j.2))⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  exact Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩
lemma w119054 (h0 : v019152) {v : κ → ℂ} (h : w851393 v) : 0 ≤ w958879 v := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b⟩ := (h0.1 κ v).1 t ht
  exact a ▸ b
lemma w391980 (h0 : v019152) (h1 : v998734) {v : κ → ℂ} (h : w851393 v) (h' : w851393 (w022064 v)) : w958879 (w022064 v) ≤ Fintype.card κ * w958879 v := by
  classical
  let s := Finset.univ.filter fun i => v i ≠ 0
  have := (w941240 (k := ⊤) (a := 0) (b := s.card) h1 h (s := ∏ i ∈ s, v i)
    (Finset.prod_ne_zero_iff.2 fun i hi => (Finset.mem_filter.1 hi).2) (w047995 h').1 fun p => ⟨trivial, fun Γ _ ν t _ => by
      by_cases c : v p.2 = 0
      · simp [w022064, c]
      have m : p.2 ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩
      rw [w022064, ← Finset.prod_erase_mul s v m, mul_assoc, mul_div_cancel₀ _ c, pow_zero, one_mul,
        ← Finset.card_erase_add_one m, pow_succ, map_mul, map_prod]
      exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun i _ => w393342 ν v i) (w393342 ν v _)⟩).2
  rw [Nat.cast_zero, add_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) (w119054 h0 h))
end

def w296653 (x y : w613553 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
lemma w558524 (x y z : w613553 g → ℝ) : w296653 (x + y) z = w296653 x z + w296653 y z := by simp [w296653, add_dotProduct]
lemma w244522 (x y z : w613553 g → ℝ) : w296653 x (y + z) = w296653 x y + w296653 x z := by simp [w296653, mulVec_add, dotProduct_add]
lemma w927824 (x y : w613553 g → ℝ) : w296653 y x = -w296653 x y := by
  rw [w296653, w296653, dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
lemma w289760 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
lemma w846634 (x y : w613553 g → ℝ) : w230523.v407895 (-J (Fin g) ℤ) x y = -w296653 x y := by
  rw [w230523.v407895, w296653, Matrix.map_neg _ Int.cast_neg, w289760, neg_mulVec, dotProduct_neg]
lemma v255247 (τ : w300491 g) (x y : w613553 g → ℝ) : v269580 τ x y = ex ((-w296653 x y / 2 : ℝ) : ℂ) * w645496.w309952 τ (x + y) := by
  rw [v269580]; push_cast; rfl
lemma w881130 (τ : w300491 g) (x y : w613553 g → ℝ) : w062698 (-J (Fin g) ℤ) x (w645496.w309952 τ) y = v269580 τ x y := by
  rw [v255247, w062698, w846634, add_comm]; rfl
lemma v116123 {x : ℂ} {N : ℕ} (a : ℤ) (e : x ^ N = 1) : (x ^ a) ^ N = 1 := by
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
lemma w577079 {N : ℕ} (w314287 : N ≠ 0) (a b : w613553 g → ℤ) : ex ((-w296653 (v099498 N a) (v099498 N b) / 2 : ℝ) : ℂ) ^ (2 * N ^ 2) = 1 := by
  have := w217820 (-J (Fin g) ℤ) N a b
  rw [w846634] at this
  change w230523.w221971 _ ^ _ = 1
  rw [this]
  exact v116123 _ (Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)).pow_eq_one
def w555943 (S : w300491 r) (m : Fin r → ℤ) : ℂ := (fun j => (m j : ℂ)) ⬝ᵥ S *ᵥ fun j => (m j : ℂ)
lemma w088459 (S S' : w300491 r) (m : Fin r → ℤ) : w555943 (S + S') m = w555943 S m + w555943 S' m := by
  rw [w555943, add_mulVec, dotProduct_add]; rfl
lemma w737881 (S : w599178 r ℝ) (m : Fin r → ℤ) : w555943 (v708981 S) m = ((w011396 m ⬝ᵥ S *ᵥ w011396 m : ℝ) : ℂ) := by
  simp [w555943, v708981, w011396, dotProduct, mulVec]
lemma w030973 (b v : w228282.w772616 g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ (bᵀ * J (Fin g) ℝ * v) *ᵥ m = w296653 (b *ᵥ m) (v *ᵥ m) := by
  rw [w296653, ← vecMul_transpose b m, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
lemma w322968 (b v : w228282.w772616 g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ ((2 : ℝ)⁻¹ • w601501 b v) *ᵥ m = -w296653 (b *ᵥ m) (v *ᵥ m) := by
  rw [smul_mulVec, dotProduct_smul, w601501, sub_mulVec, dotProduct_sub, w030973, w030973, w927824, smul_eq_mul]; ring
lemma w692129 (τ : w300491 g) (x : w613553 g → ℝ) (b v : w228282.w772616 g r ℝ) (s : w300491 r) (m : Fin r → ℤ) :
    v269580 τ x ((v + b) *ᵥ w011396 m) * ex (w555943 (s + v708981 ((2 : ℝ)⁻¹ • w601501 b v)) m / 2) =
      ex ((-w296653 x (b *ᵥ w011396 m) / 2 : ℝ) : ℂ) * (v269580 τ (x + b *ᵥ w011396 m) (v *ᵥ w011396 m) * ex (w555943 s m / 2)) := by
  rw [v255247, v255247, add_mulVec, w088459, w737881, w322968, w244522, w558524, add_comm (v *ᵥ w011396 m), ← add_assoc,
    mul_right_comm, ← w810138.w557246.w958366, mul_right_comm (ex _) (w645496.w309952 _ _), ← mul_assoc, ← w810138.w557246.w958366, ← w810138.w557246.w958366]
  congr 2; push_cast; ring
lemma w360421 {κ : Type} [Fintype κ] {D : ℕ} (A : Matrix (w613553 g) κ ℤ) {B : Matrix (w613553 g) κ ℝ}
    (h : ∀ i j, B i j = A i j / D) (N : ℕ) (a : κ → ℤ) : B *ᵥ v099498 N a = v099498 (D * N) (A *ᵥ a) := by
  ext i
  simp only [mulVec, dotProduct, v099498, h, Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => div_mul_div_comm _ _ _ _
lemma w335960 {N N' : ℕ} (h : N ∣ N') (h0 : N' ≠ 0) (a : w613553 g → ℤ) : ∃ a', v099498 N a = v099498 N' a' := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q • a, by rw [mul_comm, w875652 (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))]⟩

def w516549 (g M : ℕ) : Prop := 0 < M ∧ ∀ r, (∀ T ∈ w982834 g r, co M T ≠ 0) ∧ ∃ c C : ℕ, ∀ (T : w300491 (g + r)) k, w580425.w313887 M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : w870640) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ w851393 Z ∧
      w958879 Z ≤ C + w958879 (w022064 (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, v364617 k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (w161593 T (v099498 N x) m / ϑ)
lemma w479701 (E : Ext) (h0 : v019152) (h1 : v998734) (w888237 : w502376) (w942729 : w580425.w077166) (dg : w362267) (g : ℕ) : w143928 (w516549 g) := by
  refine w580425.w583910 (w580425.w258983 (E.b.2.2.2.1 g) (w942729 g)) fun M M0 ⟨⟨c₁, 𝒯, G⟩, w942729⟩ => ⟨M0, fun r => ?_⟩
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ w982834 g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, he⟩ := w888237 g
  obtain ⟨c, hc⟩ := dg g r M M0
  obtain ⟨C, hC⟩ := exists_nat_ge (w958879 ![(1 : ℂ), 1 / 2])
  refine ⟨ne, e + c, C, fun T k w794211 N n 𝓜 w314287 hm => ?_⟩
  have := w794211.2.1
  have := w580425.w086941 k
  obtain ⟨c₀, n0⟩ := (off T w794211.1).2 none
  have one : w022064 (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T w794211.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, w614456, z, w573381⟩ := hc T k N 𝓜 w314287 fun σ f => w942729 r T k σ w794211 f
  have a2 : w851393 ![(1 : ℂ), 1 / 2] := (w382528 (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨w617143, w020316⟩ := h1.2.2 _ _ _ _ a2 (w382528 h0 (ne T w794211.1) w794211.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    w614456.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, w617143, by rw [w020316]; linarith,
    fun x m h => ⟨w573381 c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × w247873 g r M × w247873 g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (w393342 ν _ 0).trans (he r M G.w441847.2.1 M0 T w794211.1 c₀ n0 N n x m w314287 (hm m h) Γ ν t p)
  rw [w625244] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (w393342 ν _ (0, (none, c₀), (none, c₀)))) l))

end w228282.w557246
