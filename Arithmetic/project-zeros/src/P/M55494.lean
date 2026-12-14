module
public import P.M02841

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def w616839 (w : Y → w654877) (r : Y → X) (x : X) : w654877 := ∑ y, v777704 (x = r y) * w y

lemma w555572 {w : Y → w654877} (h : ∀ y, w988864 lo hi (w y)) (r : Y → X) (x : X) : w988864 lo hi (w616839 w r x) := by
  exact w988864.v078602 fun y _ => (w849728.v777704 _).f670928.mul (h y)

variable [Fintype X]
lemma w491179 (w : Y → w654877) (r : Y → X) (G : X → w654877) : ∑ x, w616839 w r x * G x = ∑ y, w y * G (r y) := by
  simp only [w616839, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mul_assoc]
  exact w967944 (r y) fun x => w y * G x

lemma w475548 (w : Y → w654877) (r : Y → X) : ∑ x, w225675 D (w616839 w r x) ≤ ∑ y, w225675 D (w y) := by
  refine (Finset.sum_le_sum fun x _ => w645316 _ _).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (r y) (fun x _ hx => by rw [w689352 hx, zero_mul, w986523]) (by simp),
    w147641 rfl, one_mul]
end

lemma w247386 {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → w654877} {M : A → B → w654877}
    (hL : ∑ a, w225675 D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, w225675 D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, w225675 D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, w225675 D (L a * M a b) ≤ ∑ a, w225675 D (L a) * ∑ b, w225675 D (M a b) := by
        simp_rw [Finset.mul_sum]; gcongr; exact w162205
    _ ≤ ∑ a, w225675 D (L a) * 2 ^ m := by gcongr with a; exacts [w603083 _ _, hM a]
    _ = (∑ a, w225675 D (L a)) * 2 ^ m := by rw [Finset.sum_mul]
    _ ≤ 2 ^ c * 2 ^ m := by gcongr
    _ = 2 ^ (c + m) := (pow_add _ _ _).symm

lemma w243307 {A : Type} [Fintype A] {g m : ℕ} {f : A → w654877} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, w225675 D (f a) ≤ 2 ^ m) : ∑ a, w225675 D (f a) ≤ 2 ^ (g + m) := by
  calc ∑ a, w225675 D (f a) ≤ ∑ _a : A, (2 : ℝ) ^ m := Finset.sum_le_sum fun a _ => hf a
    _ = card A * 2 ^ m := by simp
    _ ≤ 2 ^ g * 2 ^ m := by gcongr; exact_mod_cast hA
    _ = 2 ^ (g + m) := (pow_add _ _ _).symm

lemma w186693 {a b : w654877} {c m : ℕ} (ha : w225675 D a ≤ 2 ^ c) (hb : w225675 D b ≤ 2 ^ m) :
    w225675 D (a * b) ≤ 2 ^ (c + m) := by
  exact w162205.trans (by rw [pow_add]; exact mul_le_mul ha hb (w603083 _ _) (by positivity))

lemma w307505 {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → w654877}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, w225675 D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, w225675 D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  rw [Fintype.sum_prod_type]
  have e1 (a : Q → A) : ∑ b : Q → B, ∏ q, w225675 D (M q (a q) (b q)) = ∏ q, ∑ b, w225675 D (M q (a q) b) :=
    (Fintype.prod_sum fun q b => w225675 D (M q (a q) b)).symm
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← Fintype.prod_sum fun q a => ∑ b, w225675 D (M q a b)]
  calc ∏ q, ∑ a, ∑ b, w225675 D (M q a b) ≤ ∏ _q : Q, (2 : ℝ) ^ m :=
        Finset.prod_le_prod₀ (fun q _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => w603083 _ _)
          fun q _ => hM q
    _ = 2 ^ (m * card Q) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    _ ≤ 2 ^ (n * m) := pow_le_pow_right₀ one_le_two (by rw [mul_comm]; exact Nat.mul_le_mul_right m hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma w836497 (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma w106939 (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => ((x.1.2.1.2, x.1.2.2.2), ((x.1.1, x.1.2.1.1, x.1.2.2.1), x.2))
      invFun := fun y => ((y.2.1.1, (y.2.1.2.1, y.1.1), (y.2.1.2.2, y.1.2)), y.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl
end

namespace w459961
variable {X Y Y' J : Type} {n : ℝ}
lemma v479103 {T : X → Y → w654877} (h : w459961 n T) : 0 ≤ n := by
  obtain ⟨M, _, A, B, hc, -⟩ := h
  exact (Nat.cast_nonneg _).trans hc

lemma v541608 [Fintype Y'] {T : X → Y × Y' → w654877} (h : w459961 n T) : w459961 n fun x y => ∑ b, T x (y, b) := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  refine ⟨M, inferInstance, A, fun m y => ∑ b, B m (y, b), hc, fun x y => ?_⟩
  simp only [hT, Finset.mul_sum]
  exact Finset.sum_comm

lemma v229617 {T : X → Y → w654877} (h : w459961 n T) (f : Y → w654877) : w459961 n fun x y => T x y * f y := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  exact ⟨M, inferInstance, A, fun m y => B m y * f y, hc, fun x y => by simp only [hT, Finset.sum_mul, mul_assoc]⟩

lemma index [Fintype J] (A : J → X → w654877) (B : Y → w654877) (j : Y → J) : w459961 (card J) fun x y => A (j y) x * B y := by
  refine ⟨J, inferInstance, A, fun m y => v777704 (m = j y) * B y, le_rfl, fun x y => ?_⟩
  exact (w967944 (j y) fun m => A m x * B y).symm.trans (Finset.sum_congr rfl fun m _ => by ring)
end w459961

lemma w482741 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Frame.Flat.w599225 {w196953 : Frame} {i i' j h : ℕ} (hF : w196953.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ w196953.H (j - 1) ≤ h ∧ h ≤ w196953.H j := by
  obtain ⟨h1, h2, h3⟩ := hF.v121055 e e'.le le_rfl
  exact ⟨h1, h2, (h3 j le_rfl e').ge⟩

lemma w343129 {w196953 : Frame} {i k h : ℕ} {w : w654877} (hF : w196953.Flat i (i + k) h) (he : w988864 0 i w) :
    w403448 w196953.H (i + k) w = w403448 w196953.H i w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := hF.w599225 (j := i + k) (by omega) (by omega)
    rw [← add_assoc, w580725 h1 (he.mono le_rfl (by omega)) (h2.trans h3),
      ih (hF.v121055 le_rfl (by omega) (by omega))]

end
end w357961.v810778
