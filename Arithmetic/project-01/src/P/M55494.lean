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

lemma w555572 {w : Y → w654877} (h : ∀ y, w988864 lo hi (w y)) (r : Y → X) (x : X) : w988864 lo hi (w616839 w r x) :=
  w988864.v078602 fun y _ => (w849728.v777704 _).f670928.mul (h y)

variable [Fintype X]
lemma w491179 (w : Y → w654877) (r : Y → X) (G : X → w654877) : ∑ x, w616839 w r x * G x = ∑ y, w y * G (r y) := by
  simp only [w616839, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => w967944 (r y) fun x => w y * G x

lemma w475548 (w : Y → w654877) (r : Y → X) : ∑ x, w225675 D (w616839 w r x) ≤ ∑ y, w225675 D (w y) := by
  refine (sum_le_sum fun x _ => w645316 _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [Fintype.sum_eq_single (r y) fun x hx => by rw [w689352 hx, zero_mul, w986523], w147641 rfl, one_mul]
end

lemma w247386 {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → w654877} {M : A → B → w654877}
    (hL : ∑ a, w225675 D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, w225675 D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, w225675 D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, w225675 D (L a * M a b) ≤ ∑ a, w225675 D (L a) * 2 ^ m := by
        refine sum_le_sum fun a _ => (sum_le_sum fun b _ => w162205).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hM a) (w603083 _ _)
    _ ≤ 2 ^ (c + m) := by
        rw [← sum_mul, pow_add]
        exact mul_le_mul_of_nonneg_right hL (by positivity)

lemma w243307 {A : Type} [Fintype A] {g m : ℕ} {f : A → w654877} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, w225675 D (f a) ≤ 2 ^ m) : ∑ a, w225675 D (f a) ≤ 2 ^ (g + m) := by
  refine (sum_le_card_nsmul _ _ _ fun a _ => hf a).trans ?_
  rw [card_univ, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)

lemma w186693 {a b : w654877} {c m : ℕ} (ha : w225675 D a ≤ 2 ^ c) (hb : w225675 D b ≤ 2 ^ m) :
    w225675 D (a * b) ≤ 2 ^ (c + m) :=
  w162205.trans (pow_add (2 : ℝ) c m ▸ mul_le_mul ha hb (w603083 _ _) (by positivity))

lemma w307505 {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → w654877}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, w225675 D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, w225675 D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  calc _ = ∏ q, ∑ a, ∑ b, w225675 D (M q a b) := by simp only [Fintype.sum_prod_type, ← w763400]
    _ ≤ ∏ _ : Q, 2 ^ m :=
        prod_le_prod₀ (fun q _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => w603083 _ _) fun q _ => hM q
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma w836497 (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

lemma w106939 (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun q => (q.1.2.1.2, q.1.2.2.2, (q.1.1, q.1.2.1.1, q.1.2.2.1), q.2),
      fun p => ((p.2.2.1.1, (p.2.2.1.2.1, p.1), (p.2.2.1.2.2, p.2.1)), p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl
end

namespace w459961
variable {X Y Y' J : Type} {n : ℝ}
lemma v479103 {T : X → Y → w654877} (h : w459961 n T) : 0 ≤ n :=
  let ⟨_, _, _, _, e, _⟩ := h; (Nat.cast_nonneg _).trans e

lemma v541608 [Fintype Y'] {T : X → Y × Y' → w654877} (h : w459961 n T) : w459961 n fun x y => ∑ b, T x (y, b) :=
  (w459961.v078602 (X' := Unit) (h.comp Prod.fst id)).congr fun x y => by simp

lemma v229617 {T : X → Y → w654877} (h : w459961 n T) (f : Y → w654877) : w459961 n fun x y => T x y * f y :=
  (h.mul (w459961.right f)).mono (mul_one n).le

lemma index [Fintype J] (A : J → X → w654877) (B : Y → w654877) (j : Y → J) : w459961 (card J) fun x y => A (j y) x * B y :=
  ⟨J, inferInstance, A, fun m y => v777704 (m = j y) * B y, le_rfl, fun x y => by
    simp only [mul_left_comm (A _ x)]
    exact (w967944 (j y) fun m => A m x * B y).symm⟩
end w459961

lemma w482741 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine Submodule.finrank_mono ?_
  rw [Matrix.mulVecLin_add]
  exact LinearMap.range_add_le _ _

lemma Frame.Flat.w599225 {w196953 : Frame} {i i' j h : ℕ} (hF : w196953.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ w196953.H (j - 1) ≤ h ∧ h ≤ w196953.H j :=
  ⟨hF.1.trans e, (hF.v121055 e e'.le le_rfl).2.1, (hF.2.2 j e e').ge⟩

lemma w343129 {w196953 : Frame} {i k h : ℕ} {w : w654877} (hF : w196953.Flat i (i + k) h) (he : w988864 0 i w) :
    w403448 w196953.H (i + k) w = w403448 w196953.H i w := by
  have all j (hj : j ≤ k) : w403448 w196953.H (i + j) w = w403448 w196953.H i w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := hF.w599225 (j := i + j) (by omega) (by omega)
      rw [← ih (by omega)]
      exact w580725 h1 (he.mono le_rfl (Nat.le_add_right ..)) (h2.trans h3)
  exact all k le_rfl

end
end w357961.v810778
