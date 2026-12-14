module

public import P.M50631
import P.M83253
import P.M48715

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical w152346
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def w528058 {U : Type} [Fintype U] (σ : ℕ) (st : U → w599270) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem w058424 {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : w049791) (ℓ : Y → ℚ) (I : Y → U → Prop)
    (g : Y → U → w599270 → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (w937357 : ∀ y, w160857 (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = v777704 (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      w160857 (-p.b) (g y u (some false)) ∧ w160857 p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.w077896 h (card U) σ) :
    w217070 (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, v777704 (I y u))
      (∑ y, ℓ y * ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u)) := by
  set w274757 : Y → ℚ := fun y => ∑ st : U → w599270, v777704 (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set w053989 : Y → ℚ := fun y => ∑ st : U → w599270,
    v777704 (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, (∏ u, v777704 (I y u) : ℚ) =
      ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u) + w274757 y + w053989 y := fun y => by
    simp only [w274757, w053989, ← sum_add_distrib, ← add_mul, ← fun u => (hg y u).1, ← w763400]
    refine sum_congr rfl fun st _ => ?_
    rw [w528058, ← w798971 fun b => #{u | st u = some b}, one_mul]
  have hE : ∀ y, |w274757 y| ≤ 1 / 2 ^ h := fun y => by
    refine (w887071 (g y) (fun u => ?_) fun u => (hg y u).2.1).trans ?_
    · rw [(hg y u).1]
      by_cases hI : I y u <;> simp [hI]
    · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
      exact pow_le_pow_right₀ one_le_two hp.1
  have w512847 : ∀ y, w160857 h (w053989 y) := fun y => w156430 fun st _ => by
    by_cases hst : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
    · rw [w147641 hst, one_mul]
      refine w747128 (w167103 (g y) (fun u => (hg y u).1 ▸ w164641 _) (fun u => (hg y u).2.2.1)
        (fun u => (hg y u).2.2.2) st hst.2) ?_
      have : (h : ℤ) + p.b * card U ≤ p.ζ * σ := by exact_mod_cast hp.2
      linarith
    · rw [w689352 hst, zero_mul]
      exact w760507
  obtain ⟨z, hz⟩ : w160857 0 (∑ y, ℓ y * w053989 y) :=
    w156430 fun y _ => w747128 (w536505 (w937357 y) (w512847 y)) (by omega)
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  simp only [hsplit, mul_add, sum_add_distrib, hz]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  calc |∑ y, ℓ y * w274757 y| ≤ ∑ y, |ℓ y| * (1 / 2 ^ h) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE y) (abs_nonneg _))
    _ ≤ 2 ^ c * (1 / 2 ^ h) := by rw [← sum_mul]; gcongr
    _ ≤ 1 / 2 ^ s := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
        exact pow_le_pow_right₀ one_le_two hc

private lemma w218547 {U : Type} [Fintype U] {m u σ : ℕ} (g : U → w599270 → w654877) (hg : ∀ v t, w225675 D (g v t) ≤ 2 ^ m)
    (hU : card U ≤ u) : w225675 D (∑ st : U → w599270, v777704 (w528058 σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) :=
  calc _ ≤ ∑ st : U → w599270, ∏ v, w225675 D (g v (st v)) :=
        (w645316 _ _).trans (sum_le_sum fun st _ => w162205.trans
          ((mul_le_of_le_one_left (w603083 _ _) (w345654 _)).trans (w493967 _ _)))
    _ = ∏ v, ∑ t, w225675 D (g v t) := w763400 fun v t => w225675 D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := by
        refine prod_le_prod₀ (fun v _ => sum_nonneg fun t _ => w603083 _ _) fun v _ => ?_
        rw [w010025, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos : (0 : ℝ) < 2) m]
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem w736997 {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : w049791} (L : Y → w654877) (I : Y → U → Prop)
    (g : Y → U → w599270 → w654877) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i) (hL : ∀ y, w988864 0 i (L y))
    (hn : ∑ y, w225675 D (L y) ≤ 2 ^ c) (hg : ∀ y u, w279396 D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.w077896 h u σ) :
    w217070 (2 / 2 ^ s) (w403448 H i (∑ y, L y * ∏ u, v777704 (I y u)))
      (w403448 H (i + 1) (∑ y, L y * ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u))) := by
  have w847363 : ∀ b : Y → w654877, (∀ y, w988864 i (i + 1) (b y)) →
      w403448 H i (∑ y, L y * b y) = ∑ y, w403448 H i (L y) * ev (b y) := fun b hb =>
    (w009241 _ _).trans (sum_congr rfl fun y _ => w395125 (w641916 le_rfl) (hb y))
  have hep : ∀ y, w988864 i (i + 1) (∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u)) := fun y =>
    w988864.v078602 fun st _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun v _ => (hg y v).f670928 _)
  have w000881 : ∀ y, ev (∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u)) =
      ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, ev (g y u (st u)) := fun y =>
    (w009241 _ _).trans (sum_congr rfl fun st _ => by rw [← ev, w254328, w154589, w336985])
  have hℓ : ∑ y, |w403448 H i (L y)| ≤ 2 ^ c := by
    have : ∑ y, (|w403448 H i (L y)| : ℝ) ≤ 2 ^ c := (sum_le_sum fun y _ => w891565 hi (hL y)).trans hn
    exact_mod_cast this
  have hA := w058424 (s := s) p (fun y => w403448 H i (L y)) I (fun y v t => ev (g y v t)) hℓ
    (fun y => w747128 (w154747 hi (hL y)) (neg_le_neg (Int.ofNat_le.2 h0)))
    (fun y v => ⟨(hg y v).sum, (hg y v).small, (hg y v).pole, (hg y v).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hT : w217070 (1 / 2 ^ s) (w403448 H i (∑ y, L y * ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u)))
      (w403448 H (i + 1) (∑ y, L y * ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g y u (st u))) := by
    refine trunc (D := D) (c := c + u * (p.m + 2))
      (w988864.v078602 fun y _ => ((hL y).mono le_rfl i.le_succ).mul ((hep y).mono i.zero_le le_rfl)) ?_ (hc.trans h1)
    calc _ ≤ ∑ y, w225675 D (L y) * 2 ^ (u * (p.m + 2)) :=
          (w645316 _ _).trans (sum_le_sum fun y _ => w162205.trans (mul_le_mul_of_nonneg_left
            (w218547 (g y) (fun v => (hg y v).norm) hU) (w603083 _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  rw [w847363 _ hep] at hT
  rw [w847363 _ fun y => (w849728.v227210 fun v => w849728.v777704 (I y v)).f670928]
  simp only [w000881] at hT
  simp only [w336985, w154589]
  exact (hA.trans hT).mono (le_of_eq (by ring))

lemma w279396.v125779 (p : w049791) : w279396 D i p True fun s => v777704 (s = none) where
  f670928 _ := (w849728.v777704 _).f670928
  sum := by simp [w154589]
  small := by rw [w154589]; simp
  pole := ⟨0, by rw [w154589]; simp⟩
  div := ⟨0, by rw [w154589]; simp⟩
  norm _ := (w345654 _).trans (one_le_pow₀ one_le_two)

lemma w279396.mono {p p' : w049791} {I : Prop} {g : w599270 → w654877} (h : w279396 D i p I g) (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : w279396 D i p' I g where
  f670928 := h.f670928
  sum := h.sum
  small := h.small.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h1))
  pole := w747128 h.pole (by omega)
  div := w747128 h.div (by omega)
  norm s := (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)

theorem w493864 {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : w213904 → Prop) (T : X → Y → w654877)
    (hT : w459961 n T) (he : ∀ x y, w988864 0 i (T x y)) (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, v725453 e ≤ d) :
    ((Matrix.of fun x y => w310899 P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := hT
  have h := w703483 (i := i) (d := d) P T A B hT fun x y e h => ⟨fun j hj => (he x y e h j hj).2, hd x y e h⟩
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := Nat.cast_le.2 h
    _ ≤ _ := by push_cast; gcongr

theorem w522606 {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, w217070 (1 / (16 * card X)) (v777704 (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := w056803 A hA hc

namespace w459961
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → w654877}
lemma mono (h : w459961 n T) (e : n ≤ n') : w459961 n' T := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, A, B, hM.trans e, hT⟩
lemma congr (h : w459961 n T) (e : ∀ x y, T' x y = T x y) : w459961 n T' := by
  rwa [show T' = T from funext₂ e]
lemma comp (h : w459961 n T) (f : X' → X) (g : Y' → Y) : w459961 n fun x y => T (f x) (g y) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, fun m x => A m (f x), fun m y => B m (g y), hM, fun x y => hT _ _⟩
lemma swap (h : w459961 n T) : w459961 n fun y x => T x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, B, A, hM, fun y x => (hT x y).trans (sum_congr rfl fun m _ => mul_comm _ _)⟩
lemma left (f : X → w654877) : w459961 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun x y => by simp⟩
lemma right (f : Y → w654877) : w459961 1 fun (_ : X) y => f y := (left f).swap
lemma triv [Fintype X] (T : X → Y → w654877) : w459961 (card X) T :=
  ⟨X, inferInstance, fun m x => v777704 (m = x), T, le_rfl, fun x y => (w967944 x fun m => T m y).symm⟩
lemma mul (h : w459961 n T) (h' : w459961 n' T') : w459961 (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  obtain ⟨M', iM', A', B', hM', hT'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hM hM' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
  · beta_reduce
    rw [hT, hT', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => mul_mul_mul_comm ..
lemma w982453 [Fintype J] {T : J → X → Y → w654877} (h : ∀ j, w459961 n (T j)) :
    w459961 (card J * n) fun x y => ∑ j, T j x y := by
  choose M iM A B hM hT using h
  refine ⟨Σ j, M j, inferInstance, fun m => A m.1 m.2, fun m => B m.1 m.2, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun j _ => hM j
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hT j x y
lemma v078602 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → w654877} (h : w459961 n T) :
    w459961 n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  refine ⟨M, iM, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), hM, fun x y => ?_⟩
  simp only [hT, sum_mul_sum]
  calc ∑ a, ∑ b, ∑ m, A m (x, a) * B m (y, b) = ∑ a, ∑ m, ∑ b, A m (x, a) * B m (y, b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm
end w459961

open W (F)
def v468098 {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → w654877) : Prop :=
  w459961 (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace v468098
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → w654877}
lemma mono (h : v468098 sd b T) (e : b ≤ b') : v468098 sd b' T :=
  w459961.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : v468098 sd b T) (e : ∀ x, T' x = T x) : v468098 sd b T' := by rwa [funext e]
lemma v665726 : v468098 sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, by simp; positivity, fun x y => by simp⟩
lemma v121055 {w020741 : Λ' → Bool} (h : v468098 sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, w020741 j = sd i → x j = y j) → g x i = g y i) : v468098 w020741 b fun x => T (g x) := by
  refine (w459961.comp h g g).congr fun x y => congrArg T (funext fun i => ?_)
  cases hi : sd i
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_false]
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_true]
lemma w876644 {w020741 : Λ' → Bool} (h : v468098 sd b T) (r : Λ → Λ') (e : ∀ i, w020741 (r i) = sd i) :
    v468098 w020741 b fun x => T fun i => x (r i) := h.v121055 _ fun i _ _ H => H _ (e i)
lemma v807956 (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : v468098 sd 0 T := by
  rw [v468098, Real.rpow_zero]
  cases p
  · exact (w459961.left T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_false]
  · exact (w459961.right T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_true]
lemma mul (h : v468098 sd b T) (h' : v468098 sd b' T') : v468098 sd (b + b') fun x => T x * T' x := by
  rw [v468098, Real.rpow_add two_pos]
  exact w459961.mul h h'
lemma v227210 [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → w654877} (h : ∀ j, v468098 sd (b j) (T j)) :
    v468098 sd (∑ j, b j) fun x => ∏ j, T j x := by
  induction (univ : Finset J) using Finset.induction_on with
  | empty => exact v807956 true fun _ _ _ => rfl
  | insert j s e i => simpa only [sum_insert e, prod_insert e] using (h j).mul i
lemma v078602 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → w654877} (p : Λ' → Bool) (h : v468098 (Sum.elim sd p) b T) :
    v468098 sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => p j = true) fun _ => F).symm
  have h' := w459961.v078602 (w459961.comp h (fun z : (Λ → F) × ({j // ¬ p j = true} → F) => Sum.elim z.1 (e (0, z.2)))
    fun z : (Λ → F) × ({j // p j = true} → F) => Sum.elim z.1 (e (z.2, 0)))
  refine h'.congr fun x y => ?_
  beta_reduce
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext ?_)
  rintro (j | j)
  · cases hj : sd j <;> simp [hj]
  · cases hj : p j <;> simp [hj, e]
lemma w386586 (i j : Λ) : v468098 sd (if sd i = sd j then 0 else 1) fun x => v777704 (x i = x j) := by
  split_ifs with hij
  · exact v807956 (sd i) fun x y e => by rw [e i rfl, e j hij.symm]
  · have h : w459961 (2 ^ (1 : ℝ)) fun a c : F => (v777704 (a = c) : w654877) := (w459961.triv _).mono (by simp)
    cases hi : sd i
    · have hj : sd j = true := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
    · have hj : sd j = false := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).swap.congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
lemma w982453 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → w654877} (h : ∀ j, v468098 sd b (T j)) :
    v468098 sd (b + n) fun x => ∑ j, T j x := by
  refine (w459961.w982453 h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
end v468098

end
end w357961.v810778
