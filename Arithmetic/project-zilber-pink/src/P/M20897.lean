import P.M03304
import P.M38827

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.w497977
open Matrix w581521.H w581521.N w581521.N.w334136
open w810138.w250134 (w497977)
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : w580425 A N)

def w560522 : List (Fin N) → A →ₗ[ℂ] ℂ
  | [] => R.ev.toLinearMap
  | a :: w => w560522 w ∘ₗ (R.d a : A →ₗ[ℂ] A)
theorem w197430 : ∀ w f, R.w324956 w f = w560522 R w f
  | [], _ => rfl
  | _ :: w, _ => w197430 w _
theorem w871760 (a : Fin N) (w : List (Fin N)) (f g : A) :
    R.w324956 (a :: w) (f * g) = R.w324956 w (f * R.d a g) + R.w324956 w (R.d a f * g) := by
  rw [w580425.w324956, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, w197430, map_add, w197430, w197430]
variable {R}
theorem w126605 {M : ℕ} {f : A} (h : R.Flat M f) (g : A) : R.Flat M (f * g) := fun w l => by
  replace h : R.Flat w.length f := fun v k => h v (k.trans l)
  clear l
  induction w generalizing f g with
  | nil => exact (map_mul R.ev f g).trans (mul_eq_zero_of_left (h [] le_rfl) _)
  | cons a w ih => rw [w871760, ih _ fun v k => h v (k.trans (Nat.le_succ _)), ih _ fun v k => h (a :: v) (Nat.succ_le_succ k),
      add_zero]

variable (R) in
def w031389 (K : w870640) (M D : ℕ) (f : A) : Prop := ∀ w : List (Fin N), w.length ≤ M → w224615 K D (R.w324956 w f)
variable {K : w870640} {M M' D D' E a b : ℕ} {f g : A}
theorem w031389.lo (h : w031389 R K M D f) (l : M' ≤ M) : w031389 R K M' D f := fun w k => h w (k.trans l)
theorem w031389.w107538 (h : w031389 R K (M + 1) D f) (i : Fin N) : w031389 R K M D (R.d i f) := fun w k => h (i :: w) (Nat.succ_le_succ k)
theorem w031389.up (h : w031389 R K M D f) (d : D ∣ D') (p : 0 < D') : w031389 R K M D' f := fun w k => (h w k).up d p
theorem w031389.le (h : w031389 R K M (E ^ a) f) (p : 0 < E) (l : a ≤ b) : w031389 R K M (E ^ b) f := fun w k => (h w k).le p l
theorem w667519 {c : ℂ} (h : w224615 K D c) : w031389 R K M D (algebraMap ℂ A c)
  | [], _ => by rw [w580425.w324956, R.ev.commutes]; exact h
  | i :: w, _ => by rw [w580425.w324956, Derivation.map_algebraMap, w197430, map_zero]; exact w592270
theorem w804985 : w031389 R K M (E ^ 0) (1 : A) := by
  rw [← map_one (algebraMap ℂ A)]; exact w667519 (w043612 one_pos)
theorem w796818 (w : List (Fin N)) : ∀ {f g : A}, w031389 R K w.length D f → w031389 R K w.length D' g →
    w224615 K (D * D' * 2 ^ w.length) (R.w324956 w (f * g)) := by
  induction w with
  | nil =>
      intro f g h h'
      rw [List.length_nil, pow_zero, mul_one, w580425.w324956, map_mul]; exact (h [] le_rfl).mul (h' [] le_rfl)
  | cons i w ih =>
      intro f g h h'
      rw [w871760, List.length_cons, pow_succ, ← mul_assoc]
      exact (ih (h.lo (Nat.le_succ _)) (h'.w107538 i)).add (ih (h.w107538 i) (h'.lo (Nat.le_succ _))) le_rfl
theorem w348759 {ι : Type} {s : Finset ι} {F : ι → A} (h : ∀ i ∈ s, w031389 R K M (E ^ a) (F i)) (c : s.card ≤ E) :
    w031389 R K M (E ^ (a + 1)) (∑ i ∈ s, F i) := fun w k => by
  rw [w197430, map_sum]
  exact w769672 (fun i m => by rw [← w197430]; exact h i m w k) c
theorem w633241 {ψ : A →ₐ[ℂ] A} {T : w427199 N ℂ} (s : R.Sub ψ T) (t : ∀ i j, w224615 K E (T i j)) (n : N ≤ E) (w : List (Fin N)) :
    ∀ {f : A}, w031389 R K w.length E f → w224615 K (E ^ (2 * w.length + 1)) (R.w324956 w (ψ f)) := by
  induction w with
  | nil =>
      intro f h
      rw [List.length_nil, mul_zero, zero_add, pow_one, w580425.w324956, (s _).1]; exact h [] le_rfl
  | cons i w ih =>
      intro f h
      rw [w580425.w324956, (s _).2, w197430, map_sum, show E ^ (2 * (i :: w).length + 1) = E * E ^ (2 * w.length + 1) * E by
        rw [List.length_cons]; ring]
      exact w769672 (fun j _ => by rw [_root_.map_smul, ← w197430]; exact (t j i).mul (ih (h.w107538 j))) (by simpa using n)

section
variable (p : 0 < E) (d : 2 ^ M ∣ E)
include p d
theorem w982918 (h : w031389 R K M (E ^ a) f) (h' : w031389 R K M (E ^ b) g) : w031389 R K M (E ^ (a + b + 1)) (f * g) := fun w k =>
  (w796818 w (h.lo k) (h'.lo k)).up (by
    rw [pow_succ, pow_add]; exact mul_dvd_mul_left _ ((pow_dvd_pow 2 k).trans d)) (pow_pos p _)
theorem w874966 {ι : Type} (s : Finset ι) {F : ι → A} (h : ∀ i, w031389 R K M (E ^ a) (F i)) :
    w031389 R K M (E ^ ((a + 1) * s.card)) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact w804985
  | cons i s m ih => rw [Finset.prod_cons, Finset.card_cons, mul_comm (F i)]; exact w982918 p d ih (h i)
theorem w028768 (h : w031389 R K M (E ^ a) f) (k : ℕ) : w031389 R K M (E ^ ((a + 1) * k)) (f ^ k) := by
  simpa using w874966 p d (Finset.range k) fun _ => h
theorem w583552 {n : ℕ} {X : Matrix (Fin n) (Fin n) A} (c : n.factorial ≤ E) (h : ∀ i j, w031389 R K M (E ^ a) (X i j)) :
    w031389 R K M (E ^ ((a + 1) * n + 1)) X.det := by
  rw [det_apply]
  refine w348759 (fun σ _ w k => ?_) (by simpa [Fintype.card_perm] using c)
  have := w874966 p d Finset.univ (fun i => h (σ i) i) w k
  rw [Finset.card_univ, Fintype.card_fin] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul, w197430, map_neg, ← w197430]
    exact this.v480196
end

theorem w945480 : w159975 := fun K N k => by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun W => ((2 * N + 1 + 1) * k + (2 * W + 1) + 1 + 1) * (N + 1) + 1 := ⟨_, rfl⟩
  have pa : w497977 a := by
    rw [ha]
    repeat' first | exact .v011996 | exact .const _ | apply w497977.add | apply w497977.mul
  obtain ⟨c, hc⟩ : w497977 fun W => (2 * W + (W + (N + 1).factorial)) * (1 + (a W + (a W + 1) * (k - 1) + 1) + 1) := by
    repeat' first | exact pa | exact .v011996 | exact .const _ | apply w497977.add | apply w497977.mul
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H s h => ?_⟩
  obtain ⟨D, w109557, D1, hD⟩ := w689697 h
  obtain ⟨E, p, e1, d, e2, w694113⟩ : ∃ E, 0 < E ∧ D ∣ E ^ 1 ∧ 2 ^ (M + 1) ∣ E ∧ (N + 1).factorial ≤ E ∧
      E ≤ 2 ^ (2 * (M + H + 2) + (M + H + 2 + (N + 1).factorial)) :=
    ⟨D * (2 ^ (M + 1) * (N + 1).factorial), by positivity, by rw [pow_one]; exact dvd_mul_right _ _,
      (dvd_mul_right _ _).mul_left _, (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ w109557), by
      rw [pow_add 2 (2 * _), pow_add 2 (M + H + 2)]
      exact Nat.mul_le_mul (D1.trans (Nat.pow_le_pow_right two_pos (by omega)))
        (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) Nat.lt_two_pow_self.le)⟩
  replace hD := fun a m => (hD a m).up e1 (pow_pos p 1)
  have d' := (pow_dvd_pow 2 M.le_succ).trans d
  have f1 : ∀ i, w031389 R K (M + 1) (E ^ 1) (φ i) := fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩)
  have t1 := fun g i j => hD (T g i j) (.inr (.inr ⟨g, i, j, rfl⟩))
  have w874362 : ∀ F : Fin (N + 1) → A, (∀ i, w031389 R K (M + 1) (E ^ ((2 * N + 1 + 1) * k + (2 * (M + H + 2) + 1) + 1)) (F i)) →
      w031389 R K M (E ^ a (M + H + 2)) (R.w874362 F).det := fun F h => by
    rw [ha]
    refine w583552 p d' e2 fun i j => ?_
    cases j using Fin.cases
    exacts [(h i).lo M.le_succ, (h i).w107538 _]
  refine w519644 (pow_pos p _) ((Nat.pow_le_pow_left w694113 _).trans ((pow_mul _ _ _).symm.trans_le
    (Nat.pow_le_pow_right two_pos (hc _ (by omega))))) ?_
  rintro _ (⟨i, w, l, rfl⟩ | ⟨⟨g, I, i, j⟩, w, l, rfl⟩)
  · exact (f1 i w (l.trans M.le_succ)).le p (by omega)
  beta_reduce
  rw [Algebra.smul_def]
  refine w982918 p d' (w667519 (hD z (.inr (.inl rfl)))) (w982918 p d' (w874362 _ fun i' => ?_)
    (w028768 p d' (w874362 _ fun i => (f1 _).le p (by omega)) _)) w l
  rw [Function.update_apply]
  split_ifs
  · rw [Algebra.smul_def, map_pow, RingHom.map_det]
    exact w982918 p d (w028768 p d (w583552 p d ((Nat.factorial_le N.le_succ).trans e2) fun i j => w667519 (t1 g i j)) k)
      fun w l => (w633241 (s g) (fun i j => by simpa only [pow_one] using t1 g i j) (N.le_succ.trans ((Nat.self_le_factorial _).trans e2)) w
        (by simpa only [pow_one] using (f1 j).lo l)).le p (by omega)
  · exact (f1 _).le p (by omega)

end w581521.w624951.w497977
