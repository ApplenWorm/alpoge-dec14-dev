import P.M05671
import P.M91646
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.B.w474055
open MvPolynomial Module w955610 E291425 w439130.V.w618655 Height NumberField
open w439130.V (v294081)
open Fintype (card)
noncomputable section

variable {σ τ L F : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem v594492 {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := w161764 (w938509 h) e le_rfl
theorem w955569 (g : ℕ) : (g + 65536) * (g + 65536) ≤ T 1 g := v032406 (w896229 0 g)
attribute [local irreducible] T
theorem w236634 (a : v992012 g P) (h : g ≤ g') : v992012 g' P := (w283160 σ σ g g' P P).1 h a
theorem w034423 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := (w283160 σ σ 0 0 0 0).2.2.1 i
theorem w747348 : v992012 g (1 : MvPolynomial σ ℤ) := (w283160 σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow
theorem w107786 (a : v992012 g P) (b : v992012 g Q) : v992012 (g + 1) (P + Q) := (w283160 σ σ g g P Q).2.2.2.2.2.1 a b
theorem w108574 (a : v992012 g P) (b : v992012 g' Q) : v992012 (g + g') (P * Q) := (w283160 σ σ g g' P Q).2.2.2.2.2.2.1 a b
theorem w071757 (a : v992012 g P) (i : σ) : v992012 (2 * g) (pderiv i P) := (w283160 σ σ g g P P).2.2.2.2.2.2.2.2.1 a i
theorem w925887 (a : v992012 g P) (e : σ → τ) : v992012 g (rename e P) := (w283160 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 a e
variable [Field L] [Field F] {w : τ → L} {x y : L} {c d : F} {z : v294081 L F}
theorem w329544 (a : w913216 g w x) (h : g ≤ g') : w913216 g' w x := let ⟨p, q, a, b, e⟩ := a; ⟨p, q, w236634 a h, w236634 b h, e⟩
theorem w516608 (a : v992012 g P) (e : σ → τ) : w913216 g w (aeval (w ∘ e) P) := ⟨_, 1, w925887 a e, w747348, by simp, by simp [aeval_rename]⟩
theorem w087246 : w913216 g w 1 := ⟨1, 1, w747348, w747348, by simp, by simp⟩
theorem w307261 : w913216 g w x → w913216 g' w y → w913216 (g + g') w (x * y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, w108574 a a', w108574 b b', by rw [map_mul]; exact mul_ne_zero n n', by rw [map_mul, map_mul, mul_mul_mul_comm, e, e']⟩
theorem w389306 (h : w913216 g w x) : w913216 g w x⁻¹ := by
  obtain rfl | n := eq_or_ne x 0
  · rwa [inv_zero]
  obtain ⟨p, q, a, b, m, e⟩ := h
  exact ⟨q, p, b, a, e ▸ mul_ne_zero m n, by rw [← e, mul_inv_cancel_right₀ n]⟩
theorem w961099 : w913216 g w x → w913216 g w (-x) := fun ⟨p, q, a, b, n, e⟩ =>
  ⟨-p, q, (w283160 τ τ g g p p).2.2.2.2.1 a, b, n, by rw [mul_neg, e, map_neg]⟩
theorem w873618 : w913216 g w x → w913216 g' w y → w913216 (g + g' + 1) w (x + y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, w107786 (w108574 a b') (w108574 b a'), w236634 (w108574 b b') (Nat.le_succ _), by rw [map_mul]; exact mul_ne_zero n n', by
    rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
theorem w020357 {f : σ → L} (h : ∀ i, w913216 g w (f i)) (s : Finset σ) : w913216 (s.card * g) w (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact w087246
  | cons i s n ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, mul_comm (f i)]; exact w307261 ih (h i)
theorem w446065 (h : w913216 g w x) (n : ℕ) : w913216 (n * g) w (x ^ n) := by simpa using w020357 (fun _ => h) (Finset.range n)
theorem w408437 {f : σ → L} (h : ∀ i, w913216 g w (f i)) (s : Finset σ) : w913216 (s.card * (g + 1)) w (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, (w283160 τ τ _ 0 0 0).2.1, w747348, by simp, by simp⟩
  | cons i s n ih => rw [Finset.sum_cons, Finset.card_cons, add_one_mul, add_comm (f i)]; exact w873618 ih (h i)
theorem w960483 [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} (h : ∀ i j, w913216 g w (A i j)) :
    w913216 ((card σ).factorial * (card σ * g + 1)) w A.det := by
  rw [Matrix.det_apply, ← Fintype.card_perm]
  refine w408437 (fun s => ?_) _
  have := w020357 (fun i => h (s i) i) .univ
  rcases Int.units_eq_one_or s.sign with e | e <;> rw [e]
  exacts [by rwa [one_smul], by rw [Units.neg_smul, one_smul]; exact w961099 this]
theorem w140197 [Fintype σ] (h : w660822) : ({H : MvPolynomial σ ℤ | v992012 g H} ×ˢ {H : MvPolynomial σ ℤ | v992012 g H}).encard ≤
    (T 8 (g + card σ) * T 8 (g + card σ) : ℕ) := by
  rw [Set.encard_prod, Nat.cast_mul]; exact mul_le_mul' (h σ g) (h σ g)
theorem w635614 {α : Type} {S : Set α} {n : ℕ} (h : S.encard ≤ n) : ∃ _ : Fintype S, card S ≤ n :=
  have := (Set.finite_of_encard_le_coe h).fintype
  ⟨this, by rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h⟩
def w467740 (z : v294081 L F) (x : L) (c : F) : Prop := ∃ a : z.A, a.1 = x ∧ z.φ a = c
theorem v657442 (h : x ∈ z.A) : w467740 z x (z.val x) := ⟨⟨x, h⟩, rfl, (w901613.w983438.v013988 z ⟨x, h⟩).symm⟩
namespace w467740
theorem val : w467740 z x c → z.val x = c := by rintro ⟨a, rfl, rfl⟩; exact w901613.w983438.v013988 z a
theorem v665726 : w467740 z 0 c → c = 0 := fun ⟨_, e, f⟩ => f.symm.trans ((congrArg z.φ (Subtype.ext e)).trans (map_zero _))
theorem mul : w467740 z x c → w467740 z y d → w467740 z (x * y) (c * d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, rfl, map_mul _ _ _⟩
theorem v121055 : w467740 z x c → w467740 z y d → w467740 z (x - y) (c - d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a - b, rfl, map_sub _ _ _⟩
theorem pow (n : ℕ) : w467740 z x c → w467740 z (x ^ n) (c ^ n) := by rintro ⟨a, rfl, rfl⟩; exact ⟨a ^ n, rfl, map_pow _ _ _⟩
theorem v308409 (h : w467740 z x c) (n : x ≠ 0) (m : x⁻¹ ∈ z.A) : c ≠ 0 ∧ w467740 z x⁻¹ c⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := h
  have := w901613.w983438.v791575 z a n m
  exact ⟨left_ne_zero_of_mul_eq_one this, ⟨_, m⟩, rfl, eq_inv_of_mul_eq_one_right this⟩
theorem ev {ξ : σ → L} {t : σ → F} (h : ∀ l, w467740 z (ξ l) (t l)) (P : MvPolynomial σ ℤ) : w467740 z (aeval ξ P) (aeval t P) := by
  choose a e f using h
  exact ⟨aeval a P, _root_.funext e ▸ w901613.w983438.w124476 z.A.subtype a P, _root_.funext f ▸ w901613.w983438.w124476 z.φ a P⟩
theorem det [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} {B : Matrix σ σ F} (h : ∀ i j, w467740 z (A i j) (B i j)) : w467740 z A.det B.det := by
  choose a e f using h
  exact ⟨(Matrix.of a).det, (z.A.subtype.map_det _).trans (congrArg _ (Matrix.ext e)), (z.φ.map_det _).trans (congrArg _ (Matrix.ext f))⟩
end w467740
section
variable (f : AbsoluteValue F ℝ) {t : σ → F} {δ : ℝ}
theorem w471853 (c : ℤ) : f c = f c.natAbs := by
  rcases Int.natAbs_eq c with e | e <;> conv_lhs => rw [e]
  exacts [by rw [Int.cast_natCast], by rw [Int.cast_neg, f.map_neg, Int.cast_natCast]]
theorem v454453 (h : ∀ l, f (t l) < δ) (d : δ ≤ 1) {α : σ →₀ ℕ} (n : α ≠ 0) : f (∏ l ∈ α.support, t l ^ α l) < δ := by
  classical
  obtain ⟨l, m⟩ := Finsupp.support_nonempty_iff.2 n
  rw [← Finset.mul_prod_erase _ _ m, map_mul, map_pow]
  refine ((mul_le_of_le_one_right (by positivity) (Finset.prod_induction _ (fun x => f x ≤ 1) (fun a b p q => (f.map_mul a b).trans_le
    (mul_le_one₀ p (f.nonneg _) q)) (map_one f).le fun i _ => ?_)).trans
    (pow_le_of_le_one (f.nonneg _) ((h l).le.trans d) (Finsupp.mem_support_iff.1 m))).trans_lt (h l)
  rw [map_pow]; exact pow_le_one₀ (f.nonneg _) ((h i).le.trans d)
theorem w220534 [DecidableEq σ] (e : aeval t P = 0) (n : P.coeff 0 ≠ 0) :
    f (P.coeff 0).natAbs = f (∑ α ∈ P.support.erase 0, P.coeff α * ∏ l ∈ α.support, t l ^ α l) := by
  rw [aeval_def, eval₂_eq, ← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at e
  rw [← w471853, ← f.map_neg]
  exact congrArg f (neg_eq_of_add_eq_zero_right (by simpa using e))
end
variable [NumberField F] {t : σ → F} (b : v992012 g P) (e : aeval t P = 0) (n : P.coeff 0 ≠ 0)
theorem w753680 (v : InfinitePlace F) (n : ℕ) : v n = n := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
theorem w117599 {N : ℕ} (h : (N : F) ≠ 0) : ∑ w ∈ (w694172 h).toFinset, v663616 w ≤ finrank ℚ F * Real.log N := by
  have e := w243097 h
  rw [finsum_eq_sum_of_support_subset (s := (w694172 h).toFinset) _ fun w k => (Set.Finite.mem_toFinset _).2 fun e => k (by
    simp only [e, Real.log_one])] at e
  simp only [w753680] at e
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at e
  rw [eq_neg_of_add_eq_zero_left e, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun w k => neg_le_neg (Real.log_le_log (FinitePlace.pos_iff.2 h) ?_)
  obtain ⟨m, rfl⟩ := ((w767443 w).2 N).1 ((w094009 w N).lt_of_ne ((Set.Finite.mem_toFinset _).1 k))
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg w _) (w094009 w m)
include b e n
theorem v447657 (v : InfinitePlace F) : ∃ l, ((2 ^ g).factorial : ℝ)⁻¹ ≤ v.1 (t l) := by
  classical
  by_contra! h
  have w314287 : (0 : ℝ) < (2 ^ g).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h1 := (w220534 v.1 e n).trans_le ((v.1.sum_le _ _).trans (Finset.sum_le_sum fun α m => (v.1.map_mul _ _).trans_le (mul_le_mul
    ((w471853 v.1 _).trans (w753680 v _)).le (v454453 v.1 h (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos _)))
    (Finset.ne_of_mem_erase m)).le (v.1.nonneg _) (Nat.cast_nonneg _))))
  have h2 := b.2.trans (Nat.self_le_factorial _)
  rw [← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at h2
  rw [show v.1 _ = _ from w753680 v _, ← Finset.sum_mul, ← Nat.cast_sum, le_mul_inv_iff₀ w314287, ← Nat.cast_mul, Nat.cast_le] at h1
  have := Int.natAbs_pos.2 n
  nlinarith
theorem w952183 (v : FinitePlace F) : ∃ l, v ((2 ^ g).factorial : ℕ) ≤ v.1 (t l) := by
  classical
  by_contra! h
  obtain ⟨m, k⟩ := Nat.dvd_factorial (Int.natAbs_pos.2 n)
    ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 n)).trans b.2)
  refine ((w220534 v.1 e n).trans_lt (Finset.sum_induction _ (fun x => v x < v ((2 ^ g).factorial : ℕ))
    (fun x y p q => (v.add_le x y).trans_lt (max_lt p q)) ((map_zero v).trans_lt (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))))
    fun α u => (map_mul v _ _).trans_lt ((mul_le_of_le_one_left (apply_nonneg v _) ((w471853 v.1 _).trans_le (w094009 v _))).trans_lt
      (v454453 v.1 h (w094009 v _) (Finset.ne_of_mem_erase u))))).not_ge ?_
  rw [k, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg v _) (w094009 v m)

omit b e n in
theorem w882408 (al : w655437) (cd : w660822) (w959335 : w288750) : w620646 := by
  intro L F τ κ ι ι' B κ' _ _ _ _ _ _ _ _ _ _ g r y w z a b g₀ j u C w002935 w510753 w309973 a0 w586492 w342685 w868977 loc fs
  have s0 : r * g + g + (g + g) + g ≤ T 1 g := le_trans (by nlinarith) (w955569 g)
  generalize hs : r * g + g + (g + g) = s at s0
  have w648733 : g ≤ s := by omega
  have mem : ∀ {x}, w913216 s w x → x ∈ z.A := fun h => w309973 _ (w329544 h (w161764 ((Nat.le_add_right _ _).trans s0)))
  have inv := fun {x} (h : w913216 g w x) n => (v657442 (mem (w329544 h w648733))).v308409 n (mem (w389306 (w329544 h w648733)))
  have q0 := w342685 g₀ (.inl rfl)
  have w087246 := fun i => w342685 _ (.inr (.inl ⟨i, rfl⟩))
  have w105579 := fun i => w342685 _ (.inr (.inr ⟨i, rfl⟩))
  have key : ∀ (f : AbsoluteValue F ℝ) (δ : ℝ), 0 < δ → (∀ (σ : Type) (P : MvPolynomial σ ℤ) (t : σ → F), v992012 (T 33 g) P →
      aeval t P = 0 → P.coeff 0 ≠ 0 → ∃ l, δ ≤ f (t l)) → ∃ β, (∀ i, δ ≤ f (z.val (u β i)) ∧ δ ≤ (f (z.val (u β i)))⁻¹) ∧
      δ * ⨆ i, f (z.val g₀ * z.val (a i)) ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := fun f δ d0 h => by
    obtain ⟨_, c⟩ := w635614 (S := {x | w913216 s w x ∧ f (z.val x) < δ}) (le_trans (Set.encard_le_encard (by
      rintro x ⟨⟨p, q, a, b, n, e⟩, -⟩
      exact ⟨(p, q), ⟨a, b⟩, (eq_div_of_mul_eq n ((mul_comm _ _).trans e)).symm⟩))
      ((Set.encard_image_le (fun p : _ × _ => aeval w p.1 / aeval w p.2) _).trans (w140197 (g := s) cd)))
    have w456038 : T 8 (s + card κ) ≤ T 10 g := v594492 (le_trans (by have := w002935.2.1; omega) s0)
    obtain ⟨O, o, k⟩ : ∃ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) ∧ ∀ x, w913216 s w x → 1 ≤ O.valuation x → δ ≤ f (z.val x) := by
      by_contra! n
      obtain ⟨R, r1, r2, w080042⟩ := w959335 L τ {x | w913216 s w x ∧ f (z.val x) < δ} (T 12 g) y (↑) ⟨w002935.1, w560616 2 10
        ((Le.v570375 (w718892 10 (by have := w002935.2.1; omega))).add (((Le.v570375 w456038).mul (Le.v570375 w456038)).v558824 c)), fun l =>
        (al L τ κ s y w l ⟨w002935.1, w002935.2.1.trans w648733, fun l => (w002935.2.2 l).imp fun _ h => ⟨h.1, w236634 h.2.1 w648733, h.2.2⟩⟩ l.2.1).imp fun _ h =>
          ⟨h.1, w236634 h.2.1 (w161764 ((w459084 le_rfl (Nat.le_add_right _ _)).trans w456038)), h.2.2⟩⟩
        fun O o => let ⟨x, p, q, t⟩ := n O o; ⟨⟨x, p, t⟩, q⟩
      obtain ⟨l, m⟩ := h _ R (fun l => z.val l.1) (w236634 r1 (v594492 le_rfl)) (w467740.v665726 (z := z) (by
        rw [← r2]; exact w467740.ev (fun l => v657442 (mem l.2.1)) R)) w080042
      exact m.not_gt l.2.2
    obtain ⟨β, u1, w780697⟩ := loc O o
    obtain ⟨-, w630743, w367541⟩ := w868977 β
    have p : 0 ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := mul_nonneg (f.nonneg _) (Real.iSup_nonneg fun _ => f.nonneg _)
    refine ⟨β, fun i => ⟨k _ (w329544 (w367541 i).2 w648733) (u1 i).ge, ?_⟩, (le_div_iff₀' d0).1 (Real.iSup_le (fun i => (le_div_iff₀' d0).2 ?_) (by positivity))⟩
    · rw [← map_inv₀, ← (inv (w367541 i).2 (w367541 i).1).2.val]
      exact k _ (w389306 (w329544 (w367541 i).2 w648733)) (by rw [map_inv₀, u1, inv_one])
    obtain e | e := eq_or_ne (a i) 0
    · rwa [e, (v657442 z.A.zero_mem).v665726, mul_zero, map_zero, mul_zero]
    have v0 : 0 < O.valuation (g₀ * a i) := (Valuation.pos_iff _).2 (mul_ne_zero w586492 e)
    have w991243 := ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)))).trans w780697
    obtain ⟨l, -, m⟩ := Finset.exists_mem_eq_sup (.univ : Finset ι') (Finset.nonempty_iff_ne_empty.2 fun c => v0.not_ge (by
      rwa [w874281, c, Finset.sup_empty, bot_eq_zero, mul_zero] at w991243)) fun i => O.valuation (b i)
    have := k _ (hs ▸ w307261 (w307261 (w446065 w630743 r) (w105579 l)) (w307261 (w389306 q0) (w389306 (w087246 i)))) (by
      rw [← mul_inv, map_mul, map_inv₀, le_mul_inv_iff₀ v0, one_mul, map_mul _ (_ ^ r), map_pow, ← m]; exact w991243)
    rw [((((v657442 (mem (w329544 w630743 w648733))).pow r).mul (v657442 (mem (w329544 (w105579 l) w648733)))).mul ((inv q0 w586492).2.mul (inv (w087246 i) e).2)).val, ← mul_inv,
      map_mul, map_inv₀, le_mul_inv_iff₀ (f.pos (mul_ne_zero (inv q0 w586492).1 (inv (w087246 i) e).1)), map_mul f (_ ^ r)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun i => f (z.val (b i))) (Finite.bddAbove_range _) l) (f.nonneg _))
  obtain ⟨N, hN⟩ : ∃ N, N = (2 ^ T 33 g).factorial := ⟨_, rfl⟩
  have w314287 : 0 < N := hN ▸ Nat.factorial_pos _
  have w966260 : (0 : ℝ) < N := Nat.cast_pos.2 w314287
  have N2 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have hi := fun v : InfinitePlace F => key v.1 _ (inv_pos.2 w966260) fun _ _ _ p q s => hN ▸ v447657 p q s v
  have hf := fun v : FinitePlace F => key v.1 _ (FinitePlace.pos_iff.2 N2) fun _ _ _ p q s => hN ▸ w952183 p q s v
  have h0 := fun β => And.intro (inv (w868977 β).2.1 (w868977 β).1).1 fun i => (inv ((w868977 β).2.2 i).2 ((w868977 β).2.2 i).1).1
  have a1 : (fun i => z.val g₀ * z.val (a i)) ≠ 0 := let ⟨i, e⟩ := Function.ne_iff.1 a0
    Function.ne_iff.2 ⟨i, mul_ne_zero (inv q0 w586492).1 (inv (w087246 i) e).1⟩
  have m := w427946 a1 (b := fun i => z.val (b i)) (fun e => by
      obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
      obtain ⟨β, -, h⟩ := hi v
      simp only [show ∀ i, z.val (b i) = 0 from congrFun e, map_zero, Real.iSup_const_zero, mul_zero] at h
      exact (mul_pos (inv_pos.2 w966260) (w373112 v.1 (fun _ => v.1.pos) a1)).not_ge h) _ _ h0 C
    (fun α β => by simpa using w654980 (F' := F) _ _ h0 C fs α β) r 0 N w314287 (fun v => (hi v).imp fun _ h => (inv_mul_le_iff₀ w966260).1 h.2)
    (fun v => (hf v).imp fun _ h => h.2) ∅ (w694172 N2).toFinset (fun _ h => absurd h (Finset.notMem_empty _)) fun v h => by
      obtain ⟨β, p, q⟩ := hf v
      rw [show v N = 1 from by_contra fun z => h ((Set.Finite.mem_toFinset _).2 z)] at p q
      exact ⟨β, fun i => le_antisymm ((one_le_inv₀ (one_pos.trans_le (p i).1)).1 (p i).2) (p i).1, (one_mul _).ge.trans q⟩
  rw [show logHeight (fun i => z.val g₀ * z.val (a i)) = _ from logHeight_smul_eq_logHeight (fun i => z.val (a i)) (inv q0 w586492).1] at m
  have l1 : (((2 + r) * N : ℕ) : ℝ) ≤ (T 50 g : ℕ) := Nat.cast_le.2 (hN ▸ w560616 5 33
    (((Le.v952775 (j := 3)).add (Le.v570375 (w718892 33 w510753))).mul (((Le.v952775 (j := 0)).pow (Le.v570375 le_rfl)).v576702)))
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at l1
  have w079641 := mul_le_mul_of_nonneg_left (w117599 N2) (Nat.cast_nonneg r)
  have w166225 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.log_le_self w966260.le) (add_nonneg zero_le_two (Nat.cast_nonneg r))).trans
    l1) (Nat.cast_nonneg (finrank ℚ F))
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  linarith

end
end w456828.B.w474055
