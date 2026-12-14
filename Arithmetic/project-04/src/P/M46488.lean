module

public import P.M29568
import P.M59760

@[expose] public section

open Finset Filter

namespace w357961.w417094

theorem w904600 {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] {O : w724855}
    {S : (∀ v, X v) → ℚ} (h : w451035 O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.v500185

theorem w383158 (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  refine ⟨by exact_mod_cast one_pos.trans_le h₁, ?_, ?_⟩
  · rw [div_le_iff₀' (half_pos hη)] at h₂
    linarith [Real.add_one_le_exp (η / 2 * n)]
  · rw [div_le_iff₀' (by positivity)] at h₃
    rw [← Real.exp_log (one_pos.trans_le hH), ← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (η * n) (by positivity) 2)
    rw [Nat.factorial_two, Nat.cast_ofNat]
    nlinarith

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] {O : w724855}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)] [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def w925072 (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ) (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    w476846 H (fun x => w488702 (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem w838251 {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ} (hU : Integral U)
    (h : w451035 O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ} (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ w229600 : β → (∀ v, Fin n → Y v) → ℚ, w857491 n T = ∑ b, w229600 b ∧ ∀ b,
      (∀ y, |(w229600 b y : ℝ)| ≤ H ^ n) ∧
      w925072 (fun p => Fin n → A p) (fun v => Fin n → A' v) (H ^ n) (w229600 b) (w857491 n U)) :
    w451035 O (fun x => B' (ev a₀ e x)) U := by
  refine w451035.w425068 hU fun η hη => ?_
  obtain ⟨f, hf, happ⟩ := h (η / 2) (half_pos hη)
  have hc : (0 : ℝ) ≤ ∏ v, (Fintype.card (Y v) : ℝ) := by positivity
  obtain ⟨n₁, hn₁⟩ := w383158 (Fintype.card β) ((∏ v, (Fintype.card (Y v) : ℝ) + 1) * H) (by nlinarith) hη
  obtain ⟨g, hg, hmax⟩ := O.max f hf _ (O.const n₁)
  refine ⟨g, hg, fun C hC n hn θ => ?_⟩
  obtain ⟨w143865, hβ, w691000⟩ := hn₁ n ((hmax C hC).2.trans hn)
  obtain ⟨J, w513829, M, k, w996839, w512847⟩ := happ C hC n ((hmax C hC).1.trans hn) θ
  obtain ⟨w229600, hT, hb⟩ := split n w143865
  let ε : (∀ p, Fin n → A p) → ∀ v, Fin n → A' v := ev (fun v _ => a₀ v) fun p a i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun t x => w780338 (M t.1) (w229600 t.2) (ε x), fun t => 1 / 2 ^ k t.1,
    fun x => w996839 (ε x), ?_, fun t => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
    exact mul_le_mul w513829 hβ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := (hb t.2).2 (fun v a b => M t.1 v a b) (fun v _ => a₀ v) fun p a i => e p (a i)
    simp only [SignType.intCast_cast] at this
    exact this.mono (le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) n) w691000)
  · refine (w989085 (a := fun _ => 1) (fun v a b => ?_) (hb t.2).1 _).trans (le_trans ?_ w691000)
    · cases M t.1 v a b <;> simp
    · simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · have w000881 : w857491 n (fun x => B' (ev a₀ e x)) x = w857491 n B' (ε x) :=
      prod_congr rfl fun i _ => congrArg B' (funext fun v => by rcases v with p | z <;> rfl)
    have hsum : ∑ t : Fin J × β, 1 / 2 ^ k t.1 * (w780338 (M t.1) (w229600 t.2) (ε x) : ℝ) =
        ∑ j, (w780338 (M j) (w857491 n T) (ε x) : ℝ) / 2 ^ k j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [hT, w780338, w776273, Finset.sum_apply, Rat.cast_sum, ← mul_sum]
      ring
    rw [w000881, hsum]
    exact w512847 (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w299088 {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q) {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, w356815 ((q : ℚ) • T u) U) (s : Z → P) :
    w925072 A A' H (∑ u, T u) (w595371 (w472680 (A := κ) univ) (push (Sum.elim id s) U)) := by
  refine fun C a₀ e => ⟨q, hq, hH, ?_⟩
  have hsum : (q : ℚ) • (fun x => w488702 (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => w488702 (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp only [w776273, w524088, Pi.smul_apply, Finset.sum_apply, smul_sum]
  rw [hsum]
  refine w356815.v078602 fun u => (w826573 a₀ e s _).trans (w356815.push ?_ _)
  exact w356815.trans ⟨C, fun _ => rfl⟩ (h u)

abbrev v738330 {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ) (s : (ι → Fin (L + 1)) → Z → P) :=
  w264436 fun b => w595371 (w472680 (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (v108763 S b))

omit [Nonempty P] in
theorem w293210 {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j)) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (v738330 S N s) :=
  Integral.w264436 fun _ => (w376850 _).w595371 ((Integral.w127807 fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem w384730 {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (w846707 : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ} (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // v107907 u = b} ≤ N b ^ n) {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    w925072 A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // v107907 u = b}, term S u.1) (w857491 n (v738330 S N s)) := by
  intro C a₀ e
  have hq : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs := Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ => w846707 _)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // v107907 u = b} with hu | hu
  · rw [Fintype.sum_empty, w684097]
    exact (w206111 _).w273642 (one_le_pow₀ (le_trans (by exact_mod_cast hq) hH))
  have : Nonempty (Fin n → Fin (N b)) := Fintype.card_pos_iff.1 (by simpa using Fintype.card_pos.trans_le hN)
  refine (w299088 (U := w857491 n (v108763 S b)) (pow_pos hq n) ?_ ?_ (s b) C a₀ e).w125422 ?_
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH n
  · rintro ⟨u, rfl⟩
    exact w090227 ht hn u
  · refine w356815.trans ?_ ((w186045 _ _ n).2.trans ((w356815.w189308 (fun b =>
      w595371 (w472680 (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (v108763 S b))) b).w857491 n))
    refine w356815.w595371 ((w314150 univ (by simpa using hN)).trans (w708650 univ n).2) ?_
    exact w356815.sub' (fun _ a i v => a v i) fun _ => rfl

theorem w525196 {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : w451035 O (push Sum.inl B) (∑ j, S j)) (L : ℕ) {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // v107907 u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : w451035 O (w857491 L B) (v738330 S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  have w846707 : ∀ j, t j ≠ 0 := fun j h0 => hy j (by rw [ht, h0]; rfl)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : ι × ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) => ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ)
  obtain ⟨H, w119855, w091241, w880461⟩ : ∃ H : ℝ, 1 ≤ H ∧ (Fintype.card ι * |r|) ^ L ≤ H ∧ r' ≤ H :=
    ⟨max 1 (max _ r'), by simp, le_max_of_le_right (le_max_left ..), by simp⟩
  have w000881 : w857491 L B = fun x => w857491 L (push Sum.inl B) (ev (A' := fun _ : P ⊕ Z => Fin L → ∀ p, X p) (fun _ _ => x₀)
      (fun p a l => Function.update x₀ p (a l)) x) := funext fun x => by simp [w857491, push, ev]
  rw [w000881]
  refine w838251 (w293210 (fun j => (hS j).1) N s) (h.w857491 L) _ _ (β := ι → Fin (L + 1)) w119855
    fun n hn => ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // v107907 u = b}, term S u.1, ?_, fun b => ⟨fun z => ?_,
      w384730 hn ht w846707 s b (hN n hn b) ((hr' b).trans w880461)⟩⟩
  · rw [w901470, Fintype.sum_fiberwise]
  · have hcard : Fintype.card {u : Fin n × Fin L → ι // v107907 u = b} ≤ (Fintype.card ι ^ L) ^ n :=
      (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul, mul_comm])
    simp only [Finset.sum_apply, Rat.cast_sum]
    calc _ ≤ ∑ _u : {u : Fin n × Fin L → ι // v107907 u = b}, (|r| ^ L) ^ n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ => w060024 (fun j y => (hr (j, y)).trans (le_abs_self r)) _ _)
      _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n * (|r| ^ L) ^ n := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ H ^ n := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) w091241 n

end w357961.w417094
