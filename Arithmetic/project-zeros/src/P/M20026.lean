module

public import P.M00506
import Q.M09019

@[expose] public section

open Finset Filter Topology

namespace w357961.v651840

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def w310941 (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  v949032 S (w595371 (w472680 (A := Fin J) univ) T)

theorem w310941.w301998 {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : v949032 S (w595371 (w472680 (A := A) univ) T)) :
    w310941 J S T := by
  let e := Fintype.equivFinOfCardEq hA
  exact h.trans (v949032.sub' (fun _ z => (e z.1, z.2)) fun _ => by simp [w595371, w472680])

theorem w310941.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h' : v949032 S' S) (h : w310941 J S T) : w310941 J S' T := h'.trans h

theorem w310941.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : w310941 J S T) (h' : v949032 T T') : w310941 J S T' := h.trans ((v949032.v419109 _).w595371 h')

protected theorem w310941.w595371 {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : w310941 J S T) (h' : w310941 J' S' T') :
    w310941 (J * J') (w595371 S S') (w595371 T T') := by
  refine w310941.w301998 (A := Fin J × Fin J') (by simp) <| (v949032.w595371 h h').trans <|
    v949032.trans ?_ ((w665476 univ).1.v163401.w595371 (v949032.v419109 (w595371 T T')))
  exact v949032.sub' (fun v (z : (Fin J × Y v) × Fin J' × Y' v) => ((z.1.1, z.2.1), z.1.2, z.2.2))
    fun _ => by simp only [w595371]; ring

protected theorem w310941.w857491 {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w310941 J S T)
    (n : ℕ) : w310941 (J ^ n) (w857491 n S) (w857491 n T) :=
  w310941.w301998 (A := Fin n → Fin J) (by simp) <| (v949032.w857491 h n).trans <|
    (w186045 _ _ n).1.v163401.trans ((w708650 univ n).1.v163401.w595371 (v949032.v419109 _))

theorem w310941.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    w310941 (Fintype.card (∀ v, X v)) S T := by
  classical
  refine w310941.w301998 rfl <| (v949032.v791575 S id fun x _ => ⟨x, rfl⟩).trans <|
    v949032.trans ?_ ((v949032.v419109 _).w595371 (v949032.v376523 (fun _ (_ : Unit) => 1) hT))
  exact v949032.sub' (fun _ a => (a, ())) fun _ => by simp [w595371]

theorem w094951 (S : (∀ v, X v) → ℚ) : v949032 S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hx | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => (IsEmpty.false x).elim⟩
  · exact v949032.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem w711265 (S : (∀ v, X v) → ℚ) : v949032 (push id S) S :=
  v949032.sub' (fun v z => z v) fun _ => rfl

theorem w484485 [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.val (w156992 S id) ≤ F.val (w156992 T id)) {φ : w552359.w662671 ℚ V → ℝ}
    (hφ : w552359.w467740 φ) : φ (w552359.w482155 (push id S)) ≤ φ (w552359.w482155 (push id T)) := by
  obtain ⟨F, hF⟩ := v412880.w121296 hφ
  have key := h F
  rw [hF, hF] at key
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (w081962 h0 id)
  have h1 := hφ.v207317 _ t ht
  rcases (hφ.v479103 (w552359.w482155 (push id S))).eq_or_lt with h2 | h2
  · rw [← h2]; linarith
  · exact (Real.log_le_log_iff h2 (by linarith)).1 key

theorem w926859 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.val (w156992 S id) ≤ F.val (w156992 T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ w310941 J (w857491 (m * k) S) (w857491 (m * k) T) := by
  haveI : Inhabited V := Classical.inhabited_of_nonempty ‹_›
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (w825182 (w081962 h0 id) k)
  obtain ⟨m, J, hm, w513829, R, hR, hS⟩ := w552359.v757872 (w552359.w857491 k (push id S))
    (w552359.w857491 k (push id T)) ht fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.v479103 _) (w484485 h0 h hφ) k
  refine ⟨m, J, hm, w513829, w310941.left ((w019502 S m k).1.v163401.trans (((w094951 S).w857491 k).w857491 m))
    (w310941.right ?_ ((((w711265 T).w857491 k).w857491 m).trans (w019502 T m k).2.v163401))⟩
  have := v949032.v078602 (T := w857491 m (w857491 k (push id T))) hR
  rwa [← hS] at this

theorem w310941.v208223 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : w310941 J (w857491 N S) (w857491 N T)) (l r : ℕ) :
    w310941 (J ^ l * Fintype.card (∀ v, X v) ^ r) (w857491 (l * N + r) S) (w857491 (l * N + r) T) :=
  w310941.left (w571527 S _ r).1.v163401 <| w310941.right (.w595371 (w310941.left (w019502 S l N).1.v163401 <|
    w310941.right (h.w857491 l) (w019502 T l N).2.v163401) ((w310941.card S h0).w857491 r)) (w571527 T _ r).2.v163401

theorem w205747 {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (w513829 : J ≤ 2 ^ m)
    (hn : l * (m * k) ≤ n) : ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ (Real.exp 1 ^ m) ^ l := by
        push_cast; gcongr; exact (Nat.cast_le.2 w513829).trans (by push_cast; gcongr)
    _ = Real.exp (l * (m * 1)) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ Real.exp (η * n) := Real.exp_le_exp.2 (by
        nlinarith [mul_le_mul_of_nonneg_left hn' hη, mul_le_mul_of_nonneg_left hk
          (mul_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg m) : (0 : ℝ) ≤ l * m)])

theorem w429930 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.val (w156992 S id) ≤ F.val (w156992 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ w310941 J (w857491 n S) (w857491 n T) := by
  have hk : 1 ≤ η / 2 * ⌈2 / η⌉₊ := by
    have := (div_le_iff₀ hη).1 (Nat.le_ceil (2 / η))
    linarith
  obtain ⟨m, J, hm, w513829, hc⟩ := w926859 h0 h ⌈2 / η⌉₊
  have hN : 0 < m * ⌈2 / η⌉₊ := Nat.mul_pos hm (Nat.ceil_pos.2 (by positivity))
  filter_upwards [(Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos hη))).eventually_ge_atTop
      (((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) : ℝ)] with n hn
  refine ⟨_, ?_, Nat.div_add_mod' n (m * ⌈2 / η⌉₊) ▸ hc.v208223 h0 (n / _) (n % _)⟩
  have h2 : ((Fintype.card (∀ v, X v) ^ (n % (m * ⌈2 / η⌉₊)) : ℕ) : ℝ) ≤
      ((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) := Nat.cast_le.2 <|
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.mod_lt n hN).le)
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul (w205747 hk w513829 (Nat.div_mul_le_self _ _)) (h2.trans hn) (Nat.cast_nonneg _)
    (Real.exp_pos _).le

end w357961.v651840
