module

public import P.M00506
import Q.M09019

@[expose] public section

open Finset Filter Topology

namespace w357961.v651840

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def w310941 (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  v949032 S (w595371 (w472680 (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem w745257 {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    v949032 (w472680 (A := A) (univ : Finset V)) (w472680 (A := Fin J) univ) :=
  v949032.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [w472680]

theorem w310941.w301998 {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : v949032 S (w595371 (w472680 (A := A) univ) T)) : w310941 J S T :=
  h.trans ((w745257 hA).w595371 (v949032.v419109 T))

theorem w310941.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : v949032 S' S)
    (h : w310941 J S T) : w310941 J S' T := h'.trans h

theorem w310941.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : w310941 J S T)
    (h' : v949032 T T') : w310941 J S T' := h.trans ((v949032.v419109 _).w595371 h')

protected theorem w310941.w595371 {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : w310941 J S T) (h' : w310941 J' S' T') : w310941 (J * J') (w595371 S S') (w595371 T T') := by
  refine w310941.w301998 (A := Fin J × Fin J') (by simp) ((v949032.w595371 h h').trans ?_)
  refine v949032.trans (T := w595371 (w595371 (w472680 (A := Fin J) univ) (w472680 (A := Fin J') univ)) (w595371 T T')) ?_
    ((w665476 univ).1.v163401.w595371 (v949032.v419109 _))
  exact v949032.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [w595371]; ring

protected theorem w310941.w857491 {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w310941 J S T) (n : ℕ) :
    w310941 (J ^ n) (w857491 n S) (w857491 n T) :=
  w310941.w301998 (A := Fin n → Fin J) (by simp) <| (v949032.w857491 h n).trans <| (w186045 _ _ n).1.v163401.trans <|
    (w708650 univ n).1.v163401.w595371 (v949032.v419109 _)

theorem w310941.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    w310941 (Fintype.card (∀ v, X v)) S T := by
  classical
  refine w310941.w301998 (A := ∀ v, X v) rfl ((v949032.v791575 S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : v949032 (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := v949032.v376523 (fun _ _ => 1) hT
  refine v949032.trans (T := w595371 (w472680 (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((v949032.v419109 _).w595371 one)
  exact v949032.sub' (fun _ a => (a, ())) fun x => by simp [w595371]

theorem w094951 (S : (∀ v, X v) → ℚ) : v949032 S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact v949032.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem w711265 (S : (∀ v, X v) → ℚ) : v949032 (push id S) S := v949032.sub' (fun v z => z v) fun _ => rfl

theorem w484485 [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.val (w156992 S id) ≤ F.val (w156992 T id)) {φ : w552359.w662671 ℚ V → ℝ} (hφ : w552359.w467740 φ) :
    φ (w552359.w482155 (push id S)) ≤ φ (w552359.w482155 (push id T)) := by
  obtain ⟨F, hF⟩ := v412880.w121296 hφ
  have w463900 := h F
  rw [hF, hF] at w463900
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (w081962 h0 (id : V → V))
  have hT := hφ.v207317 _ t ht
  rcases (hφ.v479103 (w552359.w482155 (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 w463900

theorem w926859 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.val (w156992 S id) ≤ F.val (w156992 T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ w310941 J (w857491 (m * k) S) (w857491 (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (w825182 (w081962 h0 (id : V → V)) k)
  obtain ⟨m, J, hm, w513829, R, hR, hsum⟩ := w552359.v757872 (w552359.w857491 k (push id S)) (w552359.w857491 k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.v479103 _) (w484485 h0 h hφ) k
  refine ⟨m, J, hm, w513829, ?_⟩
  have w511153 : w310941 J (w857491 m (w857491 k (push id S))) (w857491 m (w857491 k (push id T))) := by
    have := v949032.v078602 (S := R) (T := w857491 m (w857491 k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (w511153.left ((w019502 S m k).1.v163401.trans (((w094951 S).w857491 k).w857491 m))).right
    ((((w711265 T).w857491 k).w857491 m).trans (w019502 T m k).2.v163401)

theorem w310941.v208223 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : w310941 J (w857491 N S) (w857491 N T)) (l r : ℕ) :
    w310941 (J ^ l * Fintype.card (∀ v, X v) ^ r) (w857491 (l * N + r) S) (w857491 (l * N + r) T) :=
  ((((h.w857491 l).left (w019502 S l N).1.v163401).right (w019502 T l N).2.v163401).w595371 ((w310941.card S h0).w857491 r)).left
    (w571527 S _ r).1.v163401 |>.right (w571527 T _ r).2.v163401

theorem w205747 {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (w513829 : J ≤ 2 ^ m) (hn : l * (m * k) ≤ n) :
    ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) ^ l := by exact_mod_cast Nat.pow_le_pow_left w513829 l
    _ ≤ (Real.exp 1 ^ m) ^ l := by gcongr
    _ = Real.exp (l * m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η * n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]

theorem w429930 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : v412880 V, F.val (w156992 S id) ≤ F.val (w156992 T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ w310941 J (w857491 n S) (w857491 n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have w450000 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, w513829, hcov⟩ := w926859 h0 h k
  set c := Fintype.card (∀ v, X v)
  have w220781 : ∀ᶠ n : ℕ in atTop, ((c + 1 : ℝ) ^ (m * k)) ≤ Real.exp (η / 2 * n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [w220781] with n hn
  have w157548 : n / (m * k) * (m * k) + n % (m * k) = n := Nat.div_add_mod' n (m * k)
  refine ⟨_, ?_, w157548 ▸ hcov.v208223 h0 (n / (m * k)) (n % (m * k))⟩
  have h1 := w205747 (l := n / (m * k)) hk w513829 (Nat.div_mul_le_self n (m * k))
  have h2 : ((c ^ (n % (m * k)) : ℕ) : ℝ) ≤ (c + 1 : ℝ) ^ (m * k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m * k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 w450000)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end w357961.v651840
