import P.M62294
import P.M70457
import P.M96196
import P.M24816

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w449706
open Matrix w581521.L w581521.w926680 w581521.w926680.A w581521.w926680.U w581521.w569026.w708367 Submodule
open w240050.w620167 (w823596 w347119 v959090 w287158)
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w997872 w056596)
open N.A (w553413 w111766 w857025)
open N.w931005 (w374330 v401834 w128473)
open NormedSpace (exp)
open scoped N.w931005
variable {n W : ℕ} {D : w063846} {x : w295602 D.n ℝ} {T T' : ℝ}
theorem v291750 {R M N P : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N →ₗ[R] P) {s : Set M} {t : Set N} {V : Submodule R P} (h : ∀ a ∈ s, ∀ b ∈ t, f a b ∈ V) :
    ∀ a ∈ span R s, ∀ b ∈ span R t, f a b ∈ V := fun _ p b q =>
  (span_le (p := V.comap (f.flip b))).2 (fun a p => (span_le (p := V.comap (f a))).2 (h a p) q) p
def w059037 (D : w063846) (R : Type) [CommRing R] : w295602 D.n R →ₗ[R] w295602 D.n R →ₗ[R] w295602 D.n R := toLin'.toLinearMap ∘ₗ w447472 D.L R
def w812906 (D : w063846) (x : w295602 D.n ℝ) (T : ℝ) : Set (w295602 D.n ℝ) := {v | v ∈ w061356 D.n ∧ 𝐐[D, x] v v ≤ T}
def v364617 (n W : ℕ) (D : w063846) : Prop := D.n ≤ n ∧ v699051 D ∧ |(w825663 D.L ℤ).det| ≤ W ∧ 2 ≤ W
theorem w086630 (l : T ≤ T') : w812906 D x T ⊆ w812906 D x T' := fun _ a => ⟨a.1, a.2.trans l⟩
theorem v364617.mono (o : v364617 n W D) {W' : ℕ} (l : W ≤ W') : v364617 n W' D := ⟨o.1, o.2.1, o.2.2.1.trans (Nat.cast_le.2 l), o.2.2.2.trans l⟩
theorem v364617.v224196 (o : v364617 n W D) : (2 : ℝ) ≤ W := by exact_mod_cast o.2.2.2
theorem v940888 {a b : w295602 D.n ℝ} (q : ⁅a, b⁆ = 0) : ⁅b, a⁆ = 0 := by rw [← lie_skew, q, neg_zero]
theorem w139089 {u v : w295602 D.n ℝ} (e : ⁅x, v⁆ = 0) : 𝐐[D, x] u v = -w374330 D u v := by
  rw [w111766.w128473, (w530703 D).w456816, e, lie_zero, smul_zero, add_zero]
theorem w717044 (l : D.n ≤ n) (t : 2 ≤ T) (m : x ∈ D.X) (h : x ∈ span ℝ (w812906 D x T)) {Z : ℕ} (z : T ^ n ≤ Z) : w739545 D Z x :=
  ⟨m, fun a a0 => not_lt.1 fun s => by
  have C := w130284 m
  have a1 : w283547 a ≠ 0 := fun e => a0 (w189024 (e.trans (map_zero (w059000 _)).symm))
  have e0 := C.v308542 a1
  replace s : T ^ n * 𝐐[D, x] (w283547 a) (w283547 a) < 1 := (mul_le_mul_of_nonneg_right z e0.le).trans_lt (w128473 x _ _ ▸ s)
  let V := fun k : ℕ => span ℝ (w812906 D x (T ^ k * 𝐐[D, x] (w283547 a) (w283547 a)))
  have w097175 : Monotone V := fun i j l => span_mono (w086630 (mul_le_mul_of_nonneg_right (w487574 t l) e0.le))
  have a2 : w283547 a ∈ V 0 := subset_span ⟨w172850 a, by simp⟩
  obtain ⟨k, w456038, w475049⟩ : ∃ k < n, V (k + 1) ≤ V k := by
    by_contra! c
    have : ∀ k ≤ n, k < Module.finrank ℝ (V k) := fun k l => by
      induction k with
      | zero => exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, a2⟩, fun e => a1 (congrArg Subtype.val e)⟩
      | succ k i => exact Nat.lt_of_le_of_lt (i (by omega)) (finrank_lt_finrank_of_lt (lt_of_le_not_ge (w097175 k.le_succ) (c k l)))
    have := (this n le_rfl).trans_le (finrank_le _)
    rw [Module.finrank_fin_fun] at this
    omega
  have st : ∀ u ∈ V k, ⁅x, u⁆ ∈ V k := v291750 (w059037 D ℝ) (fun b p u q => w475049 (subset_span ⟨w274503 p.1 q.1, (C.v840495 b u).trans (by
    rw [pow_succ', mul_assoc]; exact mul_le_mul p.2 q.2 (C.w374192 _) (by linarith))⟩)) x h
  have w450000 := v291750 (w374330 D) (V := ⊥) (s := w812906 D x (T ^ k * 𝐐[D, x] (w283547 a) (w283547 a))) (t := w812906 D x (T ^ k * 𝐐[D, x] (w283547 a) (w283547 a))) fun u p v q => by_contra fun z => by
    have := (mul_le_mul_of_nonneg_right (w487574 t w456038.le) e0.le).trans_lt s
    exact ((w955569 (w851700 p.1 q.1) z).trans (C.w433707 u v)).not_gt (mul_lt_one_of_nonneg_of_lt_one_left (C.w374192 _) (p.2.trans_lt this)
      (q.2.trans this.le))
  have a3 := w097175 k.zero_le a2
  exact e0.ne' (neg_eq_zero.2 (w450000 _ a3 _ ((w530703 D).w456816 x _ ▸ add_mem a3 (smul_mem _ _ (st _ (st _ a3))))))⟩
theorem w739387 (l : D.n ≤ n) (t : 2 ≤ W) (m : x ∈ D.X) (h : ⊤ ≤ span ℝ (w812906 D x W)) : |(w825663 D.L ℤ).det| ≤ (W ^ (n * n + n) : ℕ) := by
  obtain ⟨s, s1, s2, w624511⟩ := exists_linearIndependent ℝ (w812906 D x W)
  let e := (Module.Basis.mk w624511 (by rw [Subtype.range_coe, s2]; exact h)).indexEquiv (Pi.basisFun ℝ (Fin D.n))
  choose a p using fun i => (s1 (e.symm i).2).1
  have q : (of a).map (Int.cast : ℤ → ℝ) = of fun i => (e.symm i).1 := Matrix.ext fun i j => (Rat.cast_intCast _).symm.trans (congrFun (p i) j)
  have u := w955569 ⟨_, (Int.cast_det (of a)).symm⟩ ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1
    (q ▸ w624511.comp _ e.symm.injective))).ne_zero
  have b := w657858 l (T := W) (by exact_mod_cast t) (A := (of a).map (Int.cast : ℤ → ℝ) * (w825663 D.L ℝ * ((of a).map (Int.cast : ℤ → ℝ))ᵀ))
    fun i j => abs_le_of_sq_le_sq' (by
      rw [q, sq (W : ℝ)]
      exact ((w130284 m).w433707 _ _).trans (mul_le_mul (s1 (e.symm i).2).2 (s1 (e.symm j).2).2 ((w130284 m).w374192 _) W.cast_nonneg)) W.cast_nonneg |> abs_le.2
  rw [det_mul, det_mul, det_transpose, mul_left_comm, ← sq, abs_mul, ← w389470, abs_sq] at b
  exact_mod_cast (show ((|(w825663 D.L ℤ).det| : ℤ) : ℝ) ≤ _ from (Int.cast_abs.le.trans (le_mul_of_one_le_right (abs_nonneg _) u)).trans b)
theorem w582664 (w : w264673) (n : ℕ) : ∃ c, ∀ D W x, v364617 n W D → w739545 D W x → ∃ P, w676976 D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := w848862 w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.v224196
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (w487574 this (Nat.le_succ _)))
theorem w620905 {P : w473129 D.n} (s : w676976 D x P T) : ⊤ ≤ span ℝ (w812906 D x T) :=
  (w007793 P).span_eq.ge.trans (span_mono (Set.range_subset_iff.2 fun i => ⟨w386199 i, s.2.2 i⟩))
theorem w389279 (t : (2 : ℝ) ≤ W) (c : ℕ) : (W : ℝ) ≤ (W ^ (c + 1)) ^ 1 := by rw [pow_one]; exact le_self_pow₀ (by linarith) c.succ_ne_zero
theorem w830975 (w : w264673) (z : w047011) (n : ℕ) : ∃ c, ∀ D W x (S : Set _), v364617 n W D → x ∈ D.X → S ⊆ w812906 D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → w467740 D (W ^ c) x := by
  obtain ⟨c, w⟩ := w582664 w n
  obtain ⟨c1, w617143⟩ := v569334 z n 1
  obtain ⟨c2, w020316⟩ := v569334 z n c1
  refine ⟨(n + 1) * ((c + 1) * c2 + 1), fun D W x S o m s k h => ?_⟩
  have C := w130284 m
  have w247127 := Nat.le_self_pow n.succ_ne_zero W
  have w456816 : w739545 D (W ^ (n + 1)) x := w717044 o.1 o.v224196 m (span_mono s h) (by exact_mod_cast w487574 o.v224196 n.le_succ)
  replace o := o.mono w247127
  replace s := s.trans (w086630 (Nat.cast_le.2 w247127))
  rw [pow_mul]
  generalize W ^ (n + 1) = W at o s w456816
  obtain ⟨P, B⟩ := w D W x o w456816
  have t := B.2.1
  obtain ⟨u, w456038⟩ := w617143 D x P _ S (fun a => N.A.ad a.1) o.1 B fun a i => ⟨w274503 (s a.2).1 (w386199 i), (C.v840495 _ _).trans
    (w052607 t ((s a.2).2.trans (w389279 o.v224196 c)) (B.v122109 i) (C.w374192 _))⟩
  obtain ⟨v, w475049⟩ := w020316 D x P _ _ (fun j => N.A.ad (u j)) o.1 B fun j i => ⟨w274503 (w456038.1 j).1 (w386199 i), (C.v840495 _ _).trans
    (w052607 t (w456038.1 j).2.1 (B.v122109 i) (C.w374192 _))⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ (w295602 D.n ℝ), ∀ a, a ∈ V ↔ ∀ j, N.A.ad (u j) a = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (u j)), fun u => by simp only [mem_iInf, LinearMap.mem_ker]⟩
  have a0 : ∀ {a : w295602 D.n ℝ} {s : Set (w295602 D.n ℝ)}, (∀ b ∈ s, ⁅b, a⁆ = 0) → ∀ b ∈ span ℝ s, ⁅a, b⁆ = 0 := fun {a _} q =>
    (span_le (p := LinearMap.ker (N.A.ad a))).2 fun b r => v940888 (q b r)
  have a1 : ∀ a ∈ V, ∀ b : w295602 D.n ℝ, (∀ s ∈ S, ⁅s, b⁆ = 0) → ⁅a, b⁆ = 0 := fun a p b q =>
    a0 (Set.forall_mem_range.2 ((hV a).1 p)) b (w456038.2.1 b fun s => q s s.2)
  have w273546 : ∀ a ∈ V, ⁅x, a⁆ = 0 := fun a p => v940888 (a1 a p x fun s q => a0 (fun b r => k b r s q) x h)
  have a2 : ∀ a ∈ N.w931005.w582664 V, ∀ b ∈ N.w931005.w582664 V, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((w412362 a b).symm.trans (a1 _ p _ fun s r => v940888 (a1 _ q s fun s' r' => k s' r' s r))) i)
  have a3 : D.w668408 (N.w931005.w582664 V) x := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := w475049.1 j
    rw [← r] at q ⊢
    exact w663332 ((hV _).2 q)) (w475049.2.1 x fun j => a0 (fun b r => (w456038.1 j).2.2 ⟨b, r⟩) x h)⟩
  obtain ⟨N, n0, n1, q⟩ := w475049.2.2 fun a p b => C.w562895 (by rw [w139089 (w273546 a ((hV a).2 p)), b, neg_zero])
  refine ⟨w526998 w456816 (Nat.le_self_pow (Nat.succ_ne_zero _) _), ?_, N, by
    exact_mod_cast n1.trans ((pow_mul _ _ _).ge.trans (w487574 o.v224196 (Nat.le_succ _))), _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0,
    fun a => (q a).imp fun b r => ⟨(hV _).2 r.1, fun u p => ?_⟩⟩
  · rw [w063846.sd, w063846.w457948, finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := w769347 m a.2
    rw [show ad D.L ℝ x *ᵥ u = 0 from w273546 u (w934931.2 (fun _ p => (sInf_le a3.2 : D.v804134 x ≤ _) p) a.1), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  have := r.2 _ ((hV _).1 p)
  rw [show (N : ℝ) • w283547 a - w283547 b = w729349 ((N : ℚ) • w684624 a - w684624 b) from funext fun i => by simp [w729349, w684624]] at this
  exact Rat.cast_eq_zero.1 ((v286093.w330584 _ _).symm.trans this)
theorem w042057 (m : x ∈ D.X) {u v : w295602 D.n ℝ} (h : 𝐐[D, x] (u - v) v = 0) : 𝐐[D, x] v v ≤ 𝐐[D, x] u u := by
  have := (w130284 m).w374192 (u - v)
  simp only [map_sub, LinearMap.sub_apply, (w130284 m).w705123 v u] at h this
  linarith
theorem w500071 (w : w264673) (z : w047011) (n : ℕ) : ∃ c, ∀ D W x l, v364617 n W D → w467740 D W x → D.v463352 D l → w921278 W l → w039537 l x = x →
    ∃ S ⊆ w812906 D x (W ^ c), (∀ a ∈ S, w039537 l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := w582664 w n
  obtain ⟨c1, w617143⟩ := v569334 z n 3
  obtain ⟨c2, w020316⟩ := v569334 z n (c1 + 4)
  refine ⟨(c + 1) * c2, fun D W x l o ⟨w456816, s0, N, n1, U, u1, w780697, n0, w991243⟩ i ⟨q, q0, w087246, w807418⟩ e => ?_⟩
  obtain ⟨P, B⟩ := w D W x o w456816
  have t := B.2.1
  have C := w130284 w456816.1
  have w273546 : ∀ a ∈ w398963 U, ⁅x, a⁆ = 0 := fun a p => (finrank_eq_zero.1 ((w396689 (w115923 (w958473 w456816.1))).trans (congrArg (2 * ·) s0))).le
    ⟨w359305 (fun a p b q => w663332 (w780697 a p b q)) x u1.2.2 a p, a, rfl⟩
  choose b w747348 w583709 using fun i => w991243 (P.1ᵀ i)
  replace w583709 : ∀ i, ∀ a ∈ w398963 U, w374330 D ((N : ℝ) • w007793 P i - w283547 (b i)) a = 0 := fun i a p => by
    rw [w011331, show (N : ℝ) • w283547 _ - w283547 (b i) = w729349 ((N : ℚ) • w684624 (P.1ᵀ i) - w684624 (b i)) from funext fun i => by simp [w729349, w684624]]
    exact w630102 (w583709 i) a p
  have w462446 : ∀ i j, ⁅w283547 (b i), w007793 P j⁆ ∈ w061356 D.n ∧ 𝐐[D, x] ⁅w283547 (b i), w007793 P j⁆ ⁅w283547 (b i), w007793 P j⁆ ≤ (W ^ (c + 1)) ^ (3 + 1) := fun i j =>
    ⟨w274503 (w172850 _) (w386199 j), (C.v840495 _ _).trans (w052607 t ((w042057 w456816.1 ((w139089 (w273546 _ (w663332 (w747348 i)))).trans (neg_eq_zero.2
      (w583709 i _ (w663332 (w747348 i)))))).trans ((w857025 _ _).trans_le (w052607 t (w977868 t N.cast_nonneg ((Nat.cast_le.2 n1).trans (w389279 o.v224196 c)))
      (B.v122109 i) (C.w374192 _)))) (B.v122109 j) (C.w374192 _))⟩
  have hx : (N : ℝ) • x = ∑ i, (w007793 P).repr x i • w283547 (b i) := sub_eq_zero.1 (w585499 (w115923 u1) _ (sub_mem (smul_mem _ _ u1.2.2)
    (sum_mem fun i _ => smul_mem _ _ (w663332 (w747348 i)))) fun a p => by
      nth_rw 1 [← (w007793 P).sum_repr x]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (w583709 i a p))
  obtain ⟨u, w456038⟩ := w617143 D x P _ _ (fun i => w581521.N.A.ad (w283547 (b i))) o.1 B w462446
  obtain ⟨v, v1, v2, -⟩ := w020316 D x P _ _ (fun j : Option (Fin D.n ⊕ Fin D.n) => j.elim ((q : ℝ) • ((w093127 l).mulVecLin - LinearMap.id))
    fun j => w581521.N.A.ad (j.elim u fun i => w283547 (b i))) o.1 B (by
    rintro (_ | j | j) k
    · show (q : ℝ) • (w093127 l *ᵥ w007793 P k - w007793 P k) ∈ _ ∧ 𝐐[D, x] ((q : ℝ) • (w093127 l *ᵥ w007793 P k - w007793 P k)) ((q : ℝ) • _) ≤ _
      have := w187285 (w873925 i).1 x (w007793 P k) (w007793 P k)
      have a := w533347 t (B.v122109 k) (B.v122109 k)
      rw [show w093127 l *ᵥ x = x from e] at this
      exact ⟨smul_sub (q : ℝ) _ (w007793 P k) ▸ sub_mem (w627196 w807418 (w386199 k)) (w675554 ⟨q, rfl⟩ (w386199 k)), (w857025 _ _).trans_le
        ((w052607 t (w977868 t q.cast_nonneg ((Nat.cast_le.2 w087246).trans (w389279 o.v224196 c))) ((C.w011492 _ _).trans
          (by linarith [w533347 t a a] : _ ≤ ((W : ℝ) ^ (c + 1)) ^ (1 + 1 + 1))) (C.w374192 _)).trans (w487574 t (by omega)))⟩
    exacts [⟨w274503 (w456038.1 j).1 (w386199 k), ((C.v840495 _ _).trans (w052607 t (w456038.1 j).2.1 (B.v122109 k) (C.w374192 _))).trans (w487574 t (by omega))⟩,
      ⟨(w462446 j k).1, (w462446 j k).2.trans (w487574 t (by omega))⟩])
  refine ⟨_, Set.range_subset_iff.2 fun j => ⟨(v1 j).1, pow_mul (W : ℝ) _ _ ▸ (v1 j).2.1⟩, Set.forall_mem_range.2 fun j => ⟨sub_eq_zero.1
    ((smul_eq_zero_iff_right (Nat.cast_ne_zero.2 q0.ne' : (q : ℝ) ≠ 0)).1 ((v1 j).2.2 none)), Set.forall_mem_range.2 fun k =>
    (span_le (p := LinearMap.ker (w581521.N.A.ad (v j)))).2 (Set.range_subset_iff.2 fun i => v940888 ((v1 j).2.2 (some (.inl i))))
      (w456038.2.1 _ fun i => (v1 k).2.2 (some (.inr i)))⟩, v2 x ?_⟩
  rintro (_ | j | j)
  · exact smul_eq_zero_of_right (q : ℝ) (sub_eq_zero.2 e)
  · refine (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 n0.ne' : (N : ℝ) ≠ 0)).1 ((lie_smul _ (u j) x).symm.trans ?_)
    rw [hx, lie_sum]
    exact Finset.sum_eq_zero fun i _ => (lie_smul _ _ _).trans (smul_eq_zero_of_right _ (v940888 ((w456038.1 j).2.2 i)))
  exact v940888 (w273546 _ (w663332 (w747348 j)))

end w581521.w569026.w449706
