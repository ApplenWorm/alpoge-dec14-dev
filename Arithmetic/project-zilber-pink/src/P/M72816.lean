import P.M06523
import P.M89270
import P.M83632
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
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
theorem w869685 (w : w349292) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 10) w399838.w930260.w943200 fun c => ∀ D W x, v364617 n W D → w739545 D W x → ∃ P, w676976 D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := w567038 w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.v224196
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (w487574 this (Nat.le_succ _)))
theorem w845391 (w : w349292) (z : w017897) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 11) w399838.w930260.w943200 fun c => ∀ D W x (S : Set _), v364617 n W D → x ∈ D.X → S ⊆ w812906 D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → w467740 D (W ^ c) x := by
  obtain ⟨c, w⟩ := w869685 w n
  obtain ⟨c1, w617143⟩ := w271901 z n 1
  obtain ⟨c2, w020316⟩ := w271901 z n c1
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
theorem w896005 (w : w349292) (z : w017897) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 11) w399838.w930260.w943200 fun c => ∀ D W x l, v364617 n W D → w467740 D W x → D.v463352 D l → w921278 W l → w039537 l x = x →
    ∃ S ⊆ w812906 D x (W ^ c), (∀ a ∈ S, w039537 l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := w869685 w n
  obtain ⟨c1, w617143⟩ := w271901 z n 3
  obtain ⟨c2, w020316⟩ := w271901 z n (c1 + 4)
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
