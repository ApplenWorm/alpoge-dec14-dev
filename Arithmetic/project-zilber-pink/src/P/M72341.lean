import P.M23888
import P.M89270
import P.M83632
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545)
open N.A (w553413 w857025)
open N.w931005 (w374330 v401834)
open scoped N.w931005
theorem w504849 (w : w349292) (z : w017897) : w278842 (w185926 := (w399838.w930260.v836415 11)) (Sₜ := w399838.w930260.w632472.top) fun c D X => ∀ (B : ℕ) (α : Fin 2 → w427199 D.n ℚ) x, 0 < B → (∀ i, D.v463352 D (α i) ∧ w921278 B (α i) ∧
    w039537 (α i) x = x) → w739545 D B x → ∃ v a : Fin D.n → w295602 D.n ℤ, (∀ j, (∀ i, w093127 (α i) *ᵥ w283547 (v j) = w283547 (v j) ∧
      w093127 (α i) *ᵥ w283547 (a j) = w283547 (a j)) ∧ w770535 D x (w283547 (a j)) ≤ (X + B + 2) ^ c) ∧ ∀ u, (∀ i, w093127 (α i) *ᵥ u = u) →
        (∀ j, ad D.L ℝ u *ᵥ w283547 (a j) = 0) ∧ ((∀ j, ad D.L ℝ (w283547 (v j)) *ᵥ u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => w283547 (a j))) := fun n => by
  obtain ⟨c, w⟩ := w567038 w n
  obtain ⟨c1, w617143⟩ := w271901 z n 4
  obtain ⟨c2, w020316⟩ := w271901 z n (4 + c1)
  refine ⟨c * c2, fun D X l s d B α x w858269 h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have w747348 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 w858269
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  rw [pow_mul]
  generalize (X + B + 2 : ℝ) ^ c = T at S tb ⊢
  have t := S.2.1
  have C := w130284 S.1
  choose q q0 w087246 w807418 using fun i => (h i).2.1
  let A : Fin 2 → w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ := fun i => (q i : ℝ) • ((w093127 (α i)).mulVecLin - LinearMap.id)
  have fx : ∀ i u, A i u = 0 ↔ w093127 (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (w093127 (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  have sz : ∀ i j, A i (w007793 P j) ∈ w061356 D.n ∧ w553413 (w374330 D) (v401834 D x) (A i (w007793 P j)) (A i (w007793 P j)) ≤ T ^ (4 + 1) := fun i j => by
    show (q i : ℝ) • (w093127 (α i) *ᵥ w007793 P j - w007793 P j) ∈ _ ∧ w553413 (w374330 D) (v401834 D x) ((q i : ℝ) • (w093127 (α i) *ᵥ w007793 P j - w007793 P j)) ((q i : ℝ) • _) ≤ _
    have := w187285 (w873925 (h i).1).1 x (w007793 P j) (w007793 P j)
    have a := w533347 t (S.v122109 j) (S.v122109 j)
    rw [show w093127 (α i) *ᵥ x = x from (h i).2.2] at this
    exact ⟨smul_sub (q i : ℝ) _ (w007793 P j) ▸ sub_mem (w627196 (w807418 i) (w386199 j)) (w675554 ⟨q i, rfl⟩ (w386199 j)), (w857025 _ _).trans_le
      ((w052607 t (w977868 t (q i).cast_nonneg ((Nat.cast_le.2 (w087246 i)).trans tb)) ((C.w011492 _ _).trans
        (by linarith [w533347 t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.w374192 _)).trans (w487574 t (by omega)))⟩
  obtain ⟨v, v1, v2, -⟩ := w617143 D x P T _ A l S sz
  obtain ⟨a, a1, a2, -⟩ := w020316 D x P T _ (Sum.elim A fun j => N.A.ad (v j)) l S (Sum.forall.2
    ⟨fun i j => ⟨(sz i j).1, (sz i j).2.trans (w487574 t (by omega))⟩, fun j i => ⟨w274503 (v1 j).1 (w386199 i),
      (C.v840495 _ _).trans ((w052607 t (v1 j).2.1 (S.v122109 i) (C.w374192 _)).trans (w487574 t (by omega)))⟩⟩)
  choose v' w573381 using fun j => (v1 j).1
  choose a' ha using fun j => (a1 j).1
  obtain rfl : (fun j => w283547 (v' j)) = v := funext w573381
  obtain rfl : (fun j => w283547 (a' j)) = a := funext ha
  refine ⟨v', a', fun j => ⟨fun i => ⟨(fx _ _).1 ((v1 j).2.2 i), (fx _ _).1 ((a1 j).2.2 (.inl i))⟩, (w564210 _ _).trans_le (a1 j).2.1⟩,
    fun u f => ⟨fun j => ?_, fun p => a2 u (Sum.forall.2 ⟨fun i => (fx i u).2 (f i), p⟩)⟩⟩
  rw [w605519, neg_eq_zero]
  refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (w283547 (a' j))).mulVecLin)).2 ?_ (v2 u fun i => (fx i u).2 (f i))
  rintro _ ⟨i, rfl⟩
  exact (w605519 _ _).trans (neg_eq_zero.2 ((a1 j).2.2 (.inr i)))
end w581521.w926680.U
