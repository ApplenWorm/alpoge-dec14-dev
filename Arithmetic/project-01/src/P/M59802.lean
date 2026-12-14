import P.M10298
import P.M59309
set_option autoImplicit false

namespace w249175.P.w195101
open Matrix
variable {ι T : Type} [Fintype ι] {y : T → ι → Q}
theorem mono (ne : ∀ a, y a ≠ 0) (S : Set T) {n m : ℕ} (h : n ≤ m) : w034899 m y S ⊆ w034899 n y S := by
  induction h with
  | refl => exact subset_rfl
  | @step m _ ih =>
    refine fun b hb => ih fun p hp => ?_
    obtain ⟨k, w450000⟩ := Function.ne_iff.1 (ne b)
    have a1 : (∑ w, p w • fun z : ι → Q => ∏ s, z (w s)) ∈ w366016.V Q ι m :=
      Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    have a2 : (fun z : ι → Q => z k) ∈ w366016.V Q ι 1 := Submodule.subset_span ⟨fun _ => k, funext fun z => by simp⟩
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 (w366016.w855191 a1 a2)
    have w942729 : ∀ z, q ⬝ᵥ v454453 (m + 1) z = (p ⬝ᵥ v454453 m z) * z k := fun z => by
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, dotProduct, v454453] using congrFun hq z
    exact (mul_eq_zero.1 ((w942729 _).symm.trans (hb q fun a ha => by rw [w942729, hp a ha, zero_mul]))).resolve_right w450000
variable [AddCommGroup T] {L : w403676 ι}
theorem v159054 (c : v176951 y L) (w : T) {e : ℕ} (p : w387038 e ι) {S : Set T} {b : T} (hb : b ∈ w034899 (2 * e) y S) :
    ((∀ a ∈ S, p ⬝ᵥ v454453 e (y (w + a)) = 0) → p ⬝ᵥ v454453 e (y (w + b)) = 0) ∧
      ((∀ a ∈ S, p ⬝ᵥ v454453 e (y (w - a)) = 0) → p ⬝ᵥ v454453 e (y (w - b)) = 0) := by
  choose t t0 ht using c.add w
  have q : ∀ r, (fun z => v008408 L (y w) z r) ∈ w366016.V Q ι 2 := fun r => by
    rw [show (fun z => v008408 L (y w) z r) = ∑ u, (L r u * v454453 2 (y w) u.1) • fun z : ι → Q => ∏ s, z (u.2 s) from funext fun z => by
      simp only [v008408, mulVec, dotProduct, w401430, v454453, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have key : ∀ (φ : T → T) (u : T → Q) (r : ι → ι × ι), u b ≠ 0 → (∀ a j, v008408 L (y w) (y a) (r j) = u a * y (φ a) j) →
      (∀ a ∈ S, p ⬝ᵥ v454453 e (y (φ a)) = 0) → p ⬝ᵥ v454453 e (y (φ b)) = 0 := fun φ u r u0 h hp => by
    obtain ⟨q', hq⟩ := w366016.comp (fun z j => v008408 L (y w) z (r j)) (fun j => q _) p
    have w942729 : ∀ a, q' ⬝ᵥ v454453 (2 * e) (y a) = u a ^ e * (p ⬝ᵥ v454453 e (y (φ a))) := fun a => (hq _).trans (by
      simp only [h, v454453, dotProduct, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum,
        mul_left_comm])
    exact (mul_eq_zero.1 ((w942729 b).symm.trans (hb q' fun a ha => by rw [w942729, hp a ha, mul_zero]))).resolve_left (pow_ne_zero e u0)
  obtain ⟨k, w450000⟩ := Function.ne_iff.1 (c.ne (w - b))
  obtain ⟨l, w702372⟩ := Function.ne_iff.1 (c.ne (w + b))
  exact ⟨key (w + ·) (fun a => t a * y (w - a) k) (·, k) (mul_ne_zero (t0 b) w450000) fun a j => (congrFun (ht a) _).trans (by
      simp only [Pi.smul_apply, w401430, smul_eq_mul]; ring),
    key (w - ·) (fun a => t a * y (w + a) l) (l, ·) (mul_ne_zero (t0 b) w702372) fun a j => (congrFun (ht a) _).trans (by
      simp only [Pi.smul_apply, w401430, smul_eq_mul]; ring)⟩
end w249175.P.w195101
open w249175 w249175.P.w195101 in
theorem w249175.P.w457624 : w249175.w296086 := by
  intro ι T _ _ y L Γ e c
  let Z : Set T := {z | ∀ a ∈ Γ, z + a ∈ w034899 (2 * e) y Γ}
  let H : AddSubgroup T :=
    { carrier := {g | ∀ z ∈ Z, z + g ∈ Z ∧ z - g ∈ Z}
      zero_mem' := fun z h => by simpa using h
      add_mem' := fun a b z h => by
        rw [← add_assoc, ← sub_sub]
        exact ⟨(b _ (a z h).1).1, (b _ (a z h).2).2⟩
      neg_mem' := fun a z h => by
        rw [← sub_eq_add_neg, sub_neg_eq_add]
        exact (a z h).symm }
  have z0 : (0 : T) ∈ Z := fun a m p h => by rw [zero_add]; exact h a m
  have le : Γ ≤ H := fun g m z h => ⟨fun a n => by rw [add_assoc]; exact h _ (Γ.add_mem m n),
    fun a n => by rw [sub_add_eq_add_sub, add_sub_assoc]; exact h _ (Γ.sub_mem n m)⟩
  have up : ∀ g ∈ H, g ∈ w034899 (2 * e) y Γ := fun g m => by simpa using (m 0 z0).1 0 Γ.zero_mem
  refine ⟨H, le, fun g m z h => ?_, fun g m n ne => ?_⟩
  · have m := mono c.ne _ (by omega : 2 * (2 * e) ≤ 4 * e) m
    refine ⟨fun a n p hp => ?_, fun a n p hp => ?_⟩
    · rw [add_right_comm]
      exact (v159054 c _ p m).1 fun b hb => by rw [add_right_comm]; exact (hb z h).1 a n p hp
    · rw [sub_add_eq_add_sub]
      exact (v159054 c _ p m).2 fun b hb => by rw [← sub_add_eq_add_sub]; exact (hb z h).2 a n p hp
  · refine Set.ext fun b => forall_congr' fun p => imp_congr_left ⟨fun h a ha => ?_, ?_⟩
    · have := (v159054 c g p (mono c.ne _ (by omega : 2 * n ≤ 2 * e) (up _ (H.sub_mem (le ha) m)))).1 fun a' h' => h _ ⟨a', h', add_comm _ _⟩
      rwa [add_sub_cancel] at this
    · rintro h _ ⟨a, ha, rfl⟩
      exact mono c.ne _ (by omega : n ≤ 2 * e) (up _ (H.add_mem (le ha) m)) p h
