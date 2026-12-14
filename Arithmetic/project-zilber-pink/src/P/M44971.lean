import P.M99742

set_option autoImplicit false
namespace w581521.w441269.T
open Matrix Finset w581521.LT.R
attribute [-simp] zsmul_eq_mul

section
variable {r : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix (Fin r) σ ℤ} {o : σ} {y : σ → ℤ} {m : w719592 r}
theorem v791575 (h : y ⬝ᵥ y = 1) : ∃ k ε, (ε = 1 ∨ ε = -1) ∧ y = Pi.single k ε := by
  obtain ⟨k, -, n⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have p := (add_sum_erase _ (fun i => y i * y i) (mem_univ k)).trans h
  have q := fun i (_ : i ∈ univ.erase k) => mul_self_nonneg (y i)
  have := sum_nonneg q; have := mul_self_nonneg (y k)
  refine ⟨k, y k, mul_self_eq_one_iff.1 (by omega), funext fun i => (eq_or_ne i k).elim (fun e => by simp [e]) fun d => ?_⟩
  simpa [d] using (sum_eq_zero_iff_of_nonneg q).1 (by omega) i (by simp [d])
omit [DecidableEq σ] in
theorem w923013 : wt (M * Mᵀ) (M *ᵥ y) m = M *ᵥ (y - m ᵥ* M) := by rw [wt, mulVec_sub, ← vecMul_vecMul, vecMul_transpose]
omit [DecidableEq σ] in
theorem w053045.inj (h : w053045 (M * Mᵀ)) {m' : w719592 r} (e : y - m ᵥ* M = y - m' ᵥ* M) : m = m' := sub_eq_zero.1 (by_contra fun z =>
  (h.pos _ z).ne' (by rw [w303403, sub_vecMul, sub_right_injective e, sub_self, zero_dotProduct]))
theorem w053045.v821038 (h : w053045 (M * Mᵀ)) {col : Finset (Fin r)} (c : ∀ i j, i ≠ j → (M * Mᵀ) i j ≠ 0 → (i ∈ col ↔ j ∉ col))
    (z : M *ᵥ Pi.single o 1 ≠ 0) (d : ∀ m k ε, ε = 1 ∨ ε = -1 → Pi.single o 1 - m ᵥ* M = Pi.single k ε → (k = o ∧ ε = 1) ∨
      ∃ i, M i k * ε = -1) : ∃ s, w977970 (M * Mᵀ) (M *ᵥ Pi.single o 1) s col ∧
      ∀ m, m ∈ s ↔ ∃ k ε, (ε = 1 ∨ ε = -1) ∧ Pi.single o 1 - m ᵥ* M = Pi.single k ε := by
  have f : {m : w719592 r | ∃ k ε, (ε = 1 ∨ ε = -1) ∧ Pi.single o 1 - m ᵥ* M = Pi.single k ε}.Finite :=
    ((Set.finite_Icc (-1 : σ → ℤ) 1).preimage (f := fun m => Pi.single o 1 - m ᵥ* M) fun _ _ _ _ => h.inj).subset
      fun m ⟨k, ε, a, b⟩ => Set.mem_preimage.2 (b ▸ forall_and.1 fun i => by
        rcases a with rfl | rfl <;> by_cases q : i = k <;> simp [q])
  refine ⟨f.toFinset, ⟨h.sym, h.two, h.neg, h.pos, h.con, ⟨f.mem_toFinset.2 ⟨o, 1, by simp⟩, z⟩, fun m a i => ?_, fun m a i => ?_,
    fun m a n => ?_, c⟩, fun _ => f.mem_toFinset⟩ <;> obtain ⟨k, ε, a, b⟩ := f.mem_toFinset.1 a <;> rw [w923013, b]
  · refine f.mem_toFinset.2 (v791575 ?_)
    rw [add_vecMul, single_vecMul, ← sub_sub, b]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, show M.row i ⬝ᵥ M.row i = 2 from h.two i]
    rcases a with rfl | rfl <;> simp <;> ring
  · have := (single_le_sum (f := fun k => M i k * M i k) (fun _ _ => mul_self_nonneg _) (mem_univ k)).trans_eq (h.two i)
    rcases a with rfl | rfl <;> simpa using abs_le.2 ⟨by nlinarith, by nlinarith⟩
  exact ((d m k ε a b).resolve_left fun q => n (h.inj (b.trans (by simp [q])))).imp fun i q => by simpa using q
end

theorem w102497 {𝓜 : Set (w719592 8)} (h : w053045 CartanMatrix.E₈) (m : ∀ μ ∈ 𝓜, v327689 CartanMatrix.E₈ μ) (z : ∃ x ∈ 𝓜, x ≠ 0) :
    w442759 CartanMatrix.E₈ 𝓜 := let ⟨x, a, d⟩ := z; (d (h.nz (m x a) ⟨!![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4; 10, 15, 20, 30, 24, 18, 12, 6;
    8, 12, 16, 24, 20, 15, 10, 5;
    6, 9, 12, 18, 15, 12, 8, 4; 4, 6, 8, 12, 10, 8, 6, 3; 2, 3, 4, 6, 5, 4, 3, 2] *ᵥ x, by
      rw [mulVec_mulVec, sub_zero, show _ * _ = (1 : Matrix (Fin 8) (Fin 8) ℤ) by decide +kernel, one_mulVec]⟩)).elim
theorem w620480 {n : ℕ} (h : w053045 (CartanMatrix.B (n + 2))) : False := by
  simpa [CartanMatrix.B, Fin.ext_iff] using congrFun₂ h.sym ⟨n, by omega⟩ ⟨n + 1, by omega⟩
theorem w307683 {n : ℕ} (h : w053045 (CartanMatrix.C (n + 2))) : False := by
  have := congrFun₂ h.sym ⟨n, by omega⟩ ⟨n + 1, by omega⟩
  simp [CartanMatrix.C, Fin.ext_iff] at this
  omega
theorem w591327 {n : ℕ} {𝓜 : Set (w719592 (n + 2))} (h : w053045 (CartanMatrix.A (n + 2))) (m : ∀ μ ∈ 𝓜, v327689 (CartanMatrix.A (n + 2)) μ)
    (z : ∃ x ∈ 𝓜, x ≠ 0) : w442759 (CartanMatrix.A (n + 2)) 𝓜 := by
  refine ⟨.refl _, id, fun _ _ => ⟨0, by simp⟩, (Set.image_id _).symm ▸ (?_ : w189047 (CartanMatrix.A _) _)⟩
  let M : Matrix (Fin (n + 2)) (Fin (n + 3)) ℤ := of fun a => Pi.single a.castSucc 1 - Pi.single a.succ 1
  have e : CartanMatrix.A (n + 2) = M * Mᵀ := Matrix.ext fun a b => by
    change _ = (_ - _) ⬝ᵥ M b
    simp only [M, CartanMatrix.A, sub_dotProduct, single_dotProduct, of_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  have p : ∀ m k ε, Pi.single 0 1 - m ᵥ* M = Pi.single k ε → ε = 1 := fun m k ε a => by
    simpa [← dotProduct_mulVec, show M *ᵥ 1 = 0 from funext fun a => (sub_dotProduct _ _ _).trans (by simp)] using
      congrArg (· ⬝ᵥ 1) a.symm
  have t := h.triv h.con (z.imp fun x a => ⟨a.1, (Function.ne_iff.1 a.2).imp fun _ a => ⟨mem_univ _, a⟩⟩)
  have w : ∀ i, (M *ᵥ Pi.single 0 1) i = (if i.castSucc = 0 then 1 else 0) - if i.succ = 0 then 1 else 0 := fun i => by
    simp [M, Pi.single_apply, eq_comm]
  obtain ⟨s, s1, s2⟩ := (e ▸ h).v821038 (o := 0) (col := {i | i.1 % 2 = 0}) (fun i j d q => by
    simp only [← e, CartanMatrix.A, of_apply, d, if_false, mem_filter, mem_univ, true_and] at q ⊢
    split_ifs at q <;> omega) (fun q => by simpa [q] using w 0) fun m k ε _ a => k.eq_zero_or_eq_succ.imp (⟨·, p m k ε a⟩)
      (Exists.imp fun i q => by simp [q, p m k ε a, M, Pi.single_apply, Fin.ext_iff])
  rw [← e] at s1
  have z0 : Std (CartanMatrix.A (n + 2)) (M *ᵥ Pi.single 0 1) id 0 0 := fun i => by rw [wt, zero_vecMul, sub_zero]; exact w i
  refine ⟨_, s, _, _, ∅, fun _ => 0, s1, t, fun μ a => ⟨m μ a, ?_⟩, rfl, ⟨0, #{m ∈ s | Even (w875373 univ m + 0) ∧ wt _ _ m 0 = 1},
    card_pos.2 ⟨0, mem_filter.2 ⟨s1.z.1, by simp [w875373], z0 0⟩⟩, fun _ => ⟨mem_univ _, rfl⟩⟩, .inl ⟨rfl, rfl, by have := card_pos.2 ⟨0, s1.z.1⟩; simp [w875373]; omega⟩,
    fun _ => ⟨_, id, ∅, by rw [image_id]; exact t, ⟨rfl, by omega, fun _ => mem_univ _⟩, ⟨0, s1.z.1, by simp [w875373], z0⟩,
      by simp [w875373], fun _ _ u _ u' _ _ _ a b => congrArg (· ⬝ᵥ _) (sub_eq_zero.1 (by_contra fun q => (h.pos _ q).ne' ?_))⟩⟩
  · obtain ⟨u, b, l⟩ := s.exists_min_image (· ⬝ᵥ μ) ⟨0, s1.z.1⟩
    refine ⟨u ⬝ᵥ μ, fun _ u' b' _ => (eq_or_ne u' u).elim (fun q => .inl (q ▸ rfl)) fun d => ?_⟩
    have := l u' b'
    obtain ⟨k, ε, -, b⟩ := (s2 _).1 b
    obtain ⟨k', ε', -, b'⟩ := (s2 _).1 b'
    obtain rfl := p _ _ _ b
    obtain rfl := p _ _ _ b'
    have d : k ≠ k' := fun q => d ((e ▸ h).inj (b'.trans (q ▸ b.symm)))
    have := abs_le.1 (m μ a (u' - u) (w182967 (by rw [e, w303403, sub_vecMul, ← sub_sub_sub_cancel_left _ _ (Pi.single 0 1), b, b']; simp [d, d.symm])))
    rw [sub_dotProduct] at this
    omega
  rw [dotProduct_mulVec, sub_vecMul, sub_right_injective (funext fun i => (a i).trans (b i).symm : wt _ _ u = wt _ _ u'), sub_self,
    zero_dotProduct]

end w581521.w441269.T
