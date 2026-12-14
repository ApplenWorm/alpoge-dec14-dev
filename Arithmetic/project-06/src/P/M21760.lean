module
public import P.M03396

@[expose] public section

noncomputable section
namespace w439130.V.w874488
open w351061 NumberField MvPolynomial w439130.V.w874488.v798222

theorem w157647 : w311242 := by
  classical
  intro P m k N f hf C
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (funext h)
  obtain ⟨j₀, w095346⟩ := P.proper
  obtain ⟨Lr, hLr⟩ := w703703 C.r
  obtain ⟨w859874, hLc⟩ := w703703 fun q : Fin C.w497879 × Fin N × Fin C.w982453 => C.c q.1 q.2.1 q.2.2
  let e := (Fintype.equivFin
    {q : Fin C.w497879 × Fin C.w982453 × Fin m // P.w965591 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.w497879 × Fin C.w982453 × Fin m) ⊕ (Fin C.w497879 × Fin C.w982453 × Fin m)) ⊕
      ((Fin C.w497879 × Fin C.w982453 × Fin m × Fin P.n) ⊕ (Fin C.w497879 × Fin C.w982453 × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.w965591 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.w965591 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.w497879 * C.w982453 * Lr * w859874 + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => (C.unit _ _ _ i).1,
    fun a => (e a).2, ?_⟩
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have w513829 : ∀ t a l, P.w965591 (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.w965591 (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (v122144 z (hf i₀) hfi hi₀).2
  choose w001921 w020604 w295084 hbF huF using fun w : FinitePlace F =>
    w792380 P C z hx hxi hf w513829 hu hui hy (R := C.den * (C.w497879 * C.w982453 * Lr * w859874 + 1))
      (Dvd.intro _ rfl) w
  choose w204303 aI w249795 w577920 using fun w : InfinitePlace F =>
    w181948 P C z hx hxi hf w513829 hy (R := C.den * (C.w497879 * C.w982453 * Lr * w859874 + 1)) w
      (fun t ξ hξ => hLr t F w ξ hξ) (fun t i a ξ hξ => hLc (t, i, a) F w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (v122144 z (w513829 _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (v122144 z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(w204303 w, aI w, l), w249795 w l⟩, fun l w => e.symm ⟨(w001921 w, w020604 w, l), w295084 w l⟩, ?_, ?_, ?_⟩
  · rw [← (w921950 z P.x hx (P.g j₀)).2]
    exact (v122144 z (w921950 z P.x hx (P.g j₀)).1 hgi w095346).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using w577920 w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end w439130.V.w874488
