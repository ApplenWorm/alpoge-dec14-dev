import P.M32477
import P.M88632

set_option autoImplicit false
open MvPolynomial w675311.D.w239012

namespace w675311.D

theorem w919177 : w591775 → w115979 := by
  classical
  intro _ μ ι K _ _ _ s a ψ Γ T ⟨⟨e, he⟩, d, w113447⟩ fg E _ _ p x τ top w384715
  have w521630 : ∀ (L : Type) [Field L] [CharZero L] (y : ι → L) γ P, eval γ (G a y P) = aeval (w754151 a γ y) P := fun L _ _ => ev a
  obtain ⟨q, u, w, u0, w247127, w187560, w379032⟩ := w384715 K (insert 2⁻¹ T) fg
  by_cases st : ∀ P, aeval x P = 0 → G a x P = 0
  swap
  · obtain ⟨P, p0, n⟩ := not_forall₂.1 st
    obtain ⟨β, n⟩ := ne_zero_iff.1 n
    refine ⟨(w507285 a P).coeff β, u, fun i => w (.inl i), by rw [map_mul, ← co]; exact mul_ne_zero n u0, w247127,
      Set.finite_empty.subset fun v ⟨S, o, sl, y, m, h, _⟩ => h ?_⟩
    rw [map_mul, ← co, v279909 d (R := G a y P) fun γ k => (w521630 K y _ P).trans (sl _ ((o.1 y m).1 γ k) P p0)]
    exact zero_mul _
  refine ⟨1, u, fun i => w (.inl i), by rwa [one_mul], w247127, (w379032.image (· ∘ Sum.inl)).subset fun v ⟨S, o, sl, y, m, h, w573381⟩ =>
    ⟨fun i => aeval y (w i) / aeval y u, fun O t => ?_, (funext w573381).symm⟩⟩
  rw [one_mul] at h
  obtain ⟨y', m', g'⟩ := o.2 O fun c k => t c (Finset.mem_insert_of_mem k)
  obtain ⟨l, hl⟩ := g'.2
  have w702372 : aeval x (ψ l) ≠ 0 := fun z => by
    rw [sl y' m' _ z, map_zero] at hl
    exact zero_ne_one hl
  obtain ⟨q', u', w', a0, a1, -, a2⟩ := w384715 E (insert 2⁻¹ ({aeval x (ψ l), (aeval x (ψ l))⁻¹} ∪ Finset.univ.image x))
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, top]⟩
  have w136914 := fun i => low he top st (Set.forall_mem_range.2 fun b => ⟨w' (.inl b), u', a0, a1 b, fin he d a0 (a2.image (· (.inl b))) fun γ k n =>
    ⟨fun i => eval (Rat.cast ∘ γ) (G a x (w' i)) / eval (Rat.cast ∘ γ) (G a x u'), fun O t => by
      have w296434 : ∀ i, x i ∈ O := fun i => t _ (by simp)
      simp only [w521630] at n ⊢
      refine ⟨_, fun P z => (w521630 E x _ P).symm.trans ((congrArg _ (st P z)).trans (map_zero _)), n, w113447 E O x (t _ (Finset.mem_insert_self _ _)) ⟨w296434, l, ?_⟩ γ k,
        fun i => (mul_div_cancel₀ _ n).symm⟩
      have w747348 := (O.valuation_le_one_iff _).2 (t (aeval x (ψ l))⁻¹ (by simp))
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 w702372))] at w747348
      exact ((O.valuation_le_one_iff _).2 (t _ (by simp))).antisymm w747348, rfl⟩⟩) u0 (w187560 i)
  obtain ⟨γ₀, e₀⟩ := (o.1 y' m').2 y m
  obtain ⟨γ, k, n⟩ := not_forall₂.1 (mt (v279909 d (R := G a y' u)) fun z => h (by rw [e₀, ← w521630, z, map_zero]))
  rw [w521630] at n
  have m₂ := (o.1 y' m').1 γ k
  refine ⟨_, sl _ m₂, n, w113447 K O y' (t _ (Finset.mem_insert_self _ _)) g' γ k, fun i => ?_⟩
  obtain ⟨γ₁, e₁⟩ := (o.1 y m).2 _ m₂
  have := congrArg (eval γ₁) ((w136914 i).v657442 a (sl y m))
  rw [map_mul, map_mul, eval_C, eval_C, w521630, w521630, ← e₁] at this
  beta_reduce
  rw [← mul_div_assoc, eq_div_iff h, mul_comm, this, mul_comm]

end w675311.D
