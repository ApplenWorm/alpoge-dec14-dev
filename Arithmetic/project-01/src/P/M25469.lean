import P.M89954
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace w456828.B
open MvPolynomial w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v126221 Z
open w439130.V (v294081)
open Fintype (card)
namespace Z
theorem w103022 {τ A : Type} [CommRing A] (t : τ → A) (i : τ) : w854558 2 t (t i) :=
  ⟨X none - X (some i), sub_ne_zero.2 (X_injective.ne (by simp)), w053666 (w034423 _) (w034423 _), by simp⟩
theorem w179757 {τ A B : Type} [Finite τ] [CommRing A] [CommRing B] (f : A →+* B) {g} {t : τ → A} {a} (h : w854558 g t a) :
    w854558 g (f ∘ t) (f a) := let ⟨H, a, b, c⟩ := h; ⟨H, a, b, by rw [← w320933, ← w468006, c, map_zero]⟩
variable {F K ι π : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Fintype ι] [Fintype π] {S : Finset ι} {g G : ℕ}
theorem lift (x₀ : ι ⊕ π → F) (ρ : ι → MvPolynomial (Option S) ℤ)
    (r : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (ρ i) = 0)
    (d : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (pderiv none (ρ i)) ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι ⊕ π → K) (z : v294081 K F), v547350 z ∧ (∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) ∧
      (∀ i ∉ S, aeval (fun o : Option S => o.elim (x (.inl i)) fun t : S => x (.inl t)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id) := by
  classical
  have w582664 : ∀ (p : Empty → F) (f : Option S → ι ⊕ π) P, subst p (rename (.inr ∘ f) P) = aeval (fun o => X (f o)) P :=
    fun p f P => aeval_rename _ _ _
  obtain ⟨K, _, inst, x, z, lc, -, v, s, i, -⟩ := w953842 ℚ F Empty (ι ⊕ π) ⟨⊤, (Rat.castHom F).comp (Subring.subtype _)⟩ Empty.elim
    (S.disjSum Finset.univ) (Sum.elim (fun i => rename (.inr ∘ fun o : Option S => .inl (o.elim i Subtype.val)) (ρ i)) 0) x₀
    (fun k => k.elim) Subfield.closure_univ (by
      refine ⟨?_, fun v p q => funext fun i => if m : i ∈ S.disjSum Finset.univ then p i m else ?_⟩
      · rintro (i | i) m
        · simp only [Sum.elim_inl, w582664, w431895]
          exact (congrArg (aeval · (ρ i)) (w320933 (x₀ ∘ .inl) i Subtype.val)).trans (r i)
        · simp at m
      · rcases i with i | i
        · have := q _ m
          simp only [Sum.elim_inl, w582664] at this
          exact v508129 S x₀ v i _ (d i) p this
        · simp at m)
  have := algebraRat.charZero K
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  refine ⟨K, _, this, x, z, lc, v, fun i m => ?_, i.comp (fun t : S ⊕ π => ⟨Sum.map Subtype.val id t, by rcases t with t | t <;> simp⟩)
    fun _ _ h => Subtype.val_injective.sumMap Function.injective_id (congrArg Subtype.val h)⟩
  have := s (.inl i) (by simpa using m)
  simp only [Sum.elim_inl, aeval_rename] at this
  exact (congrArg (aeval · (ρ i)) (w320933 (x ∘ .inl) i Subtype.val)).symm.trans this
theorem w946645 {x : ι → K} {x₀ : ι → F} {z : v294081 K F} (lc : v547350 z) (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) {ε : π → ι}
    (w417289 : w889322 G (x ∘ ε) x) (e : ¬ w536890 (T 8 G) (x₀ ∘ ε)) {a} (h : w913216 G x a) : a ∈ z.A := by
  obtain ⟨p, q, -, w810407, n, o⟩ := h
  let x' : ι → z.A := fun i => ⟨x i, (v i).1⟩
  have w636913 : ∀ P : MvPolynomial ι ℤ, ((aeval x' P : z.A) : K) = aeval x P := fun P => w468006 z.A.subtype x' P
  have w161593 : ∀ a : z.A, z.val a = z.φ a := fun a => dif_pos a.2
  obtain ⟨μ, m0, w841755, w470490⟩ := v784864 K _ _ G _ x (aeval x q) w417289 ⟨q, 1, w810407, w747348, by simp, by simp⟩
  rw [← inv_mul_cancel_left₀ n a, o, ← w636913 p]
  rw [← w636913 q] at n w470490 ⊢
  refine mul_mem (lc _ (aeval x' q).2 fun h => e ?_) (aeval x' p).2
  obtain ⟨j, w271445, w732350⟩ := w926000 z.φ (t := x' ∘ ε) m0 n w470490 ((w161593 _).symm.trans h)
  exact ⟨_, w271445, w122795 w841755 j, by rwa [show x₀ ∘ ε = z.φ ∘ x' ∘ ε from funext fun t => (v _).2.symm.trans (w161593 (x' _))]⟩
theorem push {L : Type} [Field L] (φ : K →+* L) (z : v294081 K F) : ∃ z' : v294081 L F, ∀ a ∈ z.A, φ a ∈ z'.A ∧ z'.val (φ a) = z.val a := by
  refine ⟨⟨z.A.map φ, z.φ.comp (z.A.equivMapOfInjective φ φ.injective).symm.toRingHom⟩, fun a m => ⟨⟨a, m, rfl⟩, ?_⟩⟩
  unfold v294081.val
  rw [dif_pos ⟨a, m, rfl⟩, dif_pos m]
  exact congrArg z.φ ((z.A.equivMapOfInjective φ φ.injective).symm_apply_apply ⟨a, m⟩)
theorem w002935 {x : ι ⊕ π → K} (i : AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id)) (c : 2 * (card ι + card π) ≤ g) (l : 2 ≤ g)
    (A : ∀ i, w854558 g (fun t : S => x (.inl t)) (x (.inl i))) : w889322 g (x ∘ Sum.map (Subtype.val : S → ι) id) x := by
  have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
  refine ⟨i, by rw [Fintype.card_sum, Fintype.card_sum]; omega, ?_⟩
  rintro (i | p)
  · obtain ⟨H, a, b, c⟩ := A i
    exact w336717 (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
      ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ le_rfl
  · exact w979580 (w103022 (x ∘ Sum.map (Subtype.val : S → ι) id) (.inr p)) l
end Z
theorem w464948 (w051283 : w587167) : v824674 := by
  intro F ι π _ _ _ _ c S y k G hk hG a e
  classical
  have w122443 := w433651 2 k
  have w067630 : 65536 ≤ T 2 k := w896229 2 k
  choose ρ b r d using fun i => w051283 F S _ (c i) k (fun h => e (w336717 Sum.inl_injective h (w718892 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ := lift (Sum.elim c y) ρ r d
  have E : ∀ {A : Type} (x : ι ⊕ π → A), Sum.elim (fun t : S => (x ∘ .inl) t) (x ∘ .inr) = x ∘ Sum.map (Subtype.val : S → ι) id :=
    fun x => funext (by rintro (_ | _) <;> rfl)
  have h2 : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have A : ∀ i, w854558 (T 2 k) (fun t : S => x (.inl t)) (x (.inl i)) := fun i => if m : i ∈ S then
    w979580 (w103022 (fun t : S => x (.inl t)) ⟨i, m⟩) (by omega) else ⟨ρ i, fun o => d i (by simp [o]),
      w236634 (b i) (w560616 1 1 (Le.mul (j := 0) (.v570375 h2) (.v570375 (w433651 1 k)))), s i m⟩
  obtain ⟨L, _, _, _, φ, -⟩ := w884758 K
  obtain ⟨z', hz⟩ := push φ z
  have w569478 := fun i => (hz _ (v i).1).2.trans (v i).2
  refine ⟨⟨L, (φ ∘ x) ∘ .inl, (φ ∘ x) ∘ .inr, z', ?_, fun i => w179757 φ (A i),
    ⟨fun i => w569478 (.inl i), fun p => w569478 (.inr p)⟩, ?_⟩⟩ <;> rw [Sum.elim_comp_inl_inr]
  · rw [E]
    exact w002935 (w576049 φ i) (by omega) (by omega) fun i => w179757 φ (A i)
  · rintro a ⟨p, q, bp, w810407, n, o⟩
    rw [← w468006, ← w468006] at o
    rw [← w468006] at n
    rw [← inv_mul_cancel_left₀ n a, o, ← map_inv₀, ← map_mul]
    rw [map_ne_zero] at n
    exact (hz _ (w946645 lc v (w002935 i (by omega) (by omega) fun i => w979580 (A i) hG)
      (fun h => e (w979580 ((E (Sum.elim c y)).symm ▸ h :) (w459084 (by omega) le_rfl))) ⟨p, q, bp, w810407, n, mul_inv_cancel_left₀ n _⟩)).1

end w456828.B
