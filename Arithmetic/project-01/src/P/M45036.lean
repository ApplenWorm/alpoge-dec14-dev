import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M10272
import P.M39144
import P.M34617
import P.M45770
import P.M70597

namespace w353565.H

open NumberField w217432 v790910 Matrix Complex
open w242173.K (V w529675 w421579 w385834 v159054 v749107 w502884 sym w443008 Cone v821038 ex w750543)
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' u : Matrix ν ν ℂ} {T : V ν →ₗ[ℝ] V ν} {N : ℕ}

theorem w111031 (s : w421579 Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : w750543 Ω (2 * k : ℕ) F) (h₃ : ∀ l, v159054 (2 * k : ℕ) (w502884 l) F = F)
    (h₄ : ∀ a, v166931 m a → F a = 0) : F = 0 :=
  w692870 s h₀ h₁ h₂ h₃ h₄

theorem w011720 (s : w421579 Ω) : Cone Set.univ (w242173.K.w619250 2 Ω) ∧
    w123946.w055914 Set.univ (fun _ : Unit => w242173.K.w619250 2 Ω) ∧ w133511 Set.univ (w242173.K.w619250 2 Ω) 4 := by
  refine ⟨⟨isOpen_univ, isPreconnected_univ, w957259 s, fun u _ => w183181 s u, (w362126 s).imp fun K k =>
    ⟨k.1, Set.subset_univ _, fun u _ => (k.2 u).imp fun x m => ⟨m.1, (w991203 s).2 m.2⟩⟩,
    fun u _ t c => s.w768222⟩, fun u _ u' _ h N hN => ?_, fun k r P a b => ?_⟩
  · obtain ⟨l, rfl⟩ := (w991203 s).1 (h ())
    filter_upwards [(continuous_sub_right (w443008 Ω (w502884 l))).continuousAt.preimage_mem_nhds
      (by rwa [add_sub_cancel_right])] with w m
    exact ⟨_, m, fun _ => (w991203 s).2 ⟨l, (sub_add_cancel _ _).symm⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.w937067 even_two two_ne_zero 0)
  obtain ⟨Q, hQ⟩ := s.w867373
  have f := fun a' => w321232 s ((a a').mul (MvPolynomial.isHomogeneous_X ℂ i))
  have := s.v815322 (k := 2 * (2 * (k + 1))) (by omega) (fun a => (f a).1) (fun a l => by
    rw [(f a).2, Even.neg_one_zpow (by push_cast; exact (even_two_mul _).mul_right _), one_smul])
    (Fintype.linearIndependent_iff.2 fun g e => Fintype.linearIndependent_iff.1 b g ?_)
  · simpa [← mul_assoc] using this
  have m : (∑ a, MvPolynomial.C (g a) * P a).IsHomogeneous k :=
    .sum _ _ _ fun j _ => (a j).C_mul _
  have z := not_not.1 fun n => w750543.v930846 s (w321232 s m).1
    (w321232 s (MvPolynomial.isHomogeneous_X ℂ i)).1 n (fun z => hi (by simpa using congrFun z 0))
    (funext fun y => by simpa [Finset.sum_mul, mul_assoc] using congrFun e y)
  funext ⟨u, _⟩
  obtain ⟨y, rfl⟩ := Q.surjective u
  obtain ⟨c, -, p⟩ := w450599 s y
  have := w421579.v565175 m c (v821038 2 Ω y)
  rw [congrFun z y, ← p, ← hQ] at this
  simpa using this

theorem w344401 (s : w421579 Ω) (s' : w421579 Ω') (h : ∀ a, ∃ (a' : V ν) (x : ℂ), v821038 2 Ω a = x • v821038 2 Ω' a')
    (h₀ : ∃ x : ℂ, v821038 2 Ω 0 = x • v821038 2 Ω' 0) :
    ∃ T u, w452652 1 T Ω Ω' u ∧ ∀ a, ∃ x : ℂ, v821038 2 Ω a = x • v821038 2 Ω' (T a) := by
  obtain ⟨P, hP⟩ := s.w867373
  obtain ⟨P', hP'⟩ := s'.w867373
  have v : ∀ a a', (∃ x : ℂ, v821038 2 Ω a = x • v821038 2 Ω' a') ↔
      ∃ x : ℂ, w242173.K.w619250 2 Ω (P a) = x • w242173.K.w619250 2 Ω' (P' a') := fun a a' => by
    obtain ⟨c, p, q⟩ := w450599 s a
    obtain ⟨c', p', q'⟩ := w450599 s' a'
    rw [hP, hP', q, q']
    exact ⟨fun ⟨x, e⟩ => ⟨c * x * c'⁻¹, by rw [e, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩,
      fun ⟨x, e⟩ => ⟨c⁻¹ * (x * c'), by rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p]⟩⟩
  obtain ⟨u, hu⟩ := w416547 s s' (fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    exact (h a).elim fun a' e => ⟨_, (v a a').1 e⟩) (by simpa using (v 0 0).1 h₀)
  let T : V ν →ₗ[ℝ] V ν := P'.symm.toLinearMap ∘ₗ u.toLinearMap.restrictScalars ℝ ∘ₗ P.toLinearMap
  have t : ∀ a, P' (T a) = u (P a) := fun a => P'.apply_symm_apply _
  have k : ∀ a, ∃ x : ℂ, v821038 2 Ω a = x • v821038 2 Ω' (T a) := fun a => (v _ _).2 (t a ▸ hu _)
  have n := s.w937067 even_two two_ne_zero
  have n' := s'.w937067 even_two two_ne_zero
  choose x hx using id k
  have x0 : ∀ a, x a ≠ 0 := fun a z => n a (by rw [hx, z, zero_smul])
  have i : ∀ l, ∃ l', T (w502884 l) = w502884 l' := fun l => by
    have := s.w520184 even_two 0 l
    rw [zero_add, hx, hx 0, map_zero, smul_smul, ← eq_inv_smul_iff₀ (x0 _), smul_smul] at this
    simpa using s'.v803332 this
  have w321856 : ∀ {W : Matrix ν ν ℂ}, w421579 W → ∀ b, Continuous (v821038 2 W · b) := fun w b =>
    (w.w499379.v159054 w _).v887515.comp (continuous_const_smul _)
  have c : Continuous x := continuous_iff_continuousAt.2 fun a => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (n' (T a))
    have c' := ((w321856 s' j).comp T.continuous_of_finiteDimensional).continuousAt (x := a)
    refine ((w321856 s j).continuousAt.div c' hj).congr ((c'.eventually_ne hj).mono fun y e => ?_)
    exact (div_eq_iff e).2 (congrFun (hx y) j)
  let β : V ν →ₗ[ℝ] V ν →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => sym a b - sym (T a) (T b))
    (fun _ _ _ => by simp only [map_add, w242173.K.w561525.w728276]; ring)
    (fun _ _ _ => by simp only [map_smul, w242173.K.w561525.w370283, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [map_add, w242173.K.w561525.w668331]; ring)
    (fun _ _ _ => by simp only [map_smul, w242173.K.w561525.w542873, smul_eq_mul]; ring)
  have q : ∀ l a, x (a + w502884 l) = exp (Real.pi * I * 4 * β a (w502884 l)) * x a := fun l a => by
    obtain ⟨l', e⟩ := i l
    have := s.w520184 even_two a l
    rw [hx, hx a, map_add, e, s'.w520184 even_two, smul_smul, smul_smul, ← e] at this
    rw [eq_div_of_mul_eq (w242173.K.w561525.w714227 _) (smul_left_injective ℂ (n' _) this), mul_div_right_comm,
      ex, ex, ← exp_sub]
    congr 2
    simp only [β, LinearMap.mk₂_apply]
    push_cast
    ring
  have z : ∀ l l', β (w502884 l) (w502884 l') = 0 := fun l l' => by
    have := w829080 c x0 (β := fun a b => Real.pi * I * 4 * β a b) (fun l => continuous_const.mul
      (continuous_ofReal.comp (β.flip l).continuous_of_finiteDimensional))
      (fun a b l => by simp [mul_add]) (q l) (q l')
    have := ofReal_injective (mul_left_cancel₀ (by simp) this)
    simp only [β, LinearMap.mk₂_apply] at this ⊢
    rw [w242173.K.w561525.w129431 (w502884 l'), w242173.K.w561525.w129431 (T (w502884 l'))] at this
    linarith
  refine ⟨T, LinearMap.toMatrix' u.toLinearMap, ⟨one_ne_zero, fun a b => ?_, fun a => ?_, fun l => ?_⟩, k⟩
  · exact (sub_eq_zero.1 (LinearMap.congr_fun (w242173.K.w157043 (N := β.flip b) fun l =>
      LinearMap.congr_fun (w242173.K.w157043 (z l)) b) a)).symm
  · rw [← hP', t, hP, LinearMap.toMatrix'_mulVec]
    rfl
  · simpa using i l

theorem w637239 : ∃ Φ, v692636 Φ ∧ ∀ (n m : ℕ) (ν : Type) [Fintype ν] [DecidableEq ν]
    (Ω Ω' : Matrix ν ν ℂ), Fintype.card ν ≤ n → m ≠ 0 → Φ n ∣ m → w421579 Ω → w421579 Ω' →
    (∀ b : w529675 ν m, ∃ x : ℂ, v821038 2 Ω (v749107 b) = x • v821038 2 Ω' (v749107 b)) →
      ∃ T u, w452652 1 T Ω Ω' u ∧ One m T := by
  obtain ⟨Φ, ⟨c₁, c₂, c₃⟩, h⟩ := v440608
  refine ⟨fun n => 2 * (2 * Φ (n + 4)), ⟨Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) (c₁.comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 4)))),
    fun a b k => by have := c₂ (Nat.add_le_add_right k 4); beta_reduce; omega,
    fun n => by have := c₃ (n + 4); beta_reduce; omega⟩, fun n m ν _ _ Ω Ω' g m0 d s s' k => ?_⟩
  have := NeZero.mk m0
  have n₀ := s.w937067 even_two two_ne_zero
  have k' : ∀ a, v166931 m a → ∃ x : ℂ, v821038 2 Ω a = x • v821038 2 Ω' a := fun a ⟨_, l, e⟩ => by
    obtain ⟨r, hr⟩ := w242173.K.w561525.v040221 (m := m) l
    obtain ⟨l', e'⟩ := hr 0
    rw [show w242173.K.w561525.up (0 : w529675 ν m) = 0 from rfl, zero_add, zero_add] at e'
    obtain rfl : a = v749107 r + w502884 l' := by
      rw [w242173.K.w561525.w971033, ← inv_smul_smul₀ (NeZero.ne (m : ℝ)) a, e, e', w242173.K.w561525.w240570,
        w242173.K.w561525.w586524, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _)]
    obtain ⟨x, hx⟩ := k r
    exact ⟨x, by rw [s.w520184 even_two, s'.w520184 even_two, hx, smul_comm]⟩
  obtain ⟨P', hP'⟩ := s'.w867373
  obtain ⟨T, u, r, t⟩ := w344401 s s' (fun a => by
    by_contra! no
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (n₀ a)
    obtain ⟨Q, q₁, q₂, q₃⟩ := h (n + 4) _ _ _ _ (Set.range fun p : w529675 ν 2 × w529675 ν 2 =>
      MvPolynomial.C (v821038 2 Ω a p.1) * .X p.2 - .C (v821038 2 Ω a p.2) * .X p.1) (by simp; omega)
      (w011720 s').1 (fun k r P a b => ((w011720 s').2.2 k r P a b).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)) (by
        rintro _ ⟨p, rfl⟩
        exact ⟨1, by omega, (MvPolynomial.isHomogeneous_C_mul_X _ _).sub
          (MvPolynomial.isHomogeneous_C_mul_X _ _)⟩) (fun z _ => by
        by_contra! w
        obtain ⟨y, rfl⟩ := P'.surjective z
        obtain ⟨x, e⟩ := (w654546 (x := v821038 2 Ω a) (w183181 s' (P' y))).2 fun i j => by
          simpa [sub_eq_zero] using w _ ⟨(i, j), rfl⟩
        obtain ⟨c, -, e'⟩ := w450599 s' y
        exact no y _ (by rw [e, hP', e', smul_smul])) i
    have m := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (Φ (n + 4))).sub q₂
    have := congrFun (w111031 s m0 d (w321232 s m).1 (w321232 s m).2 fun b o => by
      obtain ⟨x, e⟩ := k' b o
      rw [e, s'.w176660, smul_smul, w421579.v565175 m, map_sub, ← q₃ _ trivial]
      simp) a
    rw [map_sub, (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval (v821038 2 Ω a)))).2 (by
      rintro _ ⟨p, rfl⟩
      simp [mul_comm]) q₁] at this
    exact pow_ne_zero _ hi (by simpa using this)) (k' 0 ⟨m0, 0, by simp [w242173.K.w561525.w488219]⟩)
  refine ⟨T, u, r, fun l => ?_⟩
  obtain ⟨x, p⟩ := t ((m : ℝ)⁻¹ • w502884 l)
  obtain ⟨y, q⟩ := k' ((m : ℝ)⁻¹ • w502884 l) ⟨m0, l, smul_inv_smul₀ (NeZero.ne _) _⟩
  have x0 : x ≠ 0 := fun z => n₀ _ (by rw [p, z, zero_smul])
  refine (s'.v803332 (c := x⁻¹ * y) (by rw [mul_smul, ← q, p, inv_smul_smul₀ x0])).imp fun l' e => ?_
  rw [map_smul, inv_smul_eq_iff₀ (NeZero.ne _), smul_add, smul_inv_smul₀ (NeZero.ne _)] at e
  exact e

end w353565.H
