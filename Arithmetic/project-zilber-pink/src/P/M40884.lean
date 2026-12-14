import P.M38972
import P.M22109
set_option autoImplicit false
noncomputable section

namespace w581521.w612598.Q
open Matrix Complex w581521.Z.v080436
open MvPolynomial hiding funext
open W (v441415 w134706 v413262 Le)
open W.w703024 (w255593)
open w581521.w964983.P (w902096)
open w810138.F (w340002)
variable {D : w063846} {κ : Type} {M k w : ℕ} {f : w295602 D.n ℝ → ℂ}

theorem w030155 (h : D.w387038 M k f) (c : ℂ) : D.w387038 M k fun x => c * f x :=
  ⟨(w902096 D).smul_mem h.1 c, fun γ g x q => (congrArg (c * ·) (h.2 γ g x q)).trans (mul_left_comm _ _ _)⟩
def v454453 (k : ℕ) (z : κ → ℂ) (I : κ × κ) : ℂ := z I.1 * z I.2 ^ k
theorem w152979 (b : ℂ) (σ : ℂ ≃+* ℂ) (z : κ → ℂ) (I : κ × κ) : v454453 k (b • σ ∘ z) I = b ^ (k + 1) * σ (v454453 k z I) := by
  simp only [v454453, Pi.smul_apply, smul_eq_mul, Function.comp, map_mul, map_pow]; ring
theorem w483620 [Fintype κ] (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) (c : ∀ μ, σ (P.coeff μ) = P.coeff μ)
    (a : ℂ) (u : κ → ℂ) : eval (a • fun i => σ (u i)) P = a ^ k * σ (eval u P) := by
  rw [w615984 h, w234091.w801962.w201548, show map (σ : ℂ →+* ℂ) P = P from MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans (c μ)]
theorem w290405 (w130284 : v783488.w832119) (w924829 : F.w311857) (C : D.v410370) (wt : v568754.w654877 D 3 (C.θ 3) (k + 1)) {z : w295602 D.n ℝ → κ → ℂ}
    (w357546 : ∀ i, D.w387038 3 w (z · i)) (nz : ∀ x ∈ D.X, ∃ i, z x i ≠ 0) (w978679 : ∀ k f g φ, D.w387038 3 k f → D.w387038 3 k g → D.w750543 φ →
      (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨ ∀ y ∈ D.X, φ y = φ D.y₀) {e : ℕ}
    {P : κ → MvPolynomial (Fin (C.r 3)) ℂ} (hP : ∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ))
    (P0 : ∃ y ∈ D.X, ∃ i, eval (C.θ 3 y) (P i) ≠ 0) (par : ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (C.θ 3 y) (P i)) = s • z y)
    {y : w295602 D.n ℝ} (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) (hs : ∀ i, s * C.θ 3 y i ∈ w340002) {i₀ : κ} (n : s ^ w * v454453 k (z y) (i₀, i₀) = 1)
    {σ : ℂ ≃+* ℂ} (hσ : ∀ a ∈ w340002, σ a = a) : ∀ x ∈ D.X, ∃ x' ∈ D.X, ∃ a : ℂ, a ≠ 0 ∧ C.θ 3 x' = a • σ ∘ C.θ 3 x ∧
      ∀ I, v454453 k (z x') I = a ^ w * σ (v454453 k (z x) I) := by
  obtain ⟨c, -⟩ := w130284 D
  have w209388 := hσ _ (w392296 C three_pos dvd_rfl)
  have ex := C.ex 3 σ three_pos dvd_rfl w209388
  have w187845 : ∀ I, D.w387038 3 ((k + 1) * w) fun x => v454453 k (z x) I := fun I => by
    rw [add_one_mul, add_comm, mul_comm]; exact w186267 (w357546 _) (w638585 (w357546 _) k)
  obtain ⟨G, w341874, g1⟩ : ∃ G : κ × κ → w295602 D.n ℝ → ℂ, (∀ I, D.w387038 3 ((k + 1) * w) (G I)) ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      C.θ 3 x' = a • σ ∘ C.θ 3 x → ∀ I, G I x' = a ^ w * σ (v454453 k (z x) I) := by
    choose Q w087246 w105579 using fun I => (wt.2 _ _).1 (w187845 I)
    choose Q' w358612 w862949 using fun I => w455305 1 σ (w087246 I)
    exact ⟨fun I x => eval (C.θ 3 x) (Q' I), fun I => (wt.2 _ _).2 ⟨_, w358612 I, fun _ _ => rfl⟩, fun x q x' a b I =>
      (w862949 I (C.θ 3 x) (C.θ 3 x') a ((one_mulVec _).trans b)).trans (by rw [w105579 I x q])⟩
  have cr : ∀ I J, ∀ x ∈ D.X, G I x * v454453 k (z x) J - G J x * v454453 k (z x) I = 0 := fun I J => by
    obtain ⟨y, hy, i, n⟩ := P0
    refine (w624951.P.w403806 w924829 (fun x => eval (C.θ 3 x) (P i)) ((wt.2 _ _).2 ⟨_, (hP i).1, fun _ _ => rfl⟩).1
      (fun x => G I x * v454453 k (z x) J - G J x * v454453 k (z x) I) ((w902096 D).sub_mem (w186267 (w341874 I) (w187845 J)).1 (w186267 (w341874 J) (w187845 I)).1)
      fun x' q => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => ?_)).resolve_left fun h => n (h y hy)
    obtain ⟨x, u, m, b⟩ := w624951.P.v037707 C three_pos dvd_rfl w209388 x' q
    obtain ⟨hx, -, a, -, w986238⟩ := ex.2 x x' u m b
    obtain ⟨t, ht⟩ := par x hx
    obtain ⟨t', ht'⟩ := par x' q
    replace ht : ∀ j, eval (C.θ 3 x) (P j) = t * z x j := congrFun ht
    replace ht' : ∀ j, eval (C.θ 3 x') (P j) = t' * z x' j := congrFun ht'
    have t0 := left_ne_zero_of_mul ((ht' i).symm.trans_ne n)
    have : z x' = (t'⁻¹ * (a ^ e * σ t)) • σ ∘ z x := funext fun j => by
      have := ht' j
      rw [w986238, w483620 σ (hP j).1 fun μ => hσ _ (w624951.P.w556295.2 ((hP j).2 μ)), ht, map_mul, ← mul_assoc] at this
      exact ((eq_inv_mul_iff_mul_eq₀ t0).2 this.symm).trans (mul_assoc _ _ _).symm
    rw [g1 x hx x' a w986238, g1 x hx x' a w986238, this, w152979, w152979]
    ring
  haveI : Nonempty κ := ⟨i₀⟩
  choose! j hj using nz
  have m0 : ∀ x ∈ D.X, v454453 k (z x) (j x, j x) ≠ 0 := fun x q => mul_ne_zero (hj x q) (pow_ne_zero _ (hj x q))
  have g2 : ∀ x ∈ D.X, ∀ I, G (j x, j x) x / v454453 k (z x) (j x, j x) * v454453 k (z x) I = G I x :=
    fun x q I => by rw [div_mul_eq_mul_div, sub_eq_zero.1 (cr _ I x q), mul_div_cancel_right₀ _ (m0 x q)]
  have w253539 := right_ne_zero_of_mul_eq_one n
  have w731638 := (w978679 _ _ _ (fun x => G (j x, j x) x / v454453 k (z x) (j x, j x)) (w341874 (i₀, i₀)) (w187845 (i₀, i₀)) (w528248 c (fun I => (w341874 I).1.1) (fun I => (w187845 I).1.1)
    (fun x q => ⟨_, m0 x q⟩) g2) fun x q => (g2 x q _).symm).resolve_left fun h => w253539 (h y hy)
  have w969539 := (g2 y hy (i₀, i₀)).trans (g1 y hy y (s⁻¹ * σ s) (funext fun i => ((eq_inv_mul_iff_mul_eq₀ s0).2
    ((hσ _ (hs i)).symm.trans (map_mul σ _ _))).trans (mul_assoc _ _ _).symm) _)
  rw [mul_pow, mul_assoc, ← map_pow, ← map_mul, n, map_one, mul_one, inv_pow, ← eq_inv_of_mul_eq_one_right n,
    mul_eq_right₀ w253539] at w969539
  intro x hx
  obtain ⟨x', u, m, b⟩ := ex.1 x hx
  obtain ⟨-, q, a, a0, e⟩ := ex.2 x x' u m b
  exact ⟨x', q, a, a0, e, fun I => by rw [← g1 x hx x' a e, ← g2 x' q I, (w731638 x' q).trans ((w731638 y hy).symm.trans w969539), one_mul]⟩
theorem w250256 {A : Type} [Fintype κ] {X : Set A} {B B' : ℝ} {d : ℕ} {a : A → ℂ} {b : A → κ → ℂ}
    (h : v441415 X B k (fun x => d * a x) b) (e : ℕ) (l : B + e ≤ B') : v441415 X B' k (fun x => (d * e : ℕ) * a x) b :=
  w339806 ((w255593 _ _ κ _ _ e _ 1 _ _ 0 one_pos h).2.2.2.1 e ⟨isIntegral_natCast e, fun σ => by
    rw [map_natCast, norm_natCast]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)⟩) l
      fun _ _ => by push_cast; ring
theorem w405995 {ι : Type} [Fintype ι] {p : ι → ℕ → ℝ → Prop} (m : ∀ i d B, p i d B → ∀ (e : ℕ) B', B + e ≤ B' → p i (d * e) B')
    (h : ∀ i, ∃ d B, 0 < d ∧ p i d B) : ∃ d B, 0 < d ∧ ∀ i, p i d B := by
  choose d B d0 h using h
  choose e he using fun i => Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  obtain ⟨A, hA⟩ := Finite.bddAbove_range fun i => B i + e i
  exact ⟨_, A, Finset.prod_pos fun i _ => d0 i, fun i => he i ▸ m i _ _ (h i) _ _ (hA ⟨i, rfl⟩)⟩

theorem w882505 (w130284 : v783488.w832119) (w924829 : F.w311857) (iq : w292516) : w490898 := by
  rintro D C r w z Δ ⟨y, hy, η, -, s, s0, hs⟩ em ⟨w579066, -, e, P, hP, P0, par⟩
  obtain ⟨k, wt⟩ := (w462446 C).full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  have nz : ∀ x ∈ D.X, ∃ i, z x i ≠ 0 := fun x q => (em.w030417 x q).elim fun a h =>
    Function.ne_iff.1 fun e => h.1 ((congrArg _ e).trans (dotProduct_zero a))
  obtain ⟨i₀, n⟩ := nz y hy
  have n := mul_ne_zero (pow_ne_zero w s0) (mul_ne_zero n (pow_ne_zero k n))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w * v454453 k (z y) (i₀, i₀))⁻¹ wt.1
  have w873201 := ne_zero_pow k.succ_ne_zero (hρ.trans_ne (inv_ne_zero n))
  have w357546 := fun i => w030155 (em.w357546 i) ρ
  replace nz := fun x q => (nz x q).imp fun i => mul_ne_zero w873201
  have key := @w290405 D _ k w w130284 w924829 C wt (fun x => ρ • z x) w357546 nz em.w978679 e P hP P0 (fun x q => (par x q).elim fun t h =>
    ⟨t / ρ, by rw [smul_smul, div_mul_cancel₀ _ w873201, h]⟩) y hy s s0 (fun i => w624951.P.w556295.2 (hs i).1.tower_top.isAlgebraic) i₀ (by
      rw [show v454453 k (ρ • z y) _ = _ from w152979 ρ (.refl ℂ) _ _, hρ, mul_left_comm]; exact inv_mul_cancel₀ n)
  have it : ∀ i, W.Int D.X Set.univ (k + 1) (fun x => C.θ 3 x i ^ w) fun x => ρ • z x := fun i =>
    (em.int 3 (k + 1) _ three_pos (w030155 (w624951.P.w233756 (w624951.P.w854350 wt i) w) (ρ ^ (k + 1))⁻¹)).imp fun _ q => ⟨q.1, q.2.1, fun x m => by
      have := (W.w933133.w269974 (RingHom.id ℂ) (fun n => (q.2.1 n).1) ρ _ _).trans (mul_eq_zero_of_right _ (q.2.2 x m))
      rwa [mul_inv_cancel_left₀ (pow_ne_zero _ w873201)] at this⟩
  change ∀ i, D.w387038 3 w fun x => (ρ • z x) i at w357546
  change ∀ x ∈ D.X, ∃ i, (ρ • z x) i ≠ 0 at nz
  obtain ⟨d, B, d0, h⟩ := w405995 (p := Sum.elim (fun i d B => v441415 D.X B w (fun x => d * (ρ • z x) i ^ (k + 1)) (C.θ 3))
    fun i d B => v441415 D.X B (k + 1) (fun x => d * C.θ 3 x i ^ w) fun x => ρ • z x)
    (by rintro (i | i) d B h e B' l <;> exact w250256 h e l) (by
      rintro (i | i)
      · obtain ⟨Q, w087246, w105579⟩ := (wt.2 _ _).1 (w624951.P.w233756 (w357546 i) (k + 1))
        refine iq _ _ _ _ _ _ ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
          fun x q => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_eq_zero.2 (w105579 x q)⟩ fun σ c x q => ?_
        · rw [Polynomial.natDegree_X_sub_C]
          rcases m with _ | _ | m
          exacts [by simpa using w087246.neg, by simpa using isHomogeneous_one _ _, by
            simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]
        · obtain ⟨x', q', a, a0, e1, e2⟩ := key c x q
          exact ⟨x', q', a⁻¹, by rw [e1, inv_smul_smul₀ a0], by
            rw [pow_succ', pow_succ', inv_pow]; exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ a0)).2 (e2 (i, i)).symm⟩
      refine iq _ _ _ _ _ _ (it i) fun σ c x q => ?_
      obtain ⟨x', q', a, a0, e1, e2⟩ := key c x q
      obtain ⟨j, n⟩ := nz x' q'
      generalize ρ • z x = u at e2 ⊢
      refine ⟨x', q', σ (u j) / (ρ • z x') j, ?_⟩
      generalize ρ • z x' = u' at e2 n ⊢
      simp only [v454453, map_mul, map_pow] at e2
      have n' := (e2 (j, j)).symm.trans_ne (mul_ne_zero n (pow_ne_zero k n))
      refine ⟨funext fun l => ?_, ?_⟩
      · show σ (u l) = _ * u' l
        rw [div_mul_eq_mul_div, eq_div_iff n]
        exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (u l) * e2 (j, j) - σ (u j) * e2 (l, j))
      · rw [e1, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ n), pow_succ' (u' j), e2 (j, j), map_pow]
        show _ = _ * (a * σ (C.θ 3 x i)) ^ w
        ring)
  exact ⟨ρ, d, k + 1, B, w873201, d0, wt.1, fun i => h (.inl i), fun i => h (.inr i)⟩

end w581521.w612598.Q
