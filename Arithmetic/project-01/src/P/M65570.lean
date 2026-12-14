import P.M90061
import P.M64586
import P.M60445
import P.M49949

noncomputable section

namespace w439130.w611278.w949397

open Complex Matrix w242173.K w595962 MvPolynomial

variable {g : ℕ}

def w991742 (M : ℕ) (c : w935068 g M) : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / M

def w042242 (M : ℕ) (c : w935068 g M) : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M

theorem w199702 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ)
    (c : w935068 g M) :
    w304546 M τ w c = ex (w991742 M c ⬝ᵥ τ *ᵥ w991742 M c +
      2 * (w991742 M c ⬝ᵥ (w + w042242 M c))) *
      v384309 τ (w + τ *ᵥ w991742 M c + w042242 M c) := by
  unfold w304546 v384309
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← w340837]
  unfold ex
  set a := w991742 M c with ha
  set b := w042242 M c with hb
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (fun i => (n i : ℂ)) + a := rfl
  have hz : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + b := rfl
  simp only [hu, hz, two_nsmul, add_dotProduct, dotProduct_add, mulVec_add]
  rw [w860235 hτ a (fun i => (n i : ℂ))]
  ring_nf

end w439130.w611278.w949397


noncomputable section

namespace w439130.w611278.w949397

open Complex Matrix w242173.K w595962 MvPolynomial

variable {g : ℕ}

theorem w468570 {M : ℕ} (c : w935068 g M) : w040329 (v749107 (n := Fin g) c).1 = w991742 M c := by
  funext j; simp [w040329, v749107, w991742]

theorem w561649 {M : ℕ} (c : w935068 g M) : w040329 (v749107 (n := Fin g) c).2 = w042242 M c := by
  funext j; simp [w040329, v749107, w042242]

theorem w391381 {M : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M) :
    w443008 Ω (v749107 c) = Ω *ᵥ w991742 M c + w042242 M c := by
  rw [w443008, w468570, w561649]

theorem w963072 {m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (w976298 : Ω.IsSymm) (z : Fin g → ℂ)
    (c : w935068 g m) :
    w619250 m Ω z c = ex (-(w991742 m c ⬝ᵥ w042242 m c)) *
      w304546 m Ω ((m : ℂ) • z) c := by
  rw [w199702 w976298, ← mul_assoc, ← w340837, w619250, w468570, w391381]
  congr 2
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring_nf
  · abel

theorem w668848 {N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (a : V (Fin g)) (c : w935068 g N) :
    v779970 N Ω a c = ex (w040329 a.1 ⬝ᵥ w443008 Ω a - w991742 N c ⬝ᵥ w042242 N c) *
      w304546 N Ω (w443008 Ω a) c := by
  rw [w791820 h, w199702 h.1, ← mul_assoc, ← w340837, v159054, w385834, ← mul_assoc, ← w340837]
  have hper : w443008 Ω (a + v749107 c) = w443008 Ω a + Ω *ᵥ w991742 N c + w042242 N c := by
    simp only [w443008, Prod.fst_add, Prod.snd_add, w903999, mulVec_add, w468570, w561649]; abel
  have hs : ((sym (v749107 c) a : ℝ) : ℂ) = w040329 (v749107 (n := Fin g) c).1 ⬝ᵥ w040329 a.2 - w040329 (v749107 (n := Fin g) c).2 ⬝ᵥ w040329 a.1 := by
    simp [sym, w040329, dotProduct]
  rw [hper]
  congr 1
  rw [Complex.ofReal_one, one_mul, hs, Prod.fst_add, w903999, w468570, w561649]
  set x := w991742 N c
  set y := w042242 N c
  simp only [w443008, add_dotProduct, dotProduct_add]
  rw [w860235 h.1 (w040329 a.1) x, dotProduct_comm (w040329 a.1) y]
  ring_nf

end w439130.w611278.w949397


noncomputable section

namespace w439130.w611278.w949397

open Complex Matrix w242173.K w595962 MvPolynomial

variable {g : ℕ}

theorem w839084 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (z : Fin g → ℂ) : ∃ a : V (Fin g), w443008 Ω a = z := by
  obtain ⟨P, hP⟩ := h.w867373
  exact ⟨P.symm z, by rw [← hP]; simp⟩

theorem w556755 : w252866 := by
  intro g N τ z hN hN2 hτ
  have h : w421579 τ := hτ
  obtain ⟨a, rfl⟩ := w839084 h z
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (w971493 h (even_iff_two_dvd.2 hN2) hN.ne' a)
  intro e
  apply hc
  have e' := congrFun e c
  simp only [w352600, Pi.zero_apply] at e'
  rw [w668848 h, e', mul_zero, Pi.zero_apply]

theorem w239903 : w461697 := by
  intro g τ hτ z
  exact Function.ne_iff.1 (w556755 g 2 τ z two_pos dvd_rfl hτ)

def w461364 {N : ℕ} (hN : 0 < N) (c : w935068 g 2) : w935068 g N :=
  (fun j => ⟨N / 2 * (c.1 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.1 j).isLt))
      (by omega)⟩,
    fun j => ⟨N / 2 * (c.2 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.2 j).isLt))
      (by omega)⟩)

theorem w682128 {N : ℕ} (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : w935068 g 2) : w304546 N τ w (w461364 hN c) = w304546 2 τ w c := by
  have key : ∀ x : ℕ, ((N / 2 * x : ℕ) : ℂ) / N = (x : ℂ) / 2 := by
    intro x
    obtain ⟨k, rfl⟩ := hN2
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [show 2 * k / 2 = k by omega]
    push_cast
    field_simp
  simp only [w304546, w461364, key]
  norm_num

end w439130.w611278.w949397


noncomputable section

namespace w439130.w611278.w949397

open Complex Matrix w242173.K w595962 MvPolynomial

variable {g : ℕ}

theorem w574557 : w397741 := by
  intro g N τ z hN hN2 hτ
  have h : w421579 τ := hτ
  have w269440 : Differentiable ℂ (w619250 2 τ) := differentiableOn_univ.1
    (w706034 (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => τ) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  have e2 : ∀ (c : w935068 g 2) (w : Fin g → ℂ), w304546 2 τ w c =
      ex (w991742 2 c ⬝ᵥ w042242 2 c) * w619250 2 τ ((2 : ℂ)⁻¹ • w) c := by
    intro c w
    rw [w963072 h.1, ← mul_assoc, ← w340837, smul_smul]
    norm_num [ex]
  set D := fderiv ℂ (w619250 2 τ) ((2 : ℂ)⁻¹ • z) with w134855
  have hd : ∀ (c : w935068 g 2) (v : Fin g → ℂ),
      fderiv ℂ (fun w => w304546 N τ w (w461364 hN c)) z v =
        ex (w991742 2 c ⬝ᵥ w042242 2 c) * D ((2 : ℂ)⁻¹ • v) c := by
    intro c v
    have hf : (fun w => w304546 N τ w (w461364 hN c)) = fun w =>
        ex (w991742 2 c ⬝ᵥ w042242 2 c) * w619250 2 τ ((2 : ℂ)⁻¹ • w) c := by
      funext w; rw [w682128 hN hN2, e2]
    have hi : HasFDerivAt (fun w : Fin g → ℂ => (2 : ℂ)⁻¹ • w) ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _) z :=
      ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ)).hasFDerivAt
    have hD : HasFDerivAt (fun w => w619250 2 τ ((2 : ℂ)⁻¹ • w)) (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)) z :=
      (w269440 _).hasFDerivAt.comp z hi
    have hc : HasFDerivAt (fun w => ex (w991742 2 c ⬝ᵥ w042242 2 c) *
        w619250 2 τ ((2 : ℂ)⁻¹ • w) c) (ex (w991742 2 c ⬝ᵥ w042242 2 c) •
          ((ContinuousLinearMap.proj c).comp (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)))) z :=
      ((ContinuousLinearMap.proj c).hasFDerivAt.comp z hD).const_mul _
    rw [hf, hc.fderiv]
    simp
  rw [Fintype.linearIndependent_iff]
  intro l hl
  set t : Fin g → ℂ := (2 : ℂ)⁻¹ • fun j => l (some j) with ht
  have w378312 : ∀ c : w935068 g 2, D t c = ∑ j, l (some j) * D ((2 : ℂ)⁻¹ • Pi.single j 1) c := by
    intro c
    have : t = ∑ j, l (some j) • ((2 : ℂ)⁻¹ • (Pi.single j 1 : Fin g → ℂ)) := by
      rw [ht]; funext i; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [this, map_sum]
    simp [Finset.sum_apply]
  have key : ∀ c : w935068 g 2, l none * w619250 2 τ ((2 : ℂ)⁻¹ • z) c + D t c = 0 := by
    intro c
    have e := congrFun hl (w461364 hN c)
    simp only [Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      w352600, Pi.zero_apply] at e
    rw [w682128 hN hN2, e2] at e
    simp only [hd] at e
    rw [w378312]
    have w713276 := w384488 (w991742 2 c ⬝ᵥ w042242 2 c)
    apply mul_left_cancel₀ w713276
    rw [mul_zero, ← e, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have w850485 : D t = (-l none) • w619250 2 τ ((2 : ℂ)⁻¹ • z) := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination key c
  have t0 : t = 0 := h.w768222 w850485
  have hs : ∀ j, l (some j) = 0 := by
    intro j
    have := congrFun t0 j
    simpa [ht] using this
  have hnone : l none = 0 := by
    have e := hl
    simp only [Fintype.sum_option, Option.elim, hs, zero_smul, Finset.sum_const_zero, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right (w556755 g N τ z hN hN2 hτ)
  intro s
  cases s with
  | none => exact hnone
  | some j => exact hs j

end w439130.w611278.w949397


noncomputable section

namespace w439130.w611278.w949397

open Complex Matrix w242173.K w595962 MvPolynomial

variable {g : ℕ}

theorem w310208 {ι : Type} {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) (r : ℂ)
    (x : ι → ℂ) : eval (r • x) G = r ^ k * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w996344 (Ω : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w443008 Ω (v422919 M l) = w030968 Ω M l.1 l.2 := by
  funext i
  simp [w443008, v422919, w502884, w040329, w030968, w778996, mulVec, dotProduct, Finset.mul_sum, mul_add]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem w974355 : w903409 := by
  intro g N k hN hN2 hk
  refine ⟨N * k.factorial, Nat.mul_pos hN (Nat.factorial_pos k), fun τ G hτ hG w307406 z => ?_⟩
  have h : w421579 τ := hτ
  by_contra hz
  set G' : MvPolynomial (w935068 g N) ℂ :=
    bind₁ (fun c => C (ex (w991742 N c ⬝ᵥ w042242 N c)) * X c) G with w415821
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (w991742 N c ⬝ᵥ w042242 N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (v779970 N τ a) G' =
      ex (w040329 a.1 ⬝ᵥ w443008 τ a) ^ k * eval (w352600 N τ (w443008 τ a)) G := by
    intro a
    rw [← w310208 hG, w415821]
    change eval₂Hom (RingHom.id ℂ) (v779970 N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (v779970 N τ a)
      (C (ex (w991742 N c ⬝ᵥ w042242 N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, w352600, w668848 h,
      ← mul_assoc, ← w340837]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := w839084 h z
  set H : MvPolynomial (Fin 1 × w529675 (Fin g) N) ℂ := rename (fun c : w935068 g N => ((0 : Fin 1), c)) G'
    with w736681
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × w529675 (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := w111656 g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' w837062
      rw [Finset.mem_singleton] at w837062
      subst w837062
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [w736681, eval_rename]
      change eval (v779970 N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (w384488 _)) hz)
  have w308160 := hl H (Finset.mem_singleton_self _)
  rw [w736681, eval_rename] at w308160
  change eval (v779970 N τ (v422919 (N * k.factorial) (l 0))) G' ≠ 0 at w308160
  rw [ev, w996344, w307406, mul_zero] at w308160
  exact w308160 rfl

end w439130.w611278.w949397

