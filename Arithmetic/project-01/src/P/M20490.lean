import P.M98206
import P.M05632
import P.M58490
import P.M02552
import P.M57335
import P.M06798

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
variable {M M' : End ℂ (w529675 (Fin g) r → ℂ)}

theorem w463224.v122109 : w463224 (1 : End ℂ (w529675 (Fin g) r → ℂ)) :=
  ⟨⟨1, fun _ => 1, fun _ => one_pow _, fun _ _ h => h, fun _ _ => (one_mul _).symm⟩, fun _ h => h⟩

theorem w463224.mul (h : w463224 M) (h' : w463224 M') : w463224 (M * M') := by
  obtain ⟨⟨π, ε, a, b, c⟩, d⟩ := h
  obtain ⟨⟨π', ε', a', b', c'⟩, d'⟩ := h'
  refine ⟨⟨π.trans π', fun x => ε x * ε' (π x), fun x => by rw [mul_pow, a, a', one_mul],
    fun x y k => b' _ _ (b _ _ k), fun y x => ?_⟩, fun y k => d _ (d' _ k)⟩
  rw [End.mul_apply, c, c', mul_assoc, Equiv.trans_apply]

theorem w463224.norm (z : r ≠ 0) (h : w463224 M) (y) : ‖M y‖ = ‖y‖ := by
  obtain ⟨⟨π, ε, a, -, c⟩, -⟩ := h
  have k : ∀ b, ‖M y b‖ = ‖y (π b)‖ := fun b => by
    rw [c, norm_mul, Complex.norm_eq_one_of_pow_eq_one (a b) (by positivity), one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
  · rw [k]; exact norm_le_pi_norm y _
  · rw [← π.apply_symm_apply b, ← k]; exact norm_le_pi_norm _ _

theorem w463224.w794211 (h : w463224 M) {y} (k : w313887 (M y · ≠ 0)) : w313887 (y · ≠ 0) := by
  obtain ⟨⟨π, ε, -, a, c⟩, -⟩ := h
  intro b
  obtain ⟨b', h1, h2⟩ := k (π.symm b)
  refine ⟨π b', by simpa only [Equiv.apply_symm_apply] using a _ _ h1, ?_⟩
  rw [c] at h2
  exact right_ne_zero_of_mul h2

theorem w779240 (z : r ≠ 0) : {M : End ℂ (w529675 (Fin g) r → ℂ) | w463224 M}.Finite ∧
    {M : End ℂ (w529675 (Fin g) r → ℂ) | w463224 M}.ncard ≤ (r ^ g * r ^ g * (2 * r ^ 2)) ^ (r ^ g * r ^ g) := by
  have n0 : 2 * r ^ 2 ≠ 0 := by positivity
  have : NeZero (2 * r ^ 2) := ⟨n0⟩
  have hζ := Complex.isPrimitiveRoot_exp _ n0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * r ^ 2 : ℕ))
  let F : (w529675 (Fin g) r → w529675 (Fin g) r × Fin (2 * r ^ 2)) → End ℂ (w529675 (Fin g) r → ℂ) := fun p =>
    LinearMap.pi fun b => ζ ^ ((p b).2 : ℕ) • LinearMap.proj (p b).1
  have s : {M : End ℂ (w529675 (Fin g) r → ℂ) | w463224 M} ⊆ F '' Set.univ := by
    rintro M ⟨⟨π, ε, a, -, c⟩, -⟩
    choose i h1 h2 using fun b => hζ.eq_pow_of_pow_eq_one (a b)
    refine ⟨fun b => (π b, ⟨i b, h1 b⟩), trivial, LinearMap.ext fun y => funext fun b => ?_⟩
    simp [F, c, h2]
  refine ⟨(Set.finite_univ.image F).subset s, (Set.ncard_le_ncard s (Set.finite_univ.image F)).trans
    ((Set.ncard_image_le Set.finite_univ).trans_eq ?_)⟩
  simp [Set.ncard_univ]

theorem w463224.v308409 (z : r ≠ 0) (h : w463224 M) : ∃ M', w463224 M' ∧ M' * M = 1 := by
  have p : ∀ n : ℕ, w463224 (M ^ n) := fun n => by
    induction n with
    | zero => exact pow_zero M ▸ w463224.v122109
    | succ n k => exact pow_succ M n ▸ k.mul h
  obtain ⟨i, j, e, k⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => M ^ n)
    p (w779240 z).1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt e
  refine ⟨M ^ t, p t, LinearMap.ext fun y => ?_⟩
  have e1 : (M ^ i) ((M ^ t * M) y - y) = 0 := by
    rw [map_sub, ← End.mul_apply, ← pow_succ, ← pow_add, ← add_assoc, ← k, sub_self]
  have e2 := (p i).norm z ((M ^ t * M) y - y)
  rw [e1, norm_zero] at e2
  exact sub_eq_zero.1 (norm_eq_zero.1 e2.symm)

theorem w740921 (z : r ≠ 0) {b b' : w529675 (Fin g) r} (h : w837989 b' - w837989 b ∈ w829584 (Fin g)) : b = b' := by
  obtain ⟨l, hl⟩ := w448538.1 h
  have w575353 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  have key : ∀ (x y : Fin r) (m : ℤ), (y : ℚ) / r - (x : ℚ) / r = m → x = y := fun x y m e => by
    have e1 : ((y : ℕ) : ℤ) - (x : ℕ) = r * m := by
      have : ((y : ℕ) : ℚ) - (x : ℕ) = r * m := by rw [← e]; field_simp
      exact_mod_cast this
    have a := x.2
    have b := y.2
    have : m = 0 := by
      rcases lt_trichotomy m 0 with k | k | k
      · nlinarith
      · exact k
      · nlinarith
    rw [this] at e1
    exact Fin.ext (by omega)
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (congrFun (congrArg Prod.snd hl) i))

theorem w496019 (b : w529675 (Fin g) r) (z : r ≠ 0) : r • w837989 b ∈ w829584 (Fin g) := by
  have w575353 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine w448538.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [w446404, w837989] <;> field_simp

theorem w476749 (q : ℚ) (m : ℕ) (k : ℤ) (h : m * q = k) : ex q ^ (2 * m) = 1 := by
  rw [← w347996 k, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  have : (k : ℂ) = m * q := by exact_mod_cast h.symm
  rw [this]; push_cast; ring

theorem w506658 (d : 2 ∣ r) (z : r ≠ 0) (T : w811617 (Fin g) → w811617 (Fin g)) (φ : w811617 (Fin g) → ℚ)
    (h₁ : ∀ a a' (m : ℕ), m • (a' - a) ∈ w829584 _ ↔ m • (T a' - T a) ∈ w829584 _) (h₂ : 2 • T 0 ∈ w829584 _)
    (h₃ : ∀ a, r • a ∈ w829584 _ → ∃ k : ℤ, r ^ 2 * φ a = k)
    (h₄ : ∀ Ω, w421579 Ω → ∃ (Ω' : _) (c : ℂ), w421579 Ω' ∧ c ≠ 0 ∧ ∀ a, w385834 Ω' (v382633 a) = c * ex (φ a) * w385834 Ω (v382633 (T a))) :
    ∃ M : End ℂ (w529675 (Fin g) r → ℂ), w463224 M ∧ ∀ Ω Ω' (c : ℂ), w421579 Ω →
      (∀ a, w385834 Ω' (v382633 a) = c * ex (φ a) * w385834 Ω (v382633 (T a))) → w733006 r Ω' = c • M (w733006 r Ω) := by
  have t : ∀ b : w529675 (Fin g) r, r • T (w837989 b) ∈ w829584 (Fin g) := fun b => by
    have e1 := (h₁ 0 (w837989 b) r).1 (by rw [sub_zero]; exact w496019 b z)
    obtain ⟨s, hs⟩ := d
    have e2 : r • T 0 ∈ w829584 (Fin g) := by
      rw [hs, mul_comm, mul_smul]; exact nsmul_mem h₂ _
    simpa only [smul_sub, sub_add_cancel] using add_mem e1 e2
  choose π l hl using fun b => w340999 z (t b)
  have k : ∀ b b' (m : ℕ), m • (w837989 b' - w837989 b) ∈ w829584 _ ↔ m • (w837989 (π b') - w837989 (π b)) ∈ w829584 _ :=
    fun b b' m => by
      rw [h₁, hl, hl, add_sub_add_comm, smul_add]
      exact add_mem_cancel_right (nsmul_mem (sub_mem (w448538.2 ⟨_, rfl⟩) (w448538.2 ⟨_, rfl⟩)) _)
  have inj : Function.Injective π := fun b b' e => w740921 z (by
    simpa only [one_smul] using (k b b' 1).2 (by rw [e, sub_self, smul_zero]; exact zero_mem _))
  let ψ : w529675 (Fin g) r → ℚ := fun b =>
    φ (w837989 b) + (((l b).1 ⬝ᵥ (l b).2 : ℤ) - w419095 (w446404 (l b)) (w837989 (π b)))
  let M : End ℂ (w529675 (Fin g) r → ℂ) := LinearMap.pi fun b => ex (ψ b) • LinearMap.proj (π b)
  have e : ∀ Ω Ω' (c : ℂ), w421579 Ω → (∀ a, w385834 Ω' (v382633 a) = c * ex (φ a) * w385834 Ω (v382633 (T a))) →
      w733006 r Ω' = c • M (w733006 r Ω) := fun Ω Ω' c s h => funext fun b => by
    have : M (w733006 r Ω) b = ex (ψ b) * w733006 r Ω (π b) := rfl
    rw [Pi.smul_apply, this, w733006, w733006, h, hl, w905988, w965258, w006473 s, ← w965258, w076094]
    simp only [ψ, smul_eq_mul]
    rw [Rat.cast_add, w340837]
    push_cast
    ring
  refine ⟨M, ⟨⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), fun b => ex (ψ b),
    fun b => ?_, fun b b' h => (k b b' 4).1 h, fun y b => rfl⟩, ?_⟩, e⟩
  · obtain ⟨u, hu⟩ := h₃ _ (w496019 b z)
    obtain ⟨v, w573381⟩ := w448538.1 (w496019 (π b) z)
    have : r * w419095 (w446404 (l b)) (w837989 (π b)) = ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1 : ℤ) := by
      have : r * w419095 (w446404 (l b)) (w837989 (π b)) = w419095 (w446404 (l b)) (r • w837989 (π b)) := by
        rw [w419095, w419095, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, dotProduct_smul, nsmul_eq_mul,
          nsmul_eq_mul, mul_sub]
      rw [this, w573381]
      simp [w419095, w446404, dotProduct]
    refine w476749 _ _ (u + r ^ 2 * ((l b).1 ⬝ᵥ (l b).2) - r * ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1)) ?_
    simp only [ψ]
    rw [Int.cast_sub, Int.cast_mul (r : ℤ), ← this, Int.cast_add, ← hu, Int.cast_mul]
    generalize (((l b).1 ⬝ᵥ (l b).2 : ℤ) : ℚ) = w
    push_cast
    ring
  · rintro _ ⟨Ω, c, s, c0, rfl⟩
    obtain ⟨Ω', c', s', c1, h⟩ := h₄ Ω s
    refine ⟨Ω', c * c'⁻¹, s', mul_ne_zero c0 (inv_ne_zero c1), ?_⟩
    rw [e Ω Ω' c' s h, map_smul, smul_smul, inv_mul_cancel_right₀ c1]

end w357067.K.w196953

end
