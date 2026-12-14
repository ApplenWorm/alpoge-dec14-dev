import P.M14954

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix w581521.L w581521.E.w590302 IsUltrametricDist
variable {D D₀ : w063846} {r : ℕ} [hr : Fact r.Prime]

theorem w492315 {K : Type} [Field K] [CharZero K] {P Q : Matrix (Fin D.n) (Fin D₀.n) ℚ} (h : ∀ x, P * ad D₀.L ℚ x = ad D.L ℚ (Q *ᵥ x) * P)
    (x : w295602 D₀.n K) : P.map (Rat.castHom K) * ad D₀.L K x = ad D.L K (Q.map (Rat.castHom K) *ᵥ x) * P.map (Rat.castHom K) := by
  have c : ∀ (D : w063846) x, (ad D.L ℚ x).map (Rat.castHom K) = ad D.L K (Rat.castHom K ∘ x) := fun D x => by
    ext; simp [ad, Matrix.sum_apply]
  rw [pi_eq_sum_univ' x, mulVec_sum, w963047, w963047, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (·.map (Rat.castHom K)) (h (Pi.single i 1))
  simp only [Matrix.map_mul, c] at this
  rw [mulVec_smul, w758509, w758509, Matrix.mul_smul, Matrix.smul_mul, show Pi.single i 1 = Rat.castHom K ∘ Pi.single i 1 from
    funext fun k => by simp [Pi.single_apply, apply_ite], this]
  congr 3
  exact funext fun k => RingHom.map_mulVec _ _ _ k
theorem w437516 {x : ℚ} {q : ℕ} (q0 : 0 < q) (h : x.den ∣ q) : ‖(x : ℚ_[r])‖ ≤ q := by
  obtain ⟨k, m, n, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd x.den_nz r hr.1.ne_one
  have m1 : ‖((m : ℤ) : ℚ_[r])‖ = 1 := (Padic.norm_int_le_one _).eq_or_lt.resolve_right fun l =>
    n (Int.natCast_dvd_natCast.1 ((PadicInt.norm_int_lt_one_iff_dvd _).1 l))
  rw [Rat.cast_def, norm_div, e, Nat.cast_mul, norm_mul, ← Int.cast_natCast m, m1, mul_one, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow,
    div_inv_eq_mul]
  exact (mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)).trans (by
    exact_mod_cast Nat.le_of_dvd q0 ((Dvd.intro _ e.symm).trans h))
theorem w861177 {σ : Type} (p : FreeAlgebra ℚ_[r] σ) : ∃ c : ℕ, ∀ n (y : σ → w427199 n ℚ_[r]) (B : ℝ), 2 ≤ B → (∀ a, ‖y a‖ ≤ B) →
    ∀ c' ≥ c, ‖FreeAlgebra.lift ℚ_[r] y p‖ ≤ B ^ c' := by
  suffices ∃ c : ℕ, ∀ n (y : σ → w427199 n ℚ_[r]) (B : ℝ), 2 ≤ B → (∀ a, ‖y a‖ ≤ B) → ‖FreeAlgebra.lift ℚ_[r] y p‖ ≤ B ^ c from
    this.imp fun c h n y B b a c' l => (h n y B b a).trans (pow_le_pow_right₀ (by linarith) l)
  induction p using FreeAlgebra.induction with
  | grade0 a =>
    refine (pow_unbounded_of_one_lt ‖a‖ one_lt_two).imp fun c h n y B b _ => ?_
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) v551004).trans (h.le.trans (pow_le_pow_left₀ zero_le_two b c))
  | grade1 a => exact ⟨1, fun n y B _ h => by simpa using h a⟩
  | mul p q a b => exact a.elim fun c a => b.elim fun d b => ⟨c + d, fun n y B h k => by
      rw [map_mul, pow_add]; exact norm_mul_le_of_le (a n y B h k) (b n y B h k)⟩
  | add p q a b => exact a.elim fun c a => b.elim fun d b => ⟨c + d, fun n y B h k => by
      rw [map_add]
      exact (norm_add_le_max _ _).trans (max_le ((a n y B h k).trans (pow_le_pow_right₀ (by linarith) (by omega)))
        ((b n y B h k).trans (pow_le_pow_right₀ (by linarith) (by omega))))⟩

theorem w804682 {Z₀} (h₀ : w561525 D₀ (K := ℚ_[r]) Z₀) : ∃ c : ℕ, ∀ D ι (X : ℕ), W.w748115 D₀ D ι X X → ∃ (Z : _) (ν : w427199 D.n ℚ_[r] → ℝ → Prop),
    w561525 D (K := ℚ_[r]) Z ∧ ν 1 1 ∧ (∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) ∧
    (∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (w959722 D (t • Z i j)) (2 ^ c)) ∧ ∀ g a, ν g a → ‖g‖ ≤ a * (X + 2) ^ c := by
  let π₀ := FreeAlgebra.lift ℚ_[r] fun a => ad D₀.L ℚ_[r] (Pi.single a 1)
  obtain ⟨s, hs⟩ : ∃ s : w427199 D₀.n ℚ_[r] →ₗ[ℚ_[r]] FreeAlgebra ℚ_[r] (Fin D₀.n), ∀ p, π₀ (s (π₀ p)) = π₀ p := by
    obtain ⟨s, e⟩ := π₀.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective π₀.toLinearMap.range_rangeRestrict
    obtain ⟨s, rfl⟩ := s.exists_extend
    exact ⟨s, fun p => congrArg Subtype.val (LinearMap.congr_fun e ⟨_, p, rfl⟩)⟩
  choose c1 h1 using fun p : Fin D₀.n × Fin D₀.n => w861177 (s (single p.1 p.2 1))
  have : ∀ p : Fin 3 × Fin 3, ∃ c : ℕ, p.1 ≠ p.2 → ∀ t : ℚ_[r], ‖t‖ ≤ r → ‖w959722 D₀ (t • Z₀ p.1 p.2)‖ ≤ 2 ^ c := fun p => by
    by_cases d : p.1 = p.2
    · exact ⟨0, fun n => (n d).elim⟩
    obtain ⟨C, h⟩ := (isCompact_closedBall (0 : ℚ_[r]) r).exists_bound_of_continuousOn
      (Units.continuous_val.comp (w697604 (h₀.v509967 d)).1).continuousOn
    exact (pow_unbounded_of_one_lt C one_lt_two).imp fun c l _ t m => (h t (mem_closedBall_zero_iff.2 m)).trans l.le
  choose c2 h2 using this
  refine ⟨Finset.univ.sup c1 + Finset.univ.sup c2, fun D ι X ⟨⟨q, q0, w388578, w807418⟩, _, hm, _, _, sp⟩ => ?_⟩
  replace hm := w492315 (K := ℚ_[r]) hm
  replace sp : ∀ W : Submodule ℚ_[r] (w295602 D.n ℚ_[r]), (∀ (ω : w427199 D.n ℚ_[r]) x, (∀ z, ω * ad D.L _ z = ad D.L _ z * ω) →
      ω *ᵥ ι.map (Rat.castHom ℚ_[r]) *ᵥ x ∈ W) → W = ⊤ := fun W h => w887455 fun i =>
    Set.mem_of_eq_of_mem (funext fun k => by simp [Pi.single_apply, apply_ite]) ((sp.trans ((Submodule.span_le
      (p := (W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℚ_[r]).compLeft _))).2 (by
        rintro _ ⟨ω, x, a, rfl⟩
        have k : ∀ {m} (A : Matrix (Fin D.n) (Fin m) ℚ) v, Rat.castHom ℚ_[r] ∘ (A *ᵥ v) = A.map (Rat.castHom ℚ_[r]) *ᵥ Rat.castHom ℚ_[r] ∘ v :=
          fun A v => funext (RingHom.map_mulVec _ A v)
        show Rat.castHom ℚ_[r] ∘ (ω *ᵥ ι *ᵥ x) ∈ W
        rw [k, k]
        refine h _ _ fun z => (w492315 (Q := 1) (by simpa using a) z).trans ?_
        rw [Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]))) (x := Pi.single i 1) trivial)
  have w887069 : ∀ a, ‖ad D.L ℚ_[r] (ι.map (Rat.castHom ℚ_[r]) *ᵥ Pi.single a 1)‖ ≤ X + 2 := fun a =>
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by
      rw [norm_smul, mulVec_single_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) (nz _)).trans ((w437516 q0 (w807418 i a)).trans (by exact_mod_cast w388578.trans (by omega)))
  generalize ι.map (Rat.castHom ℚ_[r]) = j at hm sp w887069
  have w059037 : ∀ x y, ad D.L _ (j *ᵥ x) *ᵥ j *ᵥ y = j *ᵥ ad D₀.L _ x *ᵥ y := fun x y => by rw [mulVec_mulVec, ← hm, mulVec_mulVec]
  let π := FreeAlgebra.lift ℚ_[r] fun a => ad D.L ℚ_[r] (j *ᵥ Pi.single a 1)
  have w731930 : ∀ p, j * π₀ p = π p * j ∧ ∀ ω, (∀ z, ω * ad D.L _ z = ad D.L _ z * ω) → ω * π p = π p * ω := fun p => by
    induction p using FreeAlgebra.induction with
    | grade0 a => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 a => simp only [π, π₀, FreeAlgebra.lift_ι_apply]; exact ⟨hm _, fun ω h => h _⟩
    | mul p q a b => exact ⟨by rw [map_mul, map_mul, ← Matrix.mul_assoc, a.1, Matrix.mul_assoc, b.1, Matrix.mul_assoc], fun ω h => by
        rw [map_mul, ← mul_assoc, a.2 ω h, mul_assoc, b.2 ω h, mul_assoc]⟩
    | add p q a b => exact ⟨by rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a.1, b.1], fun ω h => by
        rw [map_add, mul_add, add_mul, a.2 ω h, b.2 ω h]⟩
  have w595371 : ∀ p, π₀ p = 0 → π p = 0 := fun p e => toLin'.injective ((LinearMap.ker_eq_top.1 (sp _ fun ω x h => by
    rw [LinearMap.mem_ker, toLin'_apply, mulVec_mulVec, ← (w731930 p).2 ω h, ← mulVec_mulVec, mulVec_mulVec x, ← (w731930 p).1, e]
    simp)).trans (map_zero _).symm)
  have T : w561525 D fun p q => j *ᵥ Z₀ p q := ⟨h₀.rel.map j.mulVecLin.toAddMonoidHom (P := fun _ => True) (fun _ _ => trivial)
    fun x y _ _ => ⟨trivial, w059037 x y⟩, fun W w id => sp W fun ω x h => by
      have a := h₀.all (W.comap j.mulVecLin) w fun b y m => show j *ᵥ _ ∈ W from w059037 b y ▸ id _ _ m
      have b : ∀ x y, ad D₀.L _ x *ᵥ y ∈ W.comap (ω.mulVecLin ∘ₗ j.mulVecLin) := fun x y => by
        show ω *ᵥ j *ᵥ _ ∈ W
        rw [← w059037, mulVec_mulVec, h, ← mulVec_mulVec, w605519]
        exact neg_mem (id _ _ (a.ge (x := x) trivial))
      exact (h₀.all _ (((h₀.rel 0 2 (by decide)).2 1 (by decide) (by decide)).1 ▸ b _ _) fun x y _ => b x y).ge (x := x) trivial⟩
  refine ⟨_, fun g a => ∃ p, π p = g ∧ ‖π₀ p‖ ≤ a, T, ⟨1, map_one π, by rw [map_one]; exact v551004⟩,
    fun _ _ _ _ ⟨p, a, b⟩ ⟨q, c, d⟩ => ⟨p * q, by rw [map_mul, a, c], by rw [map_mul]; exact norm_mul_le_of_le b d⟩, fun a b d t m => ?_, ?_⟩
  · obtain ⟨p, p1, p2⟩ : ∃ p, π p = ad D.L _ (t • j *ᵥ Z₀ a b) ∧ π₀ p = ad D₀.L _ (t • Z₀ a b) := by
      rw [← mulVec_smul, pi_eq_sum_univ' (t • Z₀ a b)]
      exact ⟨∑ i, (t • Z₀ a b) i • FreeAlgebra.ι _ i, by
        simp only [π, π₀, map_sum, map_smul, FreeAlgebra.lift_ι_apply, mulVec_sum, mulVec_smul, w963047, w758509, and_self]⟩
    obtain ⟨N, e⟩ := w575481 (h₀.v509967 d) t
    have e' := w595371 (p ^ N) (by rw [map_pow, p2, e])
    rw [map_pow, p1] at e'
    refine ⟨∑ m ∈ Finset.range N, (m.factorial : ℚ)⁻¹ • p ^ m, ?_, le_trans (le_of_eq (congrArg norm ?_)) ((h2 (a, b) d t m).trans
      (pow_le_pow_right₀ one_le_two ((Finset.le_sup (Finset.mem_univ _)).trans (Nat.le_add_left _ _))))⟩ <;>
      simp only [map_sum, map_rat_smul, map_pow, p1, p2, w959722, IsNilpotent.exp_eq_sum e, IsNilpotent.exp_eq_sum e']
  rintro _ a ⟨p, rfl, b⟩
  have e := w595371 (p - s (π₀ p)) (by rw [map_sub, hs, sub_self])
  have a0 := (norm_nonneg _).trans b
  rw [map_sub, sub_eq_zero, matrix_eq_sum_single (π₀ p)] at e
  rw [e, map_sum, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [map_sum, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  rw [show single k l (π₀ p k l) = π₀ p k l • single k l (1 : ℚ_[r]) by simp, map_smul, map_smul, norm_smul]
  exact mul_le_mul ((w968726 a0).1 b k l) (h1 (k, l) _ _ _ (by simp) w887069 _ ((Finset.le_sup (Finset.mem_univ _)).trans (Nat.le_add_right _ _)))
    (norm_nonneg _) a0

end w581521.w926680.M
