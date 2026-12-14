import P.M61463
import P.M42193
import P.M47473

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix w581521.L w581521.E.w590302 IsUltrametricDist w399838.W
variable {D₀ : w063846} {r H : ℕ} [hr : Fact r.Prime]
theorem _root_.w399838.W.w850760 {σ : Type} {n : ℕ} {y : σ → w427199 n ℚ_[r]} {B : ℝ} (h : ∀ a, ‖y a‖ ≤ B) (w : List σ) : ‖(w.map y).prod‖ ≤ B ^ w.length := by
  induction w with
  | nil => exact v551004.trans_eq (pow_zero B).symm
  | cons a w u => rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']; exact norm_mul_le_of_le (h a) u
theorem _root_.w399838.W.v762676 (hc : ∀ i j k, |D₀.L.c i j k| ≤ H) : ∃ s : w427199 D₀.n ℚ_[r] →ₗ[ℚ_[r]] FreeAlgebra ℚ_[r] (Fin D₀.n),
    (∀ x ∈ (FreeAlgebra.lift ℚ_[r] fun a => ad D₀.L ℚ_[r] (Pi.single a 1)).range,
      FreeAlgebra.lift ℚ_[r] (fun a => ad D₀.L ℚ_[r] (Pi.single a 1)) (s x) = x) ∧ ∀ (p : Fin D₀.n × Fin D₀.n) n (y : _ → w427199 n ℚ_[r]) (B : ℝ),
      2 ≤ B → (∀ a, ‖y a‖ ≤ B) → ∀ c ≥ w821038 D₀.n H + D₀.n * D₀.n, ‖FreeAlgebra.lift ℚ_[r] y (s (single p.1 p.2 1))‖ ≤ B ^ c := by
  obtain ⟨ρ, _, w, q, C, l, q0, ql, e⟩ := v333374 ℚ_[r] hc (B := fun a => ad D₀.L ℚ_[r] (Pi.single a 1)) fun a => by simp [ad, Pi.single_apply]
  obtain ⟨s, hs⟩ : ∃ s : w427199 D₀.n ℚ_[r] →ₗ[ℚ_[r]] FreeAlgebra ℚ_[r] (Fin D₀.n), ∀ n (y : _ → w427199 n ℚ_[r]) x, FreeAlgebra.lift ℚ_[r] y (s x) =
      (q : ℚ_[r])⁻¹ • ∑ l, (∑ p, C l p * x p.1 p.2) • ((w l).map y).prod :=
    ⟨(q : ℚ_[r])⁻¹ • ∑ l, (∑ p, (C l p : ℚ_[r]) • entryLinearMap _ _ p.1 p.2).smulRight ((w l).map (FreeAlgebra.ι _)).prod, fun n y x => by
      simp [map_list_prod, Function.comp_def]⟩
  refine ⟨s, fun x m => ?_, fun p n y B b a c u => ?_⟩
  · rw [hs, e x ((Algebra.adjoin_range_eq_range_freeAlgebra_lift _ _ _).ge m), inv_smul_smul₀ (Int.cast_ne_zero.2 q0)]
  have w747348 := one_le_two.trans b
  rw [hs, norm_smul]
  refine le_trans ?_ (pow_le_pow_right₀ w747348 u)
  rw [pow_add]
  refine mul_le_mul ?_ (norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_) (norm_nonneg _) (by positivity)
  · have := w437516 (r := r) (x := (q : ℚ)⁻¹) (Int.natAbs_pos.2 q0) (by rw [Rat.inv_intCast_den, if_neg q0])
    rw [Rat.cast_inv, Rat.cast_intCast] at this
    exact this.trans (le_trans (by exact_mod_cast ql.trans Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two b _))
  · rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_sum_le_of_forall_le_of_nonneg zero_le_one fun t _ => ?_)).trans
      ((w850760 a _).trans (pow_le_pow_right₀ w747348 (l k)))
    rw [norm_mul, single_apply]
    exact mul_le_one₀ (Padic.norm_int_le_one _) (norm_nonneg _) (by split_ifs <;> simp)
theorem _root_.w399838.W.w868339 {Z : w295602 D₀.n ℚ_[r]} (h : IsNilpotent (ad D₀.L ℚ_[r] Z)) (b : ‖Z‖ ≤ r) : ‖w959722 D₀ Z‖ ≤ 2 ^ (D₀.n.factorial * r ^ D₀.n) := by
  have a : ‖ad D₀.L ℚ_[r] Z‖ ≤ r := norm_sum_le_of_forall_le_of_nonneg r.cast_nonneg fun i _ => by
    rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) (nz _)).trans ((norm_le_pi_norm Z i).trans b)
  rw [w959722, IsNilpotent.exp_eq_sum (w907040 h)]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m u => ?_
  have u := (Finset.mem_range.1 u).le
  have c := w850760 (y := fun _ : Unit => ad D₀.L ℚ_[r] Z) (fun _ => a) (.replicate m ())
  rw [List.map_replicate, List.prod_replicate, List.length_replicate] at c
  rw [← Rat.cast_smul_eq_qsmul ℚ_[r], norm_smul]
  refine (mul_le_mul (w437516 m.factorial_pos (Rat.inv_natCast_den_of_pos m.factorial_pos).dvd) c (norm_nonneg _) (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast (Nat.mul_le_mul (Nat.factorial_le u) (Nat.pow_le_pow_right hr.1.pos u)).trans Nat.lt_two_pow_self.le
theorem _root_.w399838.W.w804682 {Z₀} (h₀ : w561525 D₀ (K := ℚ_[r]) Z₀) (hc : ∀ i j k, |D₀.L.c i j k| ≤ H) (hz : ∀ i j, ‖Z₀ i j‖ ≤ 1) :
    ∃ c ≤ w821038 D₀.n H + D₀.n * D₀.n + D₀.n.factorial * r ^ D₀.n, ∀ D ι (X : ℕ), W.w748115 D₀ D ι X X → ∃ (Z : _) (ν : w427199 D.n ℚ_[r] → ℝ → Prop),
    w561525 D (K := ℚ_[r]) Z ∧ ν 1 1 ∧ (∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) ∧
    (∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (w959722 D (t • Z i j)) (2 ^ c)) ∧ ∀ g a, ν g a → ‖g‖ ≤ a * (X + 2) ^ c := by
  let π₀ := FreeAlgebra.lift ℚ_[r] fun a => ad D₀.L ℚ_[r] (Pi.single a 1)
  obtain ⟨s, hs, h1⟩ := v762676 (r := r) hc
  replace hs : ∀ p, π₀ (s (π₀ p)) = π₀ p := fun p => hs _ ⟨p, rfl⟩
  have h2 := fun (p : Fin 3 × Fin 3) (d : p.1 ≠ p.2) (t : ℚ_[r]) (m : ‖t‖ ≤ r) => w868339 (w575481 (h₀.v509967 d) t)
    ((norm_smul t _).trans_le ((mul_le_of_le_one_right (norm_nonneg t) (hz _ _)).trans m))
  refine ⟨_, le_rfl, fun D ι X ⟨⟨q, q0, w388578, w807418⟩, _, hm, _, _, sp⟩ => ?_⟩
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
      (pow_le_pow_right₀ one_le_two (Nat.le_add_left _ _)))⟩ <;>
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
  exact mul_le_mul ((w968726 a0).1 b k l) (h1 (k, l) _ _ _ (by simp) w887069 _ (Nat.le_add_right _ _))
    (norm_nonneg _) a0
end w581521.w926680.M
