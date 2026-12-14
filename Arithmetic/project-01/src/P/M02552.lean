import P.M50399
import P.M12672
import P.M18147
import P.M89814

namespace w123946

open Matrix MvPolynomial w242173.K
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def w135607 {k : Type} [NormedField k] (r : ℕ) (θ : w811617 n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ w829584 n →
    ∃ b', r ^ j • b' ∈ w829584 n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem w913756 {σ F k : Type} [Field F] [NormedField k] (e : F →+* k) (Q : MvPolynomial σ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → F, (∀ i, ‖e (x i)‖ ≤ 1) → ‖e (aeval x Q)‖ ≤ C := by
  refine ⟨∑ d ∈ Q.support, ‖e (Q.coeff d)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x hx => ?_⟩
  rw [aeval_def, eval₂_eq, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, norm_mul, map_prod, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem w354596 {σ A F k : Type} [Fintype σ] [CommRing A] [Field F] [IsAlgClosed F]
    [NormedField k] (e : F →+* k) (e₀ : A →+* F) (S : Finset (MvPolynomial σ A)) (J : σ → Prop)
    (h : ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) →
      (∀ j, J j → x j = 0) → x = 0) :
    ∃ C : ℝ, ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) → x ≠ 0 →
      ∀ i, ∃ j, J j ∧ x j ≠ 0 ∧ ‖e (x i)‖ ≤ C * ‖e (x j)‖ := by
  classical
  let Z : Set (σ → F) := {x | ∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0}
  let g : σ → MvPolynomial σ F := fun j => if J j then X j else 0
  have key : ∀ i, ∃ (E : ℕ) (Q : σ → MvPolynomial σ F), ∀ x ∈ Z,
      x i ^ E = ∑ j, aeval x (Q j) * if J j then x j else 0 := fun i => by
    have : (X i : MvPolynomial σ F) ∈ (vanishingIdeal F Z ⊔ Ideal.span (Set.range g)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
      intro x hx
      rw [h x (fun c m hm => ?_) fun j hj => ?_]
      · simp
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F), aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
            MvPolynomial σ F) = eval₂ e₀ (fun i => c * y i) m := fun m y => by
          induction m using MvPolynomial.induction_on with
          | C a => simp
          | add p q a b => simp only [eval₂_add, map_add, a, b]
          | mul_X p i a => simp only [eval₂_mul, eval₂_X, map_mul, a, aeval_C, aeval_X,
              Algebra.algebraMap_self, RingHom.id_apply]
        rw [← e1]
        exact hx _ (Ideal.mem_sup_left fun y hy => (e1 m y).trans (hy c m hm))
      · simpa [g, hj] using hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    obtain ⟨E, hE⟩ := this
    obtain ⟨β, hβ, y, hy, e1⟩ := Submodule.mem_sup.1 hE
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
    refine ⟨E, Q, fun x hx => ?_⟩
    have := congrArg (aeval x) e1
    rw [map_add, hβ x hx, zero_add, map_sum, map_pow, aeval_X] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, g]
    split_ifs <;> simp
  choose E Q hQ using key
  choose c c0 hc using fun i j => w913756 e (Q i j)
  refine ⟨∑ i, ∑ j, c i j, fun x hx x0 i => ?_⟩
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => ‖e (x i)‖
  obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => ‖e (if J j then x j else 0)‖
  have n0 : 0 < ‖e (x i₀)‖ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 x0
    exact (norm_pos_iff.2 ((map_ne_zero e).2 ha)).trans_le (hi a)
  have x1 : x i₀ ≠ 0 := (map_ne_zero e).1 (norm_pos_iff.1 n0)
  have h1 := hQ i₀ (fun a => (x i₀)⁻¹ * x a) fun c m hm => by
    simpa only [mul_assoc] using hx (c * (x i₀)⁻¹) m hm
  simp only [inv_mul_cancel₀ x1, one_pow] at h1
  have h2 : ‖e (x i₀)‖ ≤ (∑ j, c i₀ j) * ‖e (if J j₀ then x j₀ else 0)‖ := by
    have := congrArg (fun z => ‖e (x i₀ * z)‖) h1
    simp only [mul_one, Finset.mul_sum, map_sum] at this
    rw [this, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_left_comm, map_mul, norm_mul]
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _) (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases w513829 : J j₀
  · rw [if_pos w513829] at h2
    refine ⟨j₀, w513829, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [if_neg w513829, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def w446404 (l : (n → ℤ) × (n → ℤ)) : w811617 n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem w448538 {a : w811617 n} : a ∈ w829584 n ↔ ∃ l, a = w446404 l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v w573381 using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [w446404, ← hu])
      (funext fun i => by simp [w446404, ← w573381])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [w446404]⟩, fun i _ => ⟨l.2 i, by simp [w446404]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem w905988 (a b : w811617 n) : v382633 (a + b) = v382633 a + v382633 b := by
  ext i <;> simp [v382633]

omit [Fintype n] [DecidableEq n] in
theorem w044140 (m : ℕ) (a : w811617 n) : v382633 (m • a) = (m : ℝ) • v382633 a := by
  ext i <;> simp [v382633]

omit [Fintype n] [DecidableEq n] in
theorem w965258 (l : (n → ℤ) × (n → ℤ)) : v382633 (w446404 l) = w502884 l := by
  ext i <;> simp [v382633, w446404, w502884]

omit [Fintype n] [DecidableEq n] in
theorem w072210 {m : ℕ} (b : w529675 n m) : v382633 (w837989 b) = v749107 b := by
  ext i <;> simp [v382633, w837989, v749107]

omit [DecidableEq n] in
theorem w076094 (a b : w811617 n) : sym (v382633 a) (v382633 b) = w419095 a b := by
  simp [sym, w419095, v382633, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem w340999 {m : ℕ} (hm : m ≠ 0) {b : w811617 n} (h : m • b ∈ w829584 n) :
    ∃ (i : w529675 n m) (l : (n → ℤ) × (n → ℤ)), b = w837989 i + w446404 l := by
  obtain ⟨l, hl⟩ := w448538.1 h
  have m0 : (0 : ℤ) < m := by omega
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key : ∀ (q : ℚ) (z : ℤ), m * q = z → ∃ (i : Fin m) (w : ℤ), q = (i : ℚ) / m + w := by
    intro q z e
    have h1 := Int.emod_nonneg z m0.ne'
    have h2 := Int.emod_lt_of_pos z m0
    refine ⟨⟨(z % m).toNat, by omega⟩, z / m, ?_⟩
    have h3 : (((z % m).toNat : ℕ) : ℚ) = (z % m : ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((z % m : ℤ) : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast Int.emod_add_mul_ediv z m
    simp only [h3]
    field_simp
    linear_combination e - h4
  choose u u' hu using fun i => key (b.1 i) (l.1 i) (by
    simpa [w446404] using congrFun (congrArg Prod.fst hl) i)
  choose v v' w573381 using fun i => key (b.2 i) (l.2 i) (by
    simpa [w446404] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext w573381)⟩

theorem w006473 (h : w421579 Ω) (x : V n) (l : (n → ℤ) × (n → ℤ)) :
    w385834 Ω (x + w502884 l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) - sym (w502884 l) x) * w385834 Ω x := by
  have := congrFun (h.w518426 l) x
  simp only [v159054, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (w384488 (sym (w502884 l) x)) ?_
  rw [this, ← mul_assoc, ← w340837, add_sub_cancel, w204903]

theorem w519645 (ι : w217432.w340002 →+* ℂ) {k : Type} [NormedField k] (e : w217432.w340002 →+* k) (q : ℚ) :
    ∃ w, ι w = ex q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : ex q ^ (2 * q.den) = 1 := by
    rw [← w347996 q.num, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := v801397.v688444 ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (ex q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem w843989 : ∃ K : Set (V n), IsCompact K ∧ ∀ a, ∃ x ∈ K, ∃ l, a = x + w502884 l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [w502884]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem w216004 {r : ℕ} (hr : 2 ≤ r) : Dense (v382633 '' {b : w811617 n | ∃ j, r ^ j • b ∈ w829584 n}) := by
  rw [Metric.dense_iff]
  intro a ε ε0
  have r1 : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ε⁻¹ r1
  have m0 : (0 : ℝ) < (r : ℝ) ^ j := by positivity
  have w575353 : (r : ℚ) ≠ 0 := by positivity
  have key : ∀ x : ℝ, dist ((((⌊(r : ℝ) ^ j * x⌋ : ℚ) / r ^ j : ℚ) : ℝ)) x < ε := by
    intro x
    have h1 := Int.floor_le ((r : ℝ) ^ j * x)
    have h2 := Int.lt_floor_add_one ((r : ℝ) ^ j * x)
    push_cast
    rw [Real.dist_eq, show (⌊(r : ℝ) ^ j * x⌋ : ℝ) / r ^ j - x =
      (⌊(r : ℝ) ^ j * x⌋ - r ^ j * x) / r ^ j by field_simp, abs_div, abs_of_pos m0, div_lt_iff₀ m0]
    have := (inv_lt_iff_one_lt_mul₀' ε0).1 hj
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) this <;> linarith
  refine ⟨_, ?_, (fun i => (⌊(r : ℝ) ^ j * a.1 i⌋ : ℚ) / r ^ j,
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, w448538.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [w446404] <;> field_simp

theorem w710058 (h : w421579 Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : V n, ∃ b : w811617 n, r ^ j • b ∈ w829584 n ∧ w385834 Ω (a + v382633 b) ≠ 0 := by
  obtain ⟨K, w456038, w475049⟩ := w843989 (n := n)
  have w130284 := h.w499379.v887515
  have up : ∀ {i j : ℕ} {b : w811617 n}, i ≤ j → r ^ i • b ∈ w829584 n → r ^ j • b ∈ w829584 n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := w456038.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : w811617 n, r ^ j • b ∈ w829584 n → w385834 Ω (a + v382633 b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (w130284.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.w202960 (by
      have := Continuous.ext_on (w216004 (n := n) hr) (w130284.comp (continuous_const_add a))
        (continuous_const (y := 0)) (by
          rintro _ ⟨b, ⟨j, hb⟩, rfl⟩
          exact Set.mem_iInter.1 ha j b hb)
      funext x
      simpa using congrFun this (x - a)))
    (directed_of_isDirected_le fun i j e a ha b hb => ha b (up e hb))
  refine ⟨j, fun a => ?_⟩
  obtain ⟨x, hx, l, rfl⟩ := w475049 a
  by_contra! H
  refine Set.disjoint_left.1 hj hx fun b hb => ?_
  have := H b hb
  rw [add_right_comm, w006473 h] at this
  exact (mul_eq_zero.1 this).resolve_left (w384488 _)

theorem w784247 (h : w421579 Ω) (m : ℕ) (a : V n) :
    w619250 m Ω (w443008 Ω a) = (ex (m ^ 2 * (w040329 a.1 ⬝ᵥ w443008 Ω a)))⁻¹ • w242173.K.v821038 m Ω a := by
  rw [h.w176660, smul_smul, inv_mul_cancel₀ (w384488 _), one_smul]

theorem w913841 (h : w421579 Ω) {m : ℕ} (hm : Even m) (m0 : m ≠ 0) (ι : w217432.w340002 →+* ℂ)
    (ha : ∀ a : w811617 n, ∃ (c : ℂ) (w : w529675 n m → w217432.w340002),
      w619250 m Ω (w443008 Ω (v382633 a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, w529675 n m) w048350), ∀ P : Unit → w529675 n m → ℂ, (∀ j, P j ≠ 0) →
      (w619142 (ι.comp (algebraMap w048350 w217432.w340002)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • w619250 m Ω u) := by
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨K, w456038, w475049⟩ := w843989 (n := n)
  have w464246 : ∀ m, AnalyticOnNhd ℂ (w619250 m Ω) Set.univ := fun m =>
    w706034 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, w619250 m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, w784247 h]
    exact smul_ne_zero (inv_ne_zero (w384488 _)) (h.w937067 e e0 a)
  have w855738 : ∀ m, Even m → ∀ x l, ∃ c : ℂ, w619250 m Ω (P (x + w502884 l)) = c • w619250 m Ω (P x) :=
    fun m e x l => ⟨_, by rw [hP, w784247 h, h.w520184 e, h.w176660, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, w619250 m Ω u = c • w619250 m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, w619250 2 Ω u = c • w619250 2 Ω x :=
    ⟨P '' K, w456038.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := w475049 a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => w855738 m hm x l, fun _ => w855738 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ := v144735.w916092 (K := Unit) (J := Unit) (g := fun _ => w619250 2 Ω)
    (f := fun _ => w619250 m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => w464246 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.w768222 hc⟩ (fun _ => w464246 m)
    (fun u _ _ => ne m hm m0 u) cp
  exact w619142.v784864 (fun _ => w464246 m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (v382633 '' {b : w811617 n | ∃ j, 2 ^ j • b ∈ w829584 n})) (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (w216004 le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem w181208 {I : Type} (ι : w217432.w340002 →+* ℂ) (S : Finset (MvPolynomial (Σ _ : Unit, I) w048350))
    (x : (Σ _ : Unit, I) → w217432.w340002) : (∀ c : w217432.w340002, ∀ p ∈ S,
      eval₂ (algebraMap w048350 w217432.w340002) (fun i => c * x i) p = 0) ↔
      w619142 (ι.comp (algebraMap w048350 w217432.w340002)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [w619142.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem w191950 (h : w421579 Ω) {r : ℕ} (hr : 2 ≤ r) (ι : w217432.w340002 →+* ℂ) {θ : w811617 n → w217432.w340002} {c : ℂ}
    (hθ : ∀ a, w385834 Ω (v382633 a) = c * ι (θ a)) {k : Type} [NormedField k] (e : w217432.w340002 →+* k) :
    w135607 r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := w710058 h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have w470490 : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : w811617 n, r ^ (j + 1) • b ∈ w829584 n → m • b ∈ w829584 n := fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have w715738 : ∀ a : w811617 n, ∃ (d : ℂ) (w : w529675 n m → w217432.w340002), d ≠ 0 ∧ (∀ i, ‖e (w i)‖ = 1) ∧
      w619250 m Ω (w443008 Ω (v382633 a)) = d • fun i => ι (w i * θ (m • a + w837989 i)) := fun a => by
    choose w w247127 w187560 using fun i : w529675 n m => w519645 ι e (w419095 (w837989 i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (w384488
      (m ^ 2 * (w040329 (v382633 a).1 ⬝ᵥ w443008 Ω (v382633 a))))) c0, w187560, ?_⟩
    rw [w784247 h, mul_smul]
    congr 1
    funext i
    simp only [w242173.K.v821038, v159054, Pi.smul_apply, smul_eq_mul]
    rw [← w044140, ← w072210, ← w905988, hθ, w076094, map_mul, w247127]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := w913841 h w470490 m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := w715738 a
    exact ⟨d, _, k⟩
  have w646542 : ∀ x : (Σ _ : Unit, w529675 n m) → w217432.w340002, (∀ c : w217432.w340002, ∀ p ∈ S,
      eval₂ (algebraMap w048350 w217432.w340002) (fun i => c * x i) p = 0) ↔
      w619142 (ι.comp (algebraMap w048350 w217432.w340002)) S fun u i => ι (x ⟨u, i⟩) := w181208 ι S
  have nz : ∀ x : (Σ _ : Unit, w529675 n m) → w217432.w340002, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ := w354596 e (algebraMap w048350 w217432.w340002) S (fun i => r ^ j • w837989 i.2 ∈ w829584 n)
    fun x hx w513829 => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((w646542 x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.w867373
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, w747348, w583709⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ := w340999 m0 (up b (by rw [pow_succ', mul_smul]; exact nsmul_mem w747348 _))
      rw [w905988, w965258, w072210, ← add_assoc, w006473 h] at w583709
      rw [smul_add] at w747348
      have w456038 := congrFun hd i
      rw [w513829 ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (w448538.2 ⟨l, rfl⟩) _)).1 w747348), map_zero, hP,
        w784247 h] at w456038
      simp only [Pi.smul_apply, smul_eq_mul, w242173.K.v821038, v159054, zero_eq_mul, mul_eq_zero, inv_eq_zero,
        w384488, right_ne_zero_of_mul w583709, or_false] at w456038
      exact nz x x0 () (by rw [hd, w456038, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := w340999 m0 (up b hb)
  obtain ⟨d, w, d0, w247127, k⟩ := w715738 ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, w529675 n m => w i.2 * θ (a + w837989 i.2)) ≠ 0 := fun z => by
    have w456038 := h.w937067 w470490 m0 (v382633 ((m : ℚ)⁻¹ • a))
    rw [h.w176660, k] at w456038
    refine w456038 (funext fun i => ?_)
    have : w i * θ (a + w837989 i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨w443008 Ω (v382633 ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ := hC (fun i : Σ _ : Unit, w529675 n m => w i.2 * θ (a + w837989 i.2))
    ((w646542 _).2 x1) x0 ⟨(), i⟩
  refine ⟨w837989 i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, w247127, one_mul] at h3
  obtain ⟨v, v1, v2⟩ := w519645 ι e ((l.1 ⬝ᵥ l.2 : ℤ) - w419095 (w446404 l) (a + w837989 i))
  have : θ (a + (w837989 i + w446404 l)) = v * θ (a + w837989 i) := ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, w905988, w965258, w006473 h, hθ, map_mul, v1, ← w965258, w076094]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end w123946
