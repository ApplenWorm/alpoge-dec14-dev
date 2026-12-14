import P.M22400
import P.M76490
import P.M49167
import P.M70457
import P.M73942
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.G.I
open Matrix w581521.L w581521.w926680 w581521.w926680.U Filter Topology
open W (w997872 w225675 v699051)
open NormedSpace (exp)
open N.w931005 (w374330 v401834 w790841)
open scoped N.w931005
open Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def v463679 (l : κ) : Matrix ι ι ℝ →ₐ[ℝ] Matrix (κ → ι) (κ → ι) ℝ := .ofLinearMap
  ⟨⟨fun x => v918804 (update (fun _ => 1) l x), fun x y => by ext; simp only [w375566, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [w375566, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg v918804 (update_eq_self l _)).trans w567117) fun x y => .symm ((w553196 _ _).trans (congrArg v918804 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem w510786 {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℝ) : Commute (v463679 l x) (v463679 l' y) :=
  (w553196 _ _).trans (.trans (congrArg v918804 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (w553196 _ _).symm)
theorem w781551 (x y : Matrix ι ι ℝ) : w387857 κ (x * y - y * x) = w387857 κ x * w387857 κ y - w387857 κ y * w387857 κ x := by
  change ∑ l, v463679 l _ = (∑ l, v463679 l x) * (∑ l, v463679 l y) - (∑ l, v463679 l y) * ∑ l, v463679 l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, v463679 l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (w510786 h.symm x y),
    map_sub, map_mul, map_mul]
theorem w344475 (x : Matrix ι ι ℝ) : exp (w387857 κ x) = w687699 κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, v463679 l x) = v918804 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ite_false]; exact w567117.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => w510786 (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (v463679 l x) = v463679 l (exp x) from (NormedSpace.map_exp (v463679 (ι := ι) l) (v463679 l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (w553196 _ _).trans (congrArg v918804 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg v918804 (funext fun l => if_pos (Finset.mem_univ l)))
omit [Fintype ι] [DecidableEq κ] in
theorem w160188 (a : κ → ι → ℝ) : (v918804 fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [v918804, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
omit [Fintype ι] in
theorem w918024 (a : ι → ℝ) : w387857 κ (diagonal a) = diagonal fun I => ∑ l, a (I l) := by
  refine (Finset.sum_congr rfl fun l _ => (congrArg v918804 (funext fun j => ?_)).trans (w160188 (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℝ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
omit [Fintype ι] in
theorem w767342 : w732326 (1 : Matrix ι ι ℝ) 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
omit [Fintype ι] in
theorem w517516 {X : Matrix ι ι ℝ} {β : ℝ} (h : w732326 X β) : w732326 (w387857 κ X) (Fintype.card κ * β) := fun I J => by
  change |(∑ l, v918804 (update (fun _ => 1) l X)) I J| ≤ _
  rw [Matrix.sum_apply, ← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_)
  rw [w375566, abs_mul, Finset.abs_prod]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => w767342 _ _)).trans (h _ _)
end

theorem w413046 : ∃ e : ℕ, ∀ (α p : Type) [Fintype p] (ν : ℕ) (f : α → p → ℤ) (β : α → ℝ) (F : α → ℂ) (K : ℝ), Fintype.card p ≤ ν →
    Injective f → 0 ≤ K → (∀ a, 1 ≤ β a ∧ (∀ i, |(f a i : ℝ)| ≤ β a) ∧ ‖F a‖ * β a ^ (2 * ν) ≤ K) → ‖∑' a, F a‖ ≤ K * 2 ^ (e * ν) := by
  obtain ⟨u, u0, us, ub⟩ : ∃ u : ℤ → ℝ, (∀ m, 0 ≤ u m) ∧ Summable u ∧ ∀ (m : ℤ) (b : ℝ), 1 ≤ b → |(m : ℝ)| ≤ b → 1 ≤ b ^ 2 * u m :=
    ⟨_, fun m => by positivity, ((Real.summable_one_div_int_add_rpow (1 / 2) 2).2 one_lt_two).mul_left 4, fun m b w747348 l => by
      have : (m : ℝ) + 1 / 2 ≠ 0 := fun z => by
        have : 2 * m + 1 = 0 := by exact_mod_cast (show (2 * m + 1 : ℝ) = 0 by linarith)
        omega
      rw [Real.rpow_two, sq_abs, ← mul_assoc, mul_one_div, one_le_div (by positivity)]
      nlinarith [abs_le.1 l]⟩
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (∑' m, u m) one_lt_two
  refine ⟨e, fun α p _ ν f β F K l w379032 K0 h => ?_⟩
  classical
  have p0 : ∀ g : p → ℤ, 0 ≤ ∏ i, u (g i) := fun g => Finset.prod_nonneg fun _ _ => u0 _
  have k : ∀ s : Finset α, ∑ a ∈ s, ∏ i, u (f a i) ≤ 2 ^ (e * ν) := fun s => by
    rw [← Finset.sum_image (f := fun g => ∏ i, u (g i)) w379032.injOn]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (f · i)) (Finset.image_subset_iff.2
      fun a m => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ m) fun g _ _ => p0 g).trans ?_
    rw [← Finset.prod_univ_sum _ fun _ => u]
    refine (Finset.prod_le_prod₀ (g := fun _ => 2 ^ e) (fun _ _ => Finset.sum_nonneg fun _ _ => u0 _) fun i _ =>
      (us.sum_le_tsum _ fun _ _ => u0 _).trans he.le).trans ?_
    rw [Finset.prod_const, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ l)
  refine (tsum_of_norm_bounded ((summable_of_sum_le (fun a => p0 _) k).hasSum.mul_left K) fun a => ?_).trans
    (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun a => p0 _) k) K0)
  have := Finset.prod_le_prod₀ (s := .univ) (fun _ _ => zero_le_one) fun i _ => ub _ _ (h a).1 ((h a).2.1 i)
  rw [Finset.prod_const_one, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul] at this
  refine (le_mul_of_one_le_right (norm_nonneg _) this).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (le_trans ?_
    (h a).2.2) (p0 _)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h a).1 (Nat.mul_le_mul_left _ l)) (norm_nonneg _)

theorem w819997 (z : w047011) (ν : ℕ) : ∃ c : ℕ, ∀ (a ι : Type) [Fintype a] (L : ι → Matrix a a ℤ) (B : ℕ), Fintype.card a ≤ ν →
    (∀ e i j, |L e i j| ≤ B) → ∃ (d : ℕ) (W : Matrix (Fin d) a ℤ), d ≤ ν ∧ (∀ i j, |W i j| ≤ (B + 2) ^ c) ∧ (∀ e, W * L e = 0) ∧
      Injective (W.map (Int.castRingHom ℂ)).vecMul ∧ ∀ w : a → ℂ, (∀ e, w ᵥ* (L e).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  choose c z using z
  obtain ⟨c', hc⟩ := ((Set.finite_Iic ν).image c).bddAbove
  refine ⟨c', fun a ι _ L B l h => ?_⟩
  let q := Fintype.equivFin a
  obtain ⟨v, v1, v2, -⟩ := z _ B (Set.range fun (p : ι × a) i => L p.1 (q.symm i) p.2) (Set.forall_mem_range.2 fun p i => h _ _ _)
  obtain ⟨μ, f, w379032, hs, hi⟩ := exists_linearIndependent' ℂ fun j (k : a) => (v j (q k) : ℂ)
  have := hi.finite
  let e := (Finite.equivFin μ).symm
  refine ⟨_, of fun k i => v (f (e k)) (q i), (Nat.card_le_card_of_injective f w379032).trans ((Nat.card_fin _).trans_le l), fun i j =>
    ((v1 _).1 _).trans (pow_le_pow_right₀ (by omega) (hc ⟨_, l, rfl⟩)), fun i => Matrix.ext fun k j => .trans
      (Fintype.sum_equiv q _ _ fun x => by simp [mul_comm]) ((v1 (f (e k))).2 _ ⟨(i, j), rfl⟩),
    vecMul_injective_iff.2 (hi.comp e e.injective), fun w hw => ?_⟩
  suffices h : w ∈ LinearMap.range (Matrix.map (of fun k i => v (f (e k)) (q i)) (Int.castRingHom ℂ)).vecMulLinear from
    h.imp fun _ => Eq.symm
  rw [range_vecMulLinear]
  change w ∈ Submodule.span ℂ (Set.range (((fun j (k : a) => (v j (q k) : ℂ)) ∘ f) ∘ e))
  rw [e.surjective.range_comp, hs]
  have r : ∀ φ : ℂ →ₗ[ℝ] ℝ, (fun k => (φ (w k) : ℂ)) ∈ Submodule.span ℂ (Set.range fun j (k : a) => (v j (q k) : ℂ)) := fun φ => by
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (fun i => φ (w (q.symm i))) (Set.forall_mem_range.2 fun p => by
      have := congrArg φ (congrFun (hw p.1) p.2)
      rw [vecMul, dotProduct, map_sum, Pi.zero_apply, map_zero] at this
      refine (Fintype.sum_equiv q.symm _ _ fun i => ?_).trans this
      rw [mul_comm (w _), map_apply, eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, w660928]))
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => t j, funext fun k => ?_⟩
    have := congrFun ht (q k)
    rw [q.symm_apply_apply] at this
    simp [← this]
  convert add_mem (r Complex.reLm) (Submodule.smul_mem _ Complex.I (r Complex.imLm)) using 1
  exact funext fun k => (Complex.re_add_im _).symm.trans (congrArg _ (mul_comm _ _))

variable {D : w063846} {x y h k z : w295602 D.n ℝ} {p κ : Type} [Fintype κ] [DecidableEq κ]
theorem low {F F' : w427199 D.n ℝ} {d : w295602 D.n ℝ} (e : F * F' = 1) (w766643 : ad D.L ℝ h = F * diagonal d * F') {χ : ℝ}
    {𝒲 : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ)} (h1 : ∀ w ∈ 𝒲, w * w387857 κ (ad D.L ℝ h) = χ • w)
    (h2 : ∀ w ∈ 𝒲, ∀ μ, 0 ≤ μ → ∀ z ∈ w654877 D.L h μ, w * w387857 κ (ad D.L ℝ z) ∈ 𝒲) {w} (m : w ∈ 𝒲) {g} (a : g ∈ w997872 D) (i : p)
    (I : κ → Fin D.n) (l : ∑ j, d (I j) < χ) : (w * w687699 κ g * w687699 κ F) i I = 0 := by
  have e' := mul_eq_one_comm.1 e
  have w772004 : F * diagonal d = ad D.L ℝ h * F := by rw [w766643, mul_assoc, e', mul_one]
  have w768235 := w236454 (κ := κ) w772004
  rw [w918024] at w768235
  obtain ⟨V, w844658, w486047, w108747⟩ : ∃ V : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ), 𝒲 ≤ V ∧ (∀ μ < 0, ∀ z ∈ w654877 D.L h μ, ∀ v ∈ V,
      v * w387857 κ (ad D.L ℝ z) ∈ V) ∧ ∀ V', 𝒲 ≤ V' → (∀ μ < 0, ∀ z ∈ w654877 D.L h μ, ∀ v ∈ V', v * w387857 κ (ad D.L ℝ z) ∈ V') → V ≤ V' :=
    ⟨sInf {V | 𝒲 ≤ V ∧ ∀ μ < 0, ∀ z ∈ w654877 D.L h μ, ∀ v ∈ V, v * w387857 κ (ad D.L ℝ z) ∈ V}, le_sInf fun _ a => a.1,
      fun μ l z a v b => Submodule.mem_sInf.2 fun V c => c.2 μ l z a v (Submodule.mem_sInf.1 b V c), fun _ a b => sInf_le ⟨a, b⟩⟩
  have w456038 := w108747 ⟨⟨⟨{v | ∀ i I, ∑ j, d (I j) < χ → (v * w687699 κ F) i I = 0}, fun a b i I l => by
    rw [Matrix.add_mul, Matrix.add_apply, a i I l, b i I l, add_zero]⟩, fun _ _ _ => by rw [Matrix.zero_mul, Matrix.zero_apply]⟩, fun c v a i I l => by
    rw [Matrix.smul_mul, Matrix.smul_apply, a i I l, smul_zero]⟩ (fun w m i I l => by
      have := congrArg (fun A => (w * A) i I) w768235
      simp only [← Matrix.mul_assoc, h1 w m, mul_diagonal, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 (show (χ - ∑ j, d (I j)) * _ = 0 by linear_combination -this)).resolve_left (sub_pos.2 l).ne')
    fun μ w310890 z a v b i I l => by
      have r : w687699 κ F * w687699 κ F' = 1 := by rw [← w557286, e, w567117]
      have r' := mul_eq_one_comm.1 r
      have c := w781551 (κ := κ) (ad D.L ℝ h) (ad D.L ℝ z)
      rw [← w343292, w719129.1 a, w758509, map_smul] at c
      obtain ⟨X, hX⟩ : ∃ X, X = w687699 κ F' * (w387857 κ (ad D.L ℝ z) * w687699 κ F) := ⟨_, rfl⟩
      have c' : μ • X = diagonal (fun I => ∑ j, d (I j)) * X - X * diagonal fun I => ∑ j, d (I j) := by
        rw [← one_mul (diagonal _ * X), ← r', mul_assoc, ← mul_assoc _ _ X, w768235, hX, mul_assoc, ← mul_assoc (w687699 κ F), r, one_mul,
          mul_assoc, mul_assoc, w768235, ← mul_sub, ← mul_assoc (w387857 κ _), ← mul_assoc (w387857 κ _), ← sub_mul, ← c, smul_mul_assoc, mul_smul_comm]
      rw [Matrix.mul_assoc, ← one_mul (_ * w687699 κ F), ← r, mul_assoc, ← hX, ← Matrix.mul_assoc, mul_apply]
      refine Finset.sum_eq_zero fun J _ => mul_eq_zero.2 ((lt_or_ge _ χ).imp (b i J) fun u => ?_)
      have := congrFun (congrFun c' J) I
      rw [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
      exact (mul_eq_zero.1 (show (∑ j, d (J j) - ∑ j, d (I j) - μ) * _ = 0 by linear_combination -this)).resolve_left
        (ne_of_gt (by linarith))
  have w475049 := w108747 ⟨⟨⟨{v ∈ V | ∀ μ, ∀ z ∈ w654877 D.L h μ, v * w387857 κ (ad D.L ℝ z) ∈ V}, fun a b => ⟨add_mem a.1 b.1, fun μ z c => by
    rw [Matrix.add_mul]; exact add_mem (a.2 μ z c) (b.2 μ z c)⟩⟩, zero_mem _, fun _ _ _ => by rw [Matrix.zero_mul]; exact zero_mem _⟩,
    fun c v a => ⟨V.smul_mem c a.1, fun μ z b => by rw [Matrix.smul_mul]; exact V.smul_mem c (a.2 μ z b)⟩⟩
    (fun w m => ⟨w844658 m, fun μ z a => (lt_or_ge μ 0).elim (fun l => w486047 μ l z a w (w844658 m)) fun l => w844658 (h2 w m μ l z a)⟩)
    fun μ l z a v b => ⟨w486047 μ l z a v b.1, fun μ' z' a' => by
      have := add_mem (b.2 _ _ (w497292 a a')) (w486047 μ l z a _ (b.2 μ' z' a'))
      rwa [w343292, w781551, Matrix.mul_sub, Matrix.mul_assoc, sub_add_cancel, ← Matrix.mul_assoc] at this⟩
  let S : Subalgebra ℝ (Matrix (κ → Fin D.n) (κ → Fin D.n) ℝ) :=
    { carrier := {A | ∀ v ∈ V, v * A ∈ V}
      mul_mem' := fun a b v m => by rw [← Matrix.mul_assoc]; exact b _ (a v m)
      add_mem' := fun a b v m => by rw [Matrix.mul_add]; exact add_mem (a v m) (b v m)
      algebraMap_mem' := fun c v m => by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]; exact V.smul_mem c m }
  have w303567 : ∀ u, w687699 κ (exp (ad D.L ℝ u)) ∈ S := fun u => by
    rw [← w344475]
    refine NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional ?_
    rw [← one_mulVec u, ← e, ← mulVec_mulVec]
    induction F' *ᵥ u using Pi.single_induction with
    | zero => rw [mulVec_zero, w611040, map_zero]; exact zero_mem _
    | add a b c c' => rw [mulVec_add, w512220, map_add]; exact add_mem c c'
    | single j c => exact fun v m => (w475049 m).2 (d j) _ (w719129.2 (by
        rw [mulVec_mulVec, ← w772004, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul]))
  refine w456038 (isPreconnected_connectedComponentIn.induction₂' (fun g g' => w687699 κ g ∈ S → w687699 κ g' ∈ S) (fun g a => ?_)
    (fun _ _ _ _ _ _ a b c => b (a c)) A.w428869 a (w567117 (κ := κ) (a := Fin D.n) (R := ℝ) ▸ one_mem S) w (w844658 m)) i I l
  have u := (A.w239370 a).1.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' g 1
    (nonsing_inv_mul g u)).eventually (A.w305471 univ_mem))] with g' a' b
  obtain ⟨v, -, w573381⟩ := b (A.w239370 (A.w745806 (A.w167517 a) a')).1
  obtain rfl : g' = g * exp (ad D.L ℝ v) := by rw [w573381]; exact (mul_nonsing_inv_cancel_left _ _ u).symm
  refine ⟨fun c => w557286 (κ := κ) g _ ▸ mul_mem c (w303567 v), fun c => ?_⟩
  have := mul_mem c (w303567 (-v))
  rwa [← w557286, mul_assoc, w846479, w755093, mul_one] at this

variable (p κ k) in
def w809602 : Submodule ℝ (Matrix p (κ → Fin D.n) ℝ) :=
  ⟨⟨⟨{w | ∀ u ∈ w654877 D.L k 1, ∀ z, w * w284578 D.L κ ℝ u z = 0}, fun a b u m z => by rw [Matrix.add_mul, a u m, b u m, add_zero]⟩,
    fun _ _ _ => Matrix.zero_mul _⟩, fun c w a u m z => by rw [Matrix.smul_mul, a u m, smul_zero]⟩
theorem w592885 (m : z ∈ w476996 D.L k) : ∃ c : ℝ, ∀ w ∈ w809602 k p κ, w * w387857 κ (ad D.L ℝ z) = c • w := by
  induction m using Submodule.span_induction with
  | mem _ a =>
    obtain ⟨u, hu, z, rfl⟩ := a
    refine ⟨-2⁻¹ * (u ⬝ᵥ w825663 D.L ℝ *ᵥ z), fun w m => ?_⟩
    have := m u hu z
    rw [w284578, LinearMap.mk₂_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one] at this
    linear_combination (norm := module) (2⁻¹ : ℝ) • this
  | zero => exact ⟨0, fun _ _ => by rw [w611040, map_zero, Matrix.mul_zero, zero_smul]⟩
  | add u v _ _ a b => exact a.elim fun c a => b.elim fun c' b => ⟨c + c', fun w m => by
      rw [w512220, map_add, Matrix.mul_add, a w m, b w m, add_smul]⟩
  | smul s u _ a => exact a.elim fun c a => ⟨s * c, fun w m => by rw [w758509, map_smul, Matrix.mul_smul, a w m, smul_smul]⟩
theorem w076517 (a : ∀ u ∈ w654877 D.L k 1, ad D.L ℝ z *ᵥ u ∈ w654877 D.L k 1) {w} (m : w ∈ w809602 k p κ) : w * w387857 κ (ad D.L ℝ z) ∈ w809602 k p κ :=
  fun u b v => by
    have c : w387857 κ (ad D.L ℝ z) * w284578 D.L κ ℝ u v = w284578 D.L κ ℝ u v * w387857 κ (ad D.L ℝ z) + w284578 D.L κ ℝ (ad D.L ℝ z *ᵥ u) v +
        w284578 D.L κ ℝ u (ad D.L ℝ z *ᵥ v) := by
      have c := w781551 (κ := κ) (ad D.L ℝ z) (ad D.L ℝ (ad D.L ℝ u *ᵥ v))
      rw [← w343292, show ad D.L ℝ z *ᵥ ad D.L ℝ u *ᵥ v = ad D.L ℝ (ad D.L ℝ z *ᵥ u) *ᵥ v + ad D.L ℝ u *ᵥ ad D.L ℝ z *ᵥ v from
        leibniz_lie z u v, w512220, map_add] at c
      simp only [w284578, LinearMap.mk₂_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, w519622]
      linear_combination (norm := module) (-2 : ℝ) • c
    rw [Matrix.mul_assoc, c, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, m u b, m u b, m _ (a u b), Matrix.zero_mul, add_zero,
      add_zero]

open N.A (w103826 w112414 ev w484307) in
theorem v477196 {T C s : ℕ} {τ : Fin s → ℝ} {κ : Fin s → w295602 D.n ℝ} (C0 : 0 < C) (g : w421579 D T C y x h) (w357546 : Lie.w387038 D.L x h τ κ) :
    h ∈ w476996 D.L (∑ j, κ j) ∧ ∀ μ, 0 ≤ μ → ∀ z ∈ w654877 D.L h μ, ∀ u ∈ w654877 D.L (∑ j, κ j) 1, ad D.L ℝ z *ᵥ u ∈ w654877 D.L (∑ j, κ j) 1 := by
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := w659545 g
  have M := (w530703 D).w646030 x B.1
  have C := Z.C
  have w586492 := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith [B.2.1]))
  obtain ⟨φ, r⟩ := N.w931005.w022064 (D := D)
  obtain ⟨_, e, b, -, O, F, -, w747348, w583709, w462446⟩ := (w530703 D).v761929 r Z.F Z.D
    (fun b => w748906 (P := P) a b ▸ fun φ _ m => w663332 (w990276.1 m φ)) B.1
  have st := (w462446 Finset.univ (by simp)).1
  have R := O.w881442 M F Finset.univ
  have e1 : ∑ i, e i ∈ w103826 (w007793 P) a 1 := sum_mem fun i _ => w112414 (w747348 i).1 (w747348 i).2.2.1
  replace w583709 := w583709.1
  rw [Finset.sum_add_distrib, ← map_sum] at w583709
  generalize ∑ i, e i = E, N.A.w196953.v460018 e (v401834 D x ∘ e) Finset.univ = w at R st e1 w583709
  have w450000 : ∀ j, v401834 D x (κ j) = -κ j := fun j => w287471.1 (w357546.pos j).2.2.1
  have fr := fun τ => N.A.w676138 M (τ := τ) w450000 (fun j => by
    have := (w357546.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) w357546.w358304
  obtain ⟨ε, f1, f2⟩ := fr τ
  rw [← w357546.sum] at f1 f2
  have e0 := N.A.v584265 C Z.F Z.D (sum_mem fun j _ => (Z.v585129 (f1 j).1 (w357546.pos j).1).1) e1 (Z.w095070 w586492 f2) w583709
  have sq : ∀ u ∈ ev w 2, ∀ v, v401834 D x v = -v → u - v401834 D x u = ⁅v, x⁆ → ⁅u, v401834 D x E⁆ + ⁅E, v401834 D x u⁆ = -v := fun u m v p q => by
    have w702372 := (R.w702372 M m).2
    have l1 := congrArg (v401834 D x) w702372
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← sub_neg_eq_add, ← l1, ← w702372, ← sub_lie, q, ← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact w936305.1 p
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have := sq E (w484307.2 R.top) (∑ j, κ j) (by simp only [map_sum, w450000, Finset.sum_neg_distrib]) (by
      rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
      exact Finset.sum_congr rfl fun j _ => (f1 j).2)
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • this
  have w504903 : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ v ∈ w654877 D.L (∑ j, κ j) 1 := fun v => by
    rw [w484307, smul_lie, smul_right_inj (two_ne_zero' ℝ), w719129, one_smul]
    rfl
  obtain ⟨ε, f1, -⟩ := fr 1
  refine ⟨w357546.sum ▸ sum_mem fun j _ => Submodule.smul_mem _ _ ?_, fun μ l z m u b => (w504903 _).1 (st z (l.eq_or_lt.elim (fun l => Z.w095070 w586492
    ((w719129.1 m).trans (by rw [← l, zero_smul]))) fun l => w112414 zero_le_one (Z.v585129 (w719129.1 m) l).1) u ((w504903 u).2 b))⟩
  have m : ε j ∈ w654877 D.L (∑ j, κ j) 1 := w719129.2 (.trans (congrArg (⁅·, ε j⁆) (Finset.sum_congr rfl fun i _ => (one_smul ℝ (κ i)).symm) :) (f1 j).1)
  rw [← neg_mem_iff, ← sq _ ((w504903 _).2 m) _ (w450000 j) (f1 j).2]
  exact add_mem (Submodule.subset_span ⟨_, m, _, rfl⟩) (Submodule.subset_span ⟨_, (w504903 _).1 (w484307.2 R.top), _, rfl⟩)

end w581521.w964983.G.I
