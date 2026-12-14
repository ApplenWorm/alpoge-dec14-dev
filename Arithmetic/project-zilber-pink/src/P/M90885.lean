import P.M77903
import P.M58688
import P.M67993
import P.M57893
import P.M22545

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w461448
open w581521 w581521.L w581521.w063846 Matrix Complex Finset
open w810138 (w163463)

theorem w979631 : w820545 := fun n R Q U χ χ' g l d b w w' i j => by
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) g)
  obtain ⟨C, c, H⟩ := w810138.w645496.T.w597324 (κ := Fin n) w810138.w650836 (c := 1 / R) (by positivity) (w299695.w524132.E g 1)
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact w299695.w938564 g ((w299695.Le.add (.v570375 l) (.v570375 l) : w299695.Le 1 R _).mono))
    (by rw [one_div, inv_inv]; exact w299695.w003310 1 le_rfl)
  have m : ∀ A : w427199 n ℤ, w163463 (U.det • A) = (U.det : ℝ) • w163463 A := fun A => Matrix.ext fun _ _ => Int.cast_mul _ _
  have o : w163463 (1 : w427199 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have t : ∀ A B : w427199 n ℤ, w163463 A * w163463 B = w163463 (A * B) := fun A B => (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have b' : |(U.det : ℝ)| ≤ R := by exact_mod_cast b
  have := H _ Q χ' χ (U.det • U) U.adjugate (2 * (R * R * R)) w' w (by positivity)
    (by rw [mul_assoc, t, mul_adjugate, m, m, o, transpose_mul, w.1.eq, transpose_smul, mul_smul_comm, smul_mul_assoc, mul_one]) (by
      rw [m, mul_smul_comm, t, adjugate_mul, m, o, trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
        ← mul_assoc _ _ (n : ℝ), ← abs_mul_abs_self (U.det : ℝ)]
      gcongr) i j
  rw [w299695.w579519] at c
  have a := fun j => w299695.Le.v570375 (j := j) (w299695.w633640 6 R)
  have y : w299695.E 6 R * (2 * (R * R * R)) ≤ A 1 R := (w299695.v791119 g ((w299695.Le.v570375 le_rfl).mul (w299695.Le.mul .v952775
    (((a 0).mul (a _)).mul (a _)))).mono).trans (v663444 g (by unfold w524132 at g; nlinarith))
  have z : |(U.det • U) i j| ≤ (w299695.E 6 R * (2 * (R * R * R)) : ℕ) := by
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_right c (by positivity))
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul] at z
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d)).trans (z.trans (Int.ofNat_le.2 y))

variable {D : w063846} {x x' y h f : w295602 D.n ℝ}
theorem w099824 (y w : w295602 D.n ℝ) : v565840 D y (v337716 w) = w ⬝ᵥ D.w569409 y *ᵥ w := by
  rw [v565840, ← w801708]; simp [v337716, dotProduct]
theorem w907076 (x : w295602 D.n ℝ) : ∃ C : ℝ, ∀ v, v565840 D x v ≤ C * ‖v‖ ^ 2 := by
  refine ⟨∑ i, ∑ j, ‖(D.w569409 x).map ofReal i j‖, fun v => (re_le_norm _).trans ((norm_sum_le _ _).trans ?_)⟩
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, Pi.star_apply, norm_star, sq, mul_comm, ← mul_assoc, sum_mul]
  exact mul_le_mul ((norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)))) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)
theorem v908891 (m : y ∈ w715738 D.L) (u w : w295602 D.n ℝ) : 2 * (w ⬝ᵥ w825663 D.L ℝ *ᵥ u) ≤ u ⬝ᵥ D.w569409 y *ᵥ u + w ⬝ᵥ D.w569409 y *ᵥ w := by
  have p : 0 ≤ (u + w178655 D.L y *ᵥ w) ⬝ᵥ D.w569409 y *ᵥ (u + w178655 D.L y *ᵥ w) := m.2.posSemidef.dotProduct_mulVec_nonneg _
  have s : ∀ a b, a ⬝ᵥ D.w569409 y *ᵥ b = b ⬝ᵥ D.w569409 y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.w569409 y)ᵀ = D.w569409 y from m.2.1, dotProduct_comm]
  have e : ∀ v, D.w569409 y *ᵥ v = -(w825663 D.L ℝ *ᵥ w178655 D.L y *ᵥ v) := fun v => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, s (_ *ᵥ w) u, e (_ *ᵥ w), mulVec_mulVec w, w310680 m.1, one_mulVec,
    dotProduct_neg, dotProduct_neg, w198395 u, w198395 (_ *ᵥ w)] at p
  rw [e w, dotProduct_neg]
  linarith
section
variable {ι : Type} {r : ι → w295602 D.n ℝ} {s t u : ι} (e : r u = r s + r t)
  (hr : ∀ s t u, ad D.L ℝ (r s) *ᵥ r t = 0 ∧ ad D.L ℝ (r s) * ad D.L ℝ (r t) * ad D.L ℝ (r u) = 0)
include hr e
theorem w490915 {w : ℂ} (hx : x ∈ D.X) (p : D.w062698 (w • v337716 (r t)) x x') (q : D.w062698 (w • v337716 (r s)) x' y) : D.w062698 (w • v337716 (r u)) x y := by
  obtain ⟨A1, -, w800264⟩ := w337615 D
  have m : ∀ a, ad D.L ℂ (w • v337716 a) = w • ofRealHom.mapMatrix (ad D.L ℝ a) := fun a => by rw [w758509, w108612]; rfl
  have z : ∀ s t u, ad D.L ℂ (w • v337716 (r s)) * ad D.L ℂ (w • v337716 (r t)) * ad D.L ℂ (w • v337716 (r u)) = 0 := fun s t u => by
    simp only [m, smul_mul_assoc, mul_smul_comm, ← map_mul, (hr _ _ _).2, map_zero, smul_zero]
  have k : Commute (ad D.L ℂ (w • v337716 (r s))) (ad D.L ℂ (w • v337716 (r t))) := by
    rw [m, m]
    exact ((Commute.map (sub_eq_zero.1 (by rw [← w343292, (hr s t s).1, w611040])) _).smul_left _).smul_right _
  have := (((w800264 x hx).2.2.2 _ x' (A1 _ ((pow_three' _).trans (z t t t))) p).2.1 _ y (A1 _ ((pow_three' _).trans (z s s s)))).1 q
  rwa [show D.e2 (w • v337716 (r s)) * D.e2 (w • v337716 (r t)) = D.e2 (w • v337716 (r u)) from (w451417 k (z _ _ _) (z _ _ _)).symm.trans
    (congrArg w651116 (by rw [e, m, m, m, w512220, map_add, smul_add]))] at this
theorem w533347 (p : v010796 (r s)) (q : v010796 (r t)) : v010796 (r u) := fun w a x b =>
  let ⟨_, c⟩ := q w a x b; (p w a _ c.1).imp fun _ => w490915 e hr b c
theorem v233583 (w586492 : w889083) (w456038 : v575289) (s1 : v532899) (p : v010796 (r s)) (q : v010796 (r t)) (T : w279396 (r u) h f) : ad D.L ℝ h *ᵥ r s = (2 : ℝ) • r s := by
  refine w907449 T fun l hl w o => ?_
  by_contra z
  obtain ⟨_, G⟩ := w586492 D
  obtain ⟨b, G, -⟩ := G.exists
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, c⟩ := w907076 D.y₀
  obtain ⟨R, hR⟩ := exists_nat_ge (max (max (b : ℝ) (b * C)) (max ‖r u‖ (max ‖h‖ ‖f‖)))
  simp only [max_le_iff, Nat.cast_le] at hR
  obtain ⟨B, w858269, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ w731930 4 R * ‖w‖ ^ 2 = B := ⟨_, by positivity, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ * (w ⬝ᵥ w825663 D.L ℝ *ᵥ r s) = B + 1 := ⟨_, div_mul_cancel₀ _ z⟩
  obtain ⟨τ, w416359, hτ⟩ : ∃ τ : ℝ, 0 < τ ∧ μ ^ 2 * A 1 b + B + 1 = τ := ⟨_, by positivity, rfl⟩
  have im : 0 ≤ (I * τ).im := by simpa using w416359.le
  obtain ⟨x', a1⟩ := q _ im _ x0
  obtain ⟨y, a2⟩ := p _ im _ a1.1
  have my := connectedComponentIn_subset _ _ a2.1
  have w747348 := (w456038 D b _ G ((pow_three' _).trans (hr s s s).2) p τ w416359.le _ a1.1 y a2).2
  have w583709 := s1 D R _ h f y τ (le_trans G.w942729.1 hR.1.1) ⟨G.w942729.2.1.trans hR.1.1, fun i j k => (G.w942729.2.2 i j k).trans (Int.ofNat_le.2 hR.1.1)⟩
    my T hR.2.1 hR.2.2.1 hR.2.2.2 w416359.le (fun v => ((w456038 D b _ G T.1 (w533347 e hr p q) τ w416359.le _ x0 y (w490915 e hr x0 a1 a2)).1 v).trans
      ((mul_le_mul_of_nonneg_left (c v) b.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans
        (mul_le_mul_of_nonneg_right hR.1.2 (sq_nonneg _))))) l w o
  have w462446 := v908891 my ((τ * μ) • r s) w
  rw [w099824] at w747348 w583709
  have w810668 := (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (show 1 ≤ 1 + τ by linarith) hl)
    (my.2.posSemidef.dotProduct_mulVec_nonneg w)).trans w583709
  rw [_root_.zpow_neg_one, mul_inv_le_iff₀ (by positivity), hB] at w810668
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at w462446
  rw [mul_assoc τ, hμ] at w462446
  have w623347 : w ⬝ᵥ D.w569409 y *ᵥ w ≤ B * (1 + τ) := w810668
  nlinarith [mul_le_mul_of_nonneg_left w747348 (sq_nonneg μ), mul_nonneg w858269 w416359.le]
end

theorem w814908 {h w : w295602 D.n ℚ} {l : ℤ} : w514300 (w729349 h) l (w729349 w) ↔ ad D.L ℚ h *ᵥ w = (l : ℚ) • w := by
  rw [w514300, w412362, funext_iff, funext_iff]
  simp only [w729349, Pi.smul_apply, smul_eq_mul]
  norm_cast
theorem v219263 (w586492 : w889083) (w456038 : v575289) (s1 : v532899) : w310994 := fun D R a N g s w110838 p => by
  have q0 : w343542 (0 : w427199 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have c0 : w729349 (0 : w295602 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have w150603 : ∀ s t u : Finset (Fin a), ad D.L ℚ (∑ j ∈ s, N j) * ad D.L ℚ (∑ j ∈ t, N j) * ad D.L ℚ (∑ j ∈ u, N j) = 0 :=
    fun s t u => by simp only [w963047, sum_mul, mul_sum, (w110838.2.2 _ _ _).2, sum_const_zero]
  have hr : ∀ s t u : Finset (Fin a), ad D.L ℝ (w729349 (∑ j ∈ s, N j)) *ᵥ w729349 (∑ j ∈ t, N j) = 0 ∧
      ad D.L ℝ (w729349 (∑ j ∈ s, N j)) * ad D.L ℝ (w729349 (∑ j ∈ t, N j)) * ad D.L ℝ (w729349 (∑ j ∈ u, N j)) = 0 := fun s t u =>
    ⟨by simp only [w412362, w963047, sum_mulVec, mulVec_sum, fun i j => (w110838.2.2 i j i).1, sum_const_zero, c0],
      by simp only [w691207, ← w932100, w150603, q0]⟩
  have w603763 : ∀ t : Finset (Fin a), v010796 (w729349 (∑ j ∈ t, N j)) := fun t => by
    induction t using Finset.cons_induction with
    | empty =>
      refine fun w _ x m => ⟨x, m, ?_⟩
      rw [sum_empty, c0, show v337716 (0 : w295602 D.n ℝ) = 0 from rfl, smul_zero, e2, w611040]
      simp
    | cons k t m ih =>
      have := w533347 (s := {k}) (t := t) (u := cons k t m) (by rw [sum_cons, sum_singleton, w969224]) hr (by rw [sum_singleton]; exact p k) ih
      exact this
  have w983981 : ∀ (u : Finset (Fin a)) h f, w561525 (∑ j ∈ u, N j) h f → ∀ t ⊆ u, w514300 (w729349 h) 2 (w729349 (∑ j ∈ t, N j)) := fun u h f T t m => by
    have := v233583 (u := u) (s := t) (t := u \ t) (h := w729349 h) (f := w729349 f) (by rw [← w969224, add_comm, sum_sdiff m]) hr w586492 w456038 s1 (w603763 _) (w603763 _)
      ⟨(pow_three' _).trans (hr u u u).2, by rw [w412362, T.2.1], by simpa only [w514300, Int.cast_ofNat] using (w814908 (l := 2)).2 T.2.2.1,
        by simpa only [w514300, Int.cast_neg, Int.cast_ofNat, neg_smul] using (w814908 (l := -2)).2 (T.2.2.2.trans (neg_smul _ _).symm)⟩
    simpa only [w514300, Int.cast_ofNat] using this
  obtain ⟨h, f, P, l, h1, h2, h3, h4, H⟩ := v784864 g s w110838.1 (e := fun k => ∑ j ∈ Iic k, N j) (fun k i => by
    rw [Finset.sum_apply]
    exact B.w276613.v791119 (k := 0) g ⟨_, B.w517247 _ fun j => w911302 (w110838.2.1 j i), ((w299695.Le.v570375 (j := 0) le_rfl).add (.v570375 le_rfl)).pow
      (.v570375 ((card_le_univ _).trans ((Fintype.card_fin a).trans_le w110838.1)))⟩) (fun k => (pow_three' _).trans (w150603 _ _ _))
    fun k h f T j m => w814908.1 (w983981 _ h f T _ (Iic_subset_Iic.2 m))
  exact ⟨h, f, P, l, h1, h2, h3, h4, fun k => ⟨(H k).1, fun j m => by
    simpa only [sum_singleton] using w983981 _ _ _ (H k).1 {j} (by simpa using m),
    fun j => w814908.2 (((H k).2.1 j).trans (zero_smul ℚ _).symm), fun i => ⟨w814908.2 ((H k).2.2 i).1, ((H k).2.2 i).2⟩⟩⟩

end w399838.v999912.w461448
