import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M90695
import P.M09419

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w877653 (s : w421579 Ω) (c : ℂ) : w392597 (fun t : ℚ => ex t) fun a => c * w385834 Ω (v382633 a) := by
  have t := w603196 s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → w811617 (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * w385834 Ω (v382633 (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : w529675 (Fin g) 2, ex (w419095 (w837989 b) (∑ j, a j) : ℚ) * ∏ i, c * w385834 Ω (v382633 (a i + w837989 b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := w239205.T.w798183 s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [w239205.T.w606441, e])
    simp only [w239205.T.w606441, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.w443008 a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem w722544 (s : w421579 Ω) {c : ℂ} (h : c ≠ 0) : w359708 2 fun a => c * w385834 Ω (v382633 a) := fun a => by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.w937067 even_two two_ne_zero ((2 : ℝ)⁻¹ • v382633 a))
  refine ⟨w837989 b, w448538.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [w837989, w446404] <;> ring
  · rw [w242173.K.v821038, v159054, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [w905988, w072210]
    exact right_ne_zero_of_mul hb

theorem w478206 {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, w421579 (W u)) {τ : ℂ} (hτ : τ ∈ U) :
    ∃ D : V (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u => w385834 (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * v384309 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have w617143 : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have w464246 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (w605986 o (w617999.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 w617143 j)))).mul (w453199 o w w617143 fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, w040329 a.1, w040329 a.2) (1, 0), (w047628.w504350 w464246).comp_continuous
    (f := fun a : V (Fin g) => (τ, w040329 a.1, w040329 a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => w047628.w747510 w464246 hτ (w040329 a.1, w040329 a.2)⟩

theorem w066398 (d : 4 ∣ r) (z : r ≠ 0) {u : v071449 g} (s : w421579 (w942729 u)) :
    Function.Injective (fderiv ℂ (v990159 r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => w942729 (u + x • t)
  have w492572 : W 0 = w942729 u := by simp [W]
  have w371869 (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, w942729] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (w371869 i j x).differentiableAt
  have o : IsOpen {x : ℂ | w421579 (W x)} :=
    w562665.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | w421579 (W x)} := show w421579 (W 0) from w492572 ▸ s
  obtain ⟨D, c, hD⟩ := w478206 o hW (fun _ => id) m
  have w950310 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * w385834 (W x) a)
      (Complex.exp u.1 * (t.1 * w385834 (w942729 u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv ?_
    simp only [id, zero_mul, add_zero, w492572]
    ring
  have l : HasDerivAt (fun x : ℂ => v990159 r (u + x • t)) 0 0 :=
    ht ▸ (w422896 u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := v895432 (θ := fun x a => Complex.exp (u.1 + x * t.1) * w385834 (W x) (v382633 a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => w877653 hx _)
    (w722544 m (Complex.exp_ne_zero _)) (fun a => (w950310 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := w340999 z (b := a) (by rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (ex ((y.1 ⬝ᵥ y.2 : ℤ) - sym (w502884 y) (v382633 (w837989 b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx => ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [w905988, w965258, w006473 hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * w385834 (w942729 u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (w216004 le_rfl) ((s.w499379.v887515.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((w950310 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (w371869 i j 0).deriv.symm.trans
    (w298755 (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ => id) m
      (fun a _ => by rw [(hD a).deriv, w492572]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.w202960
  have w464435 : W = fun _ => w942729 u := by
    funext x
    ext i j
    simp [W, w942729, t2]
  have w109557 : D a = 0 := by
    have := hD a
    rw [w464435] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [w109557, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end w357067.K.w196953

end
