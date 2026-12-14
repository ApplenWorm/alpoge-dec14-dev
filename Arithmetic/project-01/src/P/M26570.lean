import P.M21129

noncomputable section

open MvPolynomial Filter Topology
open Matrix hiding vec
open w341306

namespace w675311.w776185
namespace w286417

variable {n N d c : ℕ} {J : Type} {R : ℝ} {F : w704041 N}

theorem w124886 (h : F.IsHomogeneous d) (s : ℂ) (z : E N) : eval (s • z) F = s ^ d * eval z F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : ∑ i, m i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem w783725 (h : F.IsHomogeneous d) (w669257 : 0 ≤ R) (b : ∀ α, ‖F.coeff α‖ ≤ R) {z : E N} (hz : ‖z‖ ≤ 1) :
    ‖eval z F‖ ≤ ((Finset.univ : Finset (Fin N)).finsuppAntidiag d).card * R := by
  rw [eval_eq']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ R fun m _ => ?_).trans ?_)
  · rw [norm_mul, norm_prod]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ =>
      (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz)))).trans (b m)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun m hm => Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩)) w669257
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.1 hm)

theorem w131302 (h : F.IsHomogeneous d) (w669257 : 0 ≤ R) (b : ∀ α, ‖F.coeff α‖ ≤ R) (i : Fin N) (α : Fin N →₀ ℕ) : ‖(pderiv i F).coeff α‖ ≤ d * R := by
  rw [coeff_pderiv]
  by_cases z : F.coeff (α + Finsupp.single i 1) = 0
  · rw [z, zero_mul, norm_zero]
    positivity
  have e : α i + 1 ≤ d := by
    have := Finsupp.le_degree i (α + Finsupp.single i 1)
    rw [Finsupp.degree_eq_weight_one] at this
    simpa using this.trans_eq (h z)
  rw [norm_mul, mul_comm, ← Nat.cast_add_one, Complex.norm_natCast]
  exact mul_le_mul (Nat.cast_le.2 e) (b _) (norm_nonneg _) (Nat.cast_nonneg _)

theorem w483221 (N d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : w704041 N) (R : ℝ) (z : E N), F.IsHomogeneous d → 0 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → ‖z‖ ≤ 1 →
    ‖eval z F‖ ≤ C * R ∧ ∀ i, ‖eval z (pderiv i F)‖ ≤ C * R ∧ ∀ k, ‖eval z (pderiv k (pderiv i F))‖ ≤ C * R := by
  obtain ⟨M, M0, hM⟩ : ∃ M : ℕ → ℝ, (∀ e, 0 ≤ M e) ∧ ∀ {e} {F : w704041 N} {R : ℝ} {z : E N}, F.IsHomogeneous e → 0 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → ‖z‖ ≤ 1 →
    ‖eval z F‖ ≤ M e * R := ⟨_, fun _ => Nat.cast_nonneg _, fun h a b c => w783725 h a b c⟩
  have a := M0 d
  have b : 0 ≤ M (d - 1) * d := mul_nonneg (M0 _) (Nat.cast_nonneg _)
  have c : 0 ≤ M (d - 1 - 1) * (d - 1 : ℕ) * d := mul_nonneg (mul_nonneg (M0 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨1 + M d + M (d - 1) * d + M (d - 1 - 1) * (d - 1 : ℕ) * d, by linarith, fun F R z h w669257 l hz => ⟨?_, fun i => ⟨?_, fun k => ?_⟩⟩⟩
  · exact (hM h w669257 l hz).trans (mul_le_mul_of_nonneg_right (by linarith) w669257)
  · refine (hM h.pderiv (by positivity) (w131302 h w669257 l i) hz).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) w669257
  · refine (hM h.pderiv.pderiv (by positivity) (w131302 h.pderiv (by positivity) (w131302 h w669257 l i) k) hz).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) w669257

theorem w107538 {q : ℂ → E N} {a : E N} {t : ℂ} (h : HasDerivAt q a t) (F : w704041 N) :
    HasDerivAt (fun s => eval (q s) F) (∑ k, eval (q t) (pderiv k F) * a k) t := by
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const t r
  | add F G a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X F i b =>
    have e : ∀ k, eval (q t) (pderiv k (F * X i)) * a k = eval (q t) (pderiv k F) * a k * q t i + if i = k then eval (q t) F * a k else 0 := fun k => by
      rw [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, map_mul, eval_X]
      split_ifs
      · rw [map_one]; ring
      · rw [map_zero]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, map_mul, eval_X]
    exact b.fun_mul (hasDerivAt_pi.1 h i)

theorem w494919 {p V : E n → E N} {y : E n} (hp : DifferentiableAt ℂ p y) (hV : DifferentiableAt ℂ V y) (h : ∀ᶠ z in 𝓝 y, ∑ i, eval (p z) (pderiv i F) * V z i = 0) (w : E n) :
    ∑ i, eval (p y) (pderiv i F) * fderiv ℂ V y w i = -∑ i, (∑ k, eval (p y) (pderiv k (pderiv i F)) * fderiv ℂ p y w k) * V y i := by
  have l : HasDerivAt (fun t : ℂ => y + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add y
  have e : y = y + (0 : ℂ) • w := by simp
  have ev := (l.continuousAt.tendsto.mono_right (congrArg 𝓝 e).ge).eventually h
  have a := hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 l e
  have b := hV.hasFDerivAt.comp_hasDerivAt_of_eq 0 l e
  have := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (w107538 a (pderiv i F)).fun_mul (hasDerivAt_pi.1 b i)).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ev)
  simp only [Function.comp_apply, ← e, Finset.sum_add_distrib] at this
  exact eq_neg_of_add_eq_zero_right this

theorem v812981 {m : ℕ} {f g : Fin m → ℂ} {a b : ℝ} (hf : ∀ i, ‖f i‖ ≤ a) (hg : ∀ i, ‖g i‖ ≤ b) : ‖∑ i, f i * g i‖ ≤ m * (a * b) := by
  have := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ (fun i => ‖f i * g i‖) (a * b) fun i _ =>
    (norm_mul _ _).trans_le (mul_le_mul (hf i) (hg i) (norm_nonneg _) ((norm_nonneg _).trans (hf i))))
  rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem v479796 (Φ : Matrix (Fin c) (Fin N) ℂ) (κ : Fin c → Fin N) {D ρ : ℝ} (D1 : 1 ≤ D) (w873201 : 0 < ρ) (hD : ∀ i k, ‖Φ i k‖ ≤ D) (hρ : ρ ≤ ‖(Φ.submatrix id κ).det‖)
    (T : ℂ × E n →ₗ[ℂ] E N) (i : Function.Injective T) (k : ∀ u, Φ *ᵥ T u = 0) (l : N ≤ c + (n + 1)) {ν : E N} (o : ∀ u, w530770 (T u) ν = 0) (H : E N) {η : ℝ}
    (hη : ∀ i, ‖(Φ *ᵥ H) i‖ ≤ η) : ‖w530770 H ν‖ ≤ c * (ρ⁻¹ * (c * (c.factorial * D ^ c * η)) * ‖ν‖) := by
  set A := Φ.submatrix id κ
  have d0 : A.det ≠ 0 := norm_pos_iff.1 (w873201.trans_le hρ)
  have ad : ∀ i j, ‖A.adjugate i j‖ ≤ c.factorial * D ^ c := fun i j => by
    have := Matrix.det_le (A := A.updateRow j (Pi.single i 1)) (abv := NormedField.toAbsoluteValue ℂ) (x := D) fun a b => by
      show ‖A.updateRow j (Pi.single i 1) a b‖ ≤ D
      rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [norm_one.trans_le D1, norm_zero.trans_le (by linarith), hD _ _]
    rwa [Fintype.card_fin, nsmul_eq_mul, ← adjugate_apply] at this
  have w743629 : ∀ v : E c, Φ *ᵥ (∑ j, Pi.single (κ j) (A.det⁻¹ * (A.adjugate *ᵥ v) j)) = v := fun v => by
    have : Φ *ᵥ (∑ j, Pi.single (κ j) (A.det⁻¹ * (A.adjugate *ᵥ v) j)) = A *ᵥ (A.det⁻¹ • A.adjugate *ᵥ v) := funext fun a =>
      (dotProduct_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => dotProduct_single _ _ _)
    rw [this, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, inv_smul_smul₀ d0]
  have w595371 : LinearMap.range T = LinearMap.ker Φ.mulVecLin := Submodule.eq_of_le_of_finrank_le (fun _ ⟨u, e⟩ => e ▸ k u) (by
    have := Φ.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun v => ⟨_, w743629 v⟩, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    rw [LinearMap.finrank_range_of_inj i, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    exact Nat.le_of_add_le_add_left (this.le.trans (show N ≤ c + (1 + n) by omega)))
  obtain ⟨u, e⟩ := w595371.ge (show Φ *ᵥ (H - ∑ j, Pi.single (κ j) (A.det⁻¹ * (A.adjugate *ᵥ Φ *ᵥ H) j)) = 0 by rw [mulVec_sub, w743629, sub_self])
  have z := o u
  rw [e, w530770, star_sub, sub_dotProduct, sub_eq_zero, star_sum, sum_dotProduct] at z
  simp only [← Pi.single_star, single_dotProduct] at z
  rw [w530770, z]
  refine v812981 (fun j => ?_) fun j => norm_le_pi_norm ν _
  rw [norm_star, norm_mul, norm_inv]
  exact mul_le_mul (inv_anti₀ w873201 hρ) (v812981 (ad j) hη) (norm_nonneg _) (inv_pos.2 w873201).le

def pp (P u : E N) : E N := u - (w530770 P u / w530770 P P) • P
theorem w206583 (a : E N) : w530770 a a = (∑ i, ‖a i‖ ^ 2 : ℝ) := by
  push_cast
  exact (Finset.sum_congr rfl fun i _ => Complex.conj_mul' (a i) : ∑ i, starRingEnd ℂ (a i) * a i = _)
theorem v032406 (a : E N) : ‖a‖ ^ 2 ≤ ∑ i, ‖a i‖ ^ 2 :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).1 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
theorem w428027 (P u u' : E N) : w530770 u' (pp P u) = w530770 u' u - w530770 P u / w530770 P P * w530770 u' P := by
  rw [pp, w530770, dotProduct_sub, dotProduct_smul]
  rfl
theorem w246632 (a : ℂ) (P t ν : E N) : w530770 (a • P + t) ν = star a * w530770 P ν + w530770 t ν := by
  rw [w530770, star_add, star_smul, add_dotProduct, smul_dotProduct]
  rfl
theorem w741540 (P u u' : E N) : w815918 P u u' = w530770 u' (pp P u) / w530770 P P := by
  rw [w428027, w815918]
  ring
theorem w623655 {P : E N} (h : w530770 P P ≠ 0) (u : E N) : w530770 P (pp P u) = 0 := by rw [w428027, div_mul_cancel₀ _ h, sub_self]
theorem w443936 {P : E N} (h : w530770 P P ≠ 0) (u : E N) : w530770 u (pp P u) = (∑ i, ‖pp P u i‖ ^ 2 : ℝ) := by
  have := w246632 (w530770 P u / w530770 P P) P (pp P u) (pp P u)
  rw [w623655 h, mul_zero, zero_add, w206583 (pp P u)] at this
  exact (congrArg (w530770 · (pp P u)) (add_sub_cancel _ _).symm).trans this

theorem w794968 {M : Type} [TopologicalSpace M] {G : J → w704041 N} {ε : M → w427199 N} {c : w289150 n M} {p : E n → E N} {x : M} (hG : ∀ j, (G j).IsHomogeneous d)
    (h : w478944 G ε c p x) {s : ℂ} (s0 : s ≠ 0) : w478944 G ε c (s • p) x := by
  refine ⟨h.1, h.2.mono fun y ⟨i, m, e, t⟩ => ?_⟩
  have f : ∀ w, fderiv ℂ (s • p) y w = fderiv ℂ p y (s • w) := fun w => by
    rw [fderiv_const_smul i.1.differentiableAt, map_smul]
    rfl
  refine ⟨⟨i.1.const_smul, fun a w z => ?_⟩, ⟨smul_ne_zero s0 m.1, fun j => (w124886 (hG j) s _).trans (by rw [m.2, mul_zero])⟩, e ▸ Matrix.ext fun a b => ?_, fun w => ?_⟩
  · rw [f, Pi.smul_apply, smul_smul] at z
    exact ⟨(mul_eq_zero_iff_right s0).1 (i.2 _ _ z).1, (smul_eq_zero_iff_right s0).1 (i.2 _ _ z).2⟩
  · have := star_ne_zero.2 s0
    simp only [w314679, w530770, Matrix.of_apply, Pi.smul_apply, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, star_mul']
    rw [mul_mul_mul_comm, ← mul_assoc s (star s), mul_div_mul_left _ _ (mul_ne_zero s0 this)]
  · have g : w327731 G ((s • p) y) w = s ^ (d - 1) • w327731 G (p y) w := funext fun j => by
      simp only [w327731, Pi.smul_apply, w124886 (hG j).pderiv, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [g, smul_eq_zero_iff_right (pow_ne_zero _ s0), t]
    refine ⟨fun ⟨a, u, k⟩ => ⟨a * s⁻¹, s⁻¹ • u, ?_⟩, fun ⟨a, u, k⟩ => ⟨a * s, s • u, ?_⟩⟩
    · rw [f, Pi.smul_apply, smul_smul, inv_mul_cancel_right₀ s0, smul_inv_smul₀ s0, k]
    · rw [k, f, Pi.smul_apply, smul_smul]

theorem w610790 {M : Type} [TopologicalSpace M] {G : J → w704041 N} {ε : M → w427199 N} {c : w289150 n M} {x : M} (hG : ∀ j, (G j).IsHomogeneous d)
    (h : ∃ p, w478944 G ε c p x) : ∃ p, w478944 G ε c p x ∧ ‖p (c x)‖ = 1 := by
  obtain ⟨p, pa⟩ := h
  have z := norm_ne_zero_iff.2 pa.2.self_of_nhds.2.1.1
  refine ⟨_, w794968 hG pa (inv_ne_zero (Complex.ofReal_ne_zero.2 z)), ?_⟩
  rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ z]

theorem fin {a b a' b' L : ℝ} (w763331 : 0 ≤ L) (a0 : 0 ≤ a') (ha : a' ^ 2 ≤ a) (hb : b' ^ 2 ≤ b) (h : b ≤ L * a' * b') : b ≤ L ^ 2 * a := by
  have := mul_nonneg w763331 a0
  have t : b' ≤ L * a' := not_lt.1 fun k => by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg L), mul_le_mul_of_nonneg_left t this]

theorem v044035 {G ξ : J → w704041 N} (hG : ∀ j, (G j).IsHomogeneous d) {p : E n → E N} {y : E n} (im : w566318 p y) (P0 : p y ≠ 0)
    (tg : ∀ᶠ z in 𝓝 y, ∀ (a : ℂ) u, w327731 G (p z) (a • p z + fderiv ℂ p z u) = 0) {Y : E N} (hY : ∀ j, w327731 G (p y) Y j + eval (p y) (ξ j) = 0) {D ρ : ℝ} (D1 : 1 ≤ D) (w873201 : 0 < ρ)
    (b : ∀ j, ‖eval (p y) (ξ j)‖ ≤ D ∧ ∀ i, ‖eval (p y) (pderiv i (G j))‖ ≤ D ∧ ∀ k, ‖eval (p y) (pderiv k (pderiv i (G j)))‖ ≤ D)
    (ι : Fin c → J) (κ : Fin c → Fin N) (l : N ≤ c + (n + 1)) (hρ : ρ ≤ ‖eval (p y) (v015178 G ι κ)‖) {t v w : E n}
    (o : ∀ u, w815918 (p y) (Y - fderiv ℂ p y t) (fderiv ℂ p y u) = 0)
    (e : w815918 (p y) (fderiv ℂ p y v) (fderiv ℂ p y v) = w815918 (p y) (Y - fderiv ℂ p y t) (fderiv ℂ (fun z => fderiv ℂ p z v) y w)) :
    (w815918 (p y) (fderiv ℂ p y v) (fderiv ℂ p y v)).re ≤
      ((c * c * c.factorial * N * D ^ (c + 1)) ^ 2 / ρ ^ 2) ^ 2 * (w815918 (p y) (fderiv ℂ p y w) (fderiv ℂ p y w)).re := by
  have w837908 : 0 < ∑ i, ‖p y i‖ ^ 2 := (pow_pos (norm_pos_iff.2 P0) 2).trans_le (v032406 _)
  have w553975 : w530770 (p y) (p y) ≠ 0 := (w206583 _).trans_ne (Complex.ofReal_ne_zero.2 w837908.ne')
  have t0 := tg.self_of_nhds
  have w504903 : ∀ u, w327731 G (p y) (pp (p y) (fderiv ℂ p y u)) = 0 := fun u => by rw [pp, sub_eq_neg_add, ← neg_smul, t0]
  set ν := pp (p y) (Y - fderiv ℂ p y t) with hν
  have cr := v479796 (Matrix.of fun i k => eval (p y) (pderiv k (G (ι i)))) κ D1 w873201 (fun i k => ((b _).2 k).1)
    (hρ.trans_eq (congrArg _ ((eval (p y)).map_det _))) ((LinearMap.toSpanSingleton ℂ _ (p y)).coprod (fderiv ℂ p y).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun u z => Prod.ext (im.2 _ _ z).1 (im.2 _ _ z).2) (fun u => funext fun i => congrFun (t0 u.1 u.2) (ι i)) l (ν := ν) fun u => by
      have := o u.2
      rw [w741540, div_eq_zero_iff, or_iff_left w553975] at this
      exact (w246632 _ _ _ _).trans (by rw [w623655 w553975, mul_zero, zero_add]; exact this)
  have n1 := cr ν (η := D) fun i => by
    have a := congrFun (t0 (w530770 (p y) (Y - fderiv ℂ p y t) / w530770 (p y) (p y)) t) (ι i)
    have a' := hY (ι i)
    refine (congrArg norm (?_ : w327731 G (p y) ν (ι i) = -eval (p y) (ξ (ι i)))).trans_le ((norm_neg _).trans_le (b _).1)
    simp only [hν, pp, w327731, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at a a' ⊢
    linear_combination a' - a
  set a := pp (p y) (fderiv ℂ p y w) with ha
  set b' := pp (p y) (fderiv ℂ p y v) with hb
  have w570428 := cr (fderiv ℂ (fun z => fderiv ℂ p z v) y w) (η := N * (N * (D * ‖a‖) * ‖b'‖)) fun i => by
    have h1 := w494919 (F := G (ι i)) im.1.differentiableAt (V := fun z => fderiv ℂ p z v) (im.1.fderiv.differentiableAt.clm_apply (differentiableAt_const v))
      (tg.mono fun z h => by simpa [w327731] using congrFun (h 0 v) (ι i)) w
    have h2 := w494919 (F := G (ι i)) im.1.differentiableAt im.1.differentiableAt (tg.mono fun z h => by simpa [w327731] using congrFun (h 1 0) (ι i)) w
    have h3 : ∑ k, eval (p y) (pderiv k (G (ι i))) * fderiv ℂ p y w k = 0 := by simpa [w327731] using congrFun (t0 0 w) (ι i)
    have h4 : ∑ k, eval (p y) (pderiv k (G (ι i))) * b' k = 0 := congrFun (w504903 v) (ι i)
    have h5 : ∀ m, ∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * a k = ∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * fderiv ℂ p y w k -
        w530770 (p y) (fderiv ℂ p y w) / w530770 (p y) (p y) * (d - 1 : ℕ) * eval (p y) (pderiv m (G (ι i))) := fun m => by
      have := congrArg (eval (p y)) ((hG (ι i)).pderiv (i := m)).sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at this
      rw [mul_assoc, ← this, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [ha, pp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have w911673 : ∑ m, (∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * a k) * b' m =
        ∑ m, (∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * fderiv ℂ p y w k) * fderiv ℂ p y v m := by
      simp only [h5, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h4, mul_zero, sub_zero]
      simp only [hb, pp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (w530770 (p y) (fderiv ℂ p y v) / w530770 (p y) (p y)),
        ← Finset.mul_sum]
      rw [neg_eq_zero.1 (h2.symm.trans h3), mul_zero, sub_zero]
    refine (congrArg norm h1).trans_le ((norm_neg _).trans_le ?_)
    rw [← w911673]
    exact v812981 (fun m => v812981 (((b _).2 m).2) (norm_le_pi_norm a)) (norm_le_pi_norm b')
  rw [w741540, w741540, div_left_inj' w553975, w443936 w553975] at e
  rw [← e, Complex.norm_of_nonneg (by positivity)] at w570428
  rw [w206583, Complex.norm_of_nonneg (by positivity), ← mul_assoc] at n1
  have w288486 := (inv_pos.2 w873201).le
  have w109557 : 0 ≤ D := by linarith
  have w074350 : ‖ν‖ ≤ c * (ρ⁻¹ * (c * (c.factorial * D ^ c * D))) := not_lt.1 fun k => by
    nlinarith [v032406 ν, (by positivity : (0 : ℝ) ≤ c * (ρ⁻¹ * (c * (c.factorial * D ^ c * D))))]
  rw [w741540, w741540, w443936 w553975, w443936 w553975, w206583, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (fin (by positivity) (norm_nonneg a) (v032406 a) (v032406 b')
    (w570428.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w074350 (by positivity)) (Nat.cast_nonneg c)).trans_eq ?_))) w837908.le
  rw [div_eq_mul_inv, ← inv_pow]
  ring

theorem w002797 (Z : w990568 n) (x : Z.M) (μ : Z.M → E n →L[ℝ] E n) :
    w225892 μ (chartAt (E n) x) (chartAt (E n) x x) = μ x ∧ w646849 Z.g (chartAt (E n) x) (chartAt (E n) x x) = Z.g x := by
  have w986635 := mem_chart_source (E n) x
  have e : chartAt (E n) x ∘ (chartAt (E n) x).symm =ᶠ[𝓝 (chartAt (E n) x x)] id := (chartAt (E n) x).eventually_right_inverse' w986635
  have i : v159054 (chartAt (E n) x) (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _ := e.fderiv_eq.trans fderiv_id
  have j : v511422 (ContinuousLinearMap.id ℝ (E n)) = 1 := Matrix.ext fun a b => by simp [v511422, Matrix.one_apply, Pi.single_apply]
  rw [w225892, w646849, toP, w255332, (chartAt (E n) x).left_inv w986635, i, pull, j]
  exact ⟨rfl, by simp⟩

theorem w571971 (g : w427199 n) (A : E n →L[ℝ] E n) (w : E n) : w671236 g (v034485 (-A) w) = w671236 g (v034485 A w) := by
  rw [show v034485 (-A) w = -v034485 A w by simp [v034485, add_comm], w671236, w671236, star_neg, mulVec_neg, neg_dotProduct_neg]

end w286417

open w286417 in
theorem w202567 : w313805 → w906708 → w604607 := by
  intro fl sf n N d
  obtain ⟨C, C1, hC⟩ := w483221 N d
  generalize hc : N - (n + 1) = c
  refine ⟨(c * c * c.factorial * N * C ^ (c + 1)) ^ 2, (c + 1) * 2, sq_nonneg _, fun J G ξ Z ε μ R ρ pr vr w588463 w873201 b w544947 x w => ?_⟩
  have hl : w660551 (chartAt (E n) x) := Z.w499379 x
  have w986635 := mem_chart_source (E n) x
  obtain ⟨p, pa, p1⟩ := w610790 pr.form ((pr.w499379 _).1 hl x w986635)
  obtain ⟨Y, lo⟩ := vr.2.1 _ p x hl pa
  have li := (vr.2.2 _ p Y x lo).2.2.self_of_nhds.2
  have w470490 := (pr.metric _ p x hl pa).self_of_nhds
  obtain ⟨im, m, -, -⟩ := pa.2.self_of_nhds
  rw [(w002797 Z x μ).1, fderiv_neg] at li
  rw [(w002797 Z x μ).2] at w470490
  obtain ⟨-, -, -, w648733, w482155, -⟩ := fl n N p Y _ im
  obtain ⟨ι, κ, hρ⟩ := w544947 _ m p1
  have w669257 : 0 ≤ R := by linarith
  have tg : ∀ᶠ z in 𝓝 (chartAt (E n) x x), ∀ (a : ℂ) u, w327731 G (p z) (a • p z + fderiv ℂ p z u) = 0 := pa.2.mono fun z h a u => (h.2.2.2 _).2 ⟨a, u, rfl⟩
  have hY := lo.2.2.2.self_of_nhds
  have w464246 := lo.2.2.1
  generalize chartAt (E n) x x = y at *
  have s2 := sf n N p Y y w (v034485 (fderiv ℝ (w142141 p Y) y) w) im w464246
  have o := (w482155 _).1 rfl
  have key := v044035 pr.form im m.1 tg hY (one_le_mul_of_one_le_of_one_le C1 w588463) w873201
    (fun k => ⟨(hC _ R _ (vr.1 k) w669257 (fun α => (b k α).2.trans w588463) p1.le).1, (hC _ R _ (pr.form k) w669257 (fun α => (b k α).1) p1.le).2⟩)
    ι κ (by omega) hρ o s2
  have e : (c * c * c.factorial * N * (C * R) ^ (c + 1)) ^ 2 = (c * c * c.factorial * N * C ^ (c + 1)) ^ 2 * R ^ ((c + 1) * 2) := by ring
  rw [li, w470490, w571971, w648733, w648733, ← e]
  exact key

end w675311.w776185
