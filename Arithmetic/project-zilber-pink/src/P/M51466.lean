import P.M15482
import P.M75275
import P.M52484
import P.M27608

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex Filter Topology
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
variable {g : ℕ}

theorem w995330 (w664351 : w878967) (w410163 : w914625) (w107538 : w951829) (alg : w765573) {M b : ℕ} (w113447 : w767388 g M b) :
    ∃ (φ : Option (w314287 g M) → w541248 g → ℂ), ∃ δ s, (∀ a, φ (some a) = w353116 M a) ∧ w703904 M (E 2 b) φ (v034202 M) δ (w354531 M) s := by
  classical
  have hM : w435135 g M := ⟨w113447.low, dvd_trans ⟨16, rfl⟩ w113447.dvd⟩
  obtain ⟨e1, e2, w694113⟩ := w410163 g M hM
  obtain ⟨w464246, d⟩ := w107538 g M hM
  have op : IsOpen (w583508 g) := (w664351 g).2.2.2.2.1
  have w774495 := w113447.w641148
  have gb := w113447.w131021
  set N := Fintype.card (w612121 g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have w285842 : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ w731930 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (w249048 (show 2 ≤ 3 by norm_num) (g + 8)).trans (w113447.low.trans w113447.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have w462446 : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (w938564 w774495 (((Le.v570375 le_rfl).mul Le.v952775).v558824 h))
  have w277002 : 65536 ≤ b := w774495
  let φ : Option (w314287 g M) → w541248 g → ℂ := fun o => o.elim (fun v => (w532075 M v).det⁻¹) (w353116 M)
  have w057762 : ∀ {k f}, v921748 (w353116 M) k f → v921748 φ k f := fun h => h.rename some fun _ => rfl
  have pd : v921748 (w353116 M) (N * 200) fun v => (w532075 M v).det := v921748.det fun p k => (d p).2.1 k
  have w974855 : ∀ v ∈ w583508 g, (w532075 M v).det ≠ 0 := fun v w573381 => (w694113 v w573381).2.2.1
  have w584435 : ∀ k p, v921748 φ (1 + N * 200) fun v => (w532075 M v)⁻¹ k p := fun k p =>
    ((v921748.v910903 (φ := φ) none).mul (w057762 (v921748.det (A := fun v => (w532075 M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [v921748.const _, (d i).2.1 j]))).congr fun v _ => w386523 _ k p
  let δ : w612121 g → w541248 g → w541248 g := fun k v => ∑ p, (w532075 M v)⁻¹ k p • w689064 M p v
  have fd : ∀ (f : w541248 g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (w532075 M v)⁻¹ k p * fderiv ℂ f v (w689064 M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (w131384 (X := 0) (b' := 0) op w464246 (fun a => (v921748.const 0).congr fun _ _ => by simp) pd).1
  choose Ω w513823 w976298 using fun p => (d p).2.2
  refine ⟨φ, δ, fun v => (w744651 M v)⁻¹, fun _ => rfl, ?_, ?_, e1, fun k v w573381 => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (w532075 M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v w573381 i j => ?_⟩, fun v w573381 => ?_,
    fun i j v w573381 => ?_, ?_, fun c => ⟨some (.inl c), fun v w573381 => ⟨inv_ne_zero (w273378 w410163 hM w573381 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact w113447.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (w938564 w774495 ?_)
    repeat' first | exact Le.v570375 hm | exact Le.v570375 gb | (apply Le.v458496; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v w573381 => (ad v w573381).fun_inv (w974855 v w573381), w464246 a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (w974855 v w573381).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, v921748 φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (w689064 M p v) := fun p => by
      rcases a with _ | a
      · refine (((w057762 (w131384 op w464246 (d p).1 pd).2).mul ((v921748.v910903 none).mul (v921748.v910903 none))).v480196).congr fun v w573381 => ?_
        exact (v541060.comp ⟨ad v w573381, rfl⟩ (analyticAt_inv (w974855 v w573381)) (hasDerivAt_inv (w974855 v w573381))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (w057762 ((d p).1 a)).mono (by omega)
    exact ((v921748.v078602 Finset.univ fun p => (w584435 k p).mul (this p)).mono (w462446 (by omega))).congr fun v _ => fd _ k v
  · exact ((v921748.v078602 Finset.univ fun p => (w584435 k p).mul (w057762 (w513823 p i j))).mono (w462446 (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [w976298 p v w573381, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have w523663 := (w694113 v w573381).2.1
    have h2 := mul_nonsing_inv _ w523663.isUnit
    have h3 : (w469781 M v)⁻¹ᵀ * (w469781 M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (v817012 M v)ᵀ = v817012 M v := by ext i j; simp [v817012, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, w625279]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [w354531, fromBlocks_multiply]
    · simpa [w354531, fromBlocks_multiply] using w523663
  · obtain ⟨w456038, w475049, w303567⟩ := e2 i j v w573381
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast w462446 (a := 4) (by omega)
    exact ⟨w456038, w475049.trans this, fun Δ => (w303567 Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, w456038, w475049, w303567⟩ := alg g M b w113447 _ _ (v921748.const 1) (pd.mono w285842) w974855
      exact ⟨P, w456038, up w475049, fun v w573381 => by have := w303567 v w573381; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, w456038, w475049, w303567⟩ := alg g M b w113447 _ _ ((v921748.v910903 a).mono (by omega)) (v921748.const 1) fun _ _ => one_ne_zero
      exact ⟨P, w456038, up w475049, fun v w573381 => by have := w303567 v w573381; simp only [div_one] at this; exact this⟩
  · rw [← ((w664351 g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

theorem w992191 (M : ℕ) (v : w541248 g) (i j : Fin g) : w469781 M v i j = w354531 M v (.inr j) (.inr i) ∧
    v674267 M v i j = (2 * Real.pi * I)⁻¹ * ((w354531 M v).toBlocks₂₂.det⁻¹ * ((w354531 M v).toBlocks₂₂.adjugate * (w354531 M v).toBlocks₂₁) i j) := by
  have a : (w354531 M v).toBlocks₂₂ = (w469781 M v)ᵀ := by simp [w354531, fromBlocks_multiply]
  have b : (w354531 M v).toBlocks₂₁ = (2 * Real.pi * I : ℂ) • (v817012 M v * (w469781 M v)⁻¹) := by simp [w354531, fromBlocks_multiply]
  refine ⟨(congrFun₂ a j i).symm, ?_⟩
  rw [a, b, v674267, transpose_nonsing_inv, Matrix.mul_assoc, Matrix.inv_def (w469781 M v)ᵀ, Ring.inverse_eq_inv', Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

end w299695.P

namespace w056784.C
open w810138 w299695 w299695.P w299695.w061498 Matrix
open w810138.w468798 (w541248 w612121 sym)

theorem w401125 {g : ℕ} {u v : w541248 g} (e : sym u = sym v) : u = v :=
  funext fun p => (w576719 _ p.2).symm.trans ((congrFun₂ e _ _).trans (w576719 _ p.2))

theorem w916909 {g : ℕ} (t : w061498.w632472 g → ℝ) : v458770 t ∈ w583508 g := (w058890 (Metric.mem_closedBall_self (by positivity))).1

theorem w553324 (g : ℕ) (v : w541248 g) (h : w537918 (sym v)) : v ∈ w583508 g := by
  obtain ⟨t, e⟩ := w911277 (ψ := fun _ => 0) (T := v458770) (fun p u _ => ⟨analyticAt_const, by simp, fun Δ => by
    rw [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)⟩) (fun t => ⟨w916909 t, add_zero _⟩) h
  exact w401125 e ▸ w916909 t

theorem w337291 (w664351 : w878967) (w410163 : w914625) (w107538 : w951829) (alg : w765573) (w410578 : w751117) : v208488 := by
  refine ⟨w553324, fun g M b₀ w113447 => ?_⟩
  obtain ⟨w484959, adj, lin, -, w055909⟩ := w933413.all
  obtain ⟨φ, δ, s, hφ, h⟩ := w995330 w664351 w410163 w107538 alg w113447
  obtain ⟨n1, w570428, w074350, w809400⟩ := w246428 (w718892 2 (w113447.low.trans w113447.le.1))
  have w774495 : 65536 ≤ E 2 b₀ := w113447.w641148.E 2
  have w810668 : E (1 + 2) b₀ ≤ E 4 b₀ := up le_rfl
  rw [w579519] at w074350 w809400
  change _ ≤ E 3 b₀ at w074350 w809400
  change E 3 b₀ ≤ _ at w810668
  generalize E 3 b₀ = B at w074350 w809400 w810668 ⊢
  generalize E 4 b₀ = B' at w810668 ⊢
  generalize E 2 b₀ = b at h n1 w570428 w074350 w809400 w774495
  have w747348 : 500 * b ≤ B := by nlinarith
  obtain ⟨T, w255866, w975152, w861890, Ti, w842519, w599387⟩ := w973498 h.small h.dual
  obtain ⟨L₁, a1, a2, a3, w560602⟩ := w586911 w484959 adj w055909 h n1 w074350 w255866 w975152 w842519
  obtain ⟨L₂, c1, c2, w915672, w905775⟩ := w651658 lin w055909 h n1 w570428 w074350 w809400 w255866 w975152 w842519 (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (w002935 g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    w599387 t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 w560602
  have g2 : ∀ i j, w476770 L₂ 4 fun t => (w354531 M (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (w975152 t).1).2
  obtain ⟨L₃, d1, d2, d3, w485701⟩ := w854623 adj w055909 (by omega) (show 4 * b ≤ B by omega)
    (w927711 (w078571 g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) w915672 w905775
  refine ⟨w061498.w632472 g, inferInstance, inferInstance, L₃, T, by rw [Fintype.card_sum, two_mul], w485701, fun f hf => (d3 f hf).1,
    fun t => ⟨(w975152 t).1, Ti t⟩, fun v w573381 => (w861890 _ w573381).imp fun _ => w401125, fun p => ?_, fun a => ?_⟩
  · have e : ∀ t, T t p = ((w354531 M (T t)).toBlocks₂₂.det)⁻¹ *
        ((w354531 M (T t)).toBlocks₁₂ * (w354531 M (T t)).toBlocks₂₂.adjugate) p.1.1 p.1.2 := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2, w576719 _ p.2]
    rw [funext e]
    exact w927711 (w954601 d2 (w789916 d1 (w284301 (fun i j => c2 (.inl i) (.inr j)) (w709032 g2) _ _)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨P, p1, p2⟩ := w410578 g M ⟨w113447.low, dvd_trans ⟨16, rfl⟩ w113447.dvd⟩ a.1 a.2.1 a.2.2 none none
    have e : ∀ t, w097175 M a (T t, 0) = MvPolynomial.eval (fun c => w924294 M c (T t)) P := fun t => by
      rw [← p2 _ (w975152 t).1]
      simp only [w097175, w337609, dotProduct_zero, Complex.exp_zero, mul_one, show ∀ u, w544947 (g := g) none u = 1 from fun _ => rfl]
    rw [funext e]
    refine w927711 ((w055909 _ L₃ (5 * b) 100 0 0).2.2.2.1 _ (fun c t => w924294 M c (T t)) P ?_ p1) (by omega)
    rintro (c | c | c)
    · exact w927711 (w789916 d1 (w789916 c1 (hφ c ▸ a2 (some c)))) (by omega)
    · simp only [w924294, Sum.elim_inr, Sum.elim_inl, (w992191 M _ c.1 c.2).1]
      exact w927711 (w789916 d1 (c2 _ _)) (by omega)
    · simp only [w924294, Sum.elim_inr, (w992191 M _ c.1 c.2).2]
      exact w927711 (w936598 _ (w954601 d2 (w789916 d1 (w284301 (w709032 g2) (fun i j => c2 (.inr i) (.inl j)) _ _))))
        (by rw [Fintype.card_fin]; omega)

end w056784.C
