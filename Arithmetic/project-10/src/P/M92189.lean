module
public import P.M15497
public import P.M61364

@[expose] public section

namespace w387988

open UpperHalfPlane CongruenceSubgroup ModularForm Function
open scoped MatrixGroups ModularForm

open w387988.w356729

private noncomputable def v171233 (G : ℍ → ℂ) (τ : ℍ) : Fin 3 → ℂ :=
  ![ModularForm.E₄ τ, ModularForm.E₆ τ, G τ]

private noncomputable def w031451 (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else -(2 * k / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ)

private lemma w055598 {k : ℕ} (hk : 3 ≤ k) (w053627 : Even k) :
    w396395 1 (ModularForm.E hk)
      (PowerSeries.map (algebraMap ℚ ℂ) (w031451 k)) := by
  intro τ
  have := ModularForm.hasSum_qExpansion (ModularForm.E hk) one_pos (by simp) τ
  convert this using 2 with m
  rw [EisensteinSeries.E_qExpansion_coeff hk w053627 m]
  simp only [w031451, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> push_cast <;> rfl

private lemma w682884 (w775088 : w338548) {M : ℕ} (hM : 5 ≤ M)
    (g : CuspForm (Gamma1 M) 2) (w774495 : ℕ → ℤ) (hbg : ∀ n, (qExpansion 1 g).coeff n = w774495 n)
    (κ : ℂ) (hκ : κ ≠ 0) (bG : ℕ → ℤ)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ => (bG n : ℂ) * Periodic.qParam 1 τ ^ n)
      (κ * w202921 M τ)) :
    ∃ (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ),
      (∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) ∧
      (∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4) ∧
      (∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (v171233 (fun τ => κ * w202921 M τ) τ) ≠ 0) ∧
      ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (v171233 (fun τ => κ * w202921 M τ) τ)) *
        g τ ^ 2 = ∑ β ∈ t, (b β : ℂ) * mono β (v171233 (fun τ => κ * w202921 M τ) τ) := by
  classical
  set w239167 : ℍ → ℂ := fun τ => κ * w202921 M τ with w654377
  set g' : ModularForm (Gamma1 M) 2 := CuspForm.toModularFormₗ g
  have hg2 : ∀ τ, (g'.mul g') τ = g τ ^ 2 := fun τ => by
    rw [sq]
    rfl
  obtain ⟨A, B, k, hA, hB, ⟨w416359, w551961⟩, hrel⟩ := w775088 M (g'.mul g') hM
  set Q : Fin 3 → PowerSeries ℚ := ![w031451 4, w031451 6,
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk bG)] with hQ
  set w775350 : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk w774495) with w850544
  set ι : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) with hι
  have w775879 : ∀ i, w396395 1 (fun τ => v171233 w239167 τ i) (ι (Q i)) := by
    intro i
    fin_cases i
    · exact w055598 (k := 4) (by norm_num) (by decide)
    · exact w055598 (k := 6) (by norm_num) (by decide)
    · intro τ
      simpa [v171233, Q, ι, PowerSeries.coeff_map, w239167] using hG τ
  have hgexp : w396395 1 (g : ℍ → ℂ) (ι w775350) := by
    intro τ
    have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
    have := ModularForm.hasSum_qExpansion g one_pos (by simp) τ
    simpa [w775350, ι, PowerSeries.coeff_map, hbg] using this
  have hmono : ∀ α, w396395 1 (fun τ => mono α (v171233 w239167 τ)) (ι (mono α Q)) := by
    intro α
    rw [v146988]
    exact w396395.mono one_pos w775879 α
  have w310101 : ∀ (u : Finset (Fin 3 →₀ ℕ)) (e : (Fin 3 →₀ ℕ) → ℂ),
      w396395 1 (fun τ => ∑ α ∈ u, e α * mono α (v171233 w239167 τ))
        (∑ α ∈ u, PowerSeries.C (e α) * ι (mono α Q)) :=
    fun u e => w664493 u _ _ fun α _ => (hmono α).v305283 (e α)
  set c : (Fin 3 →₀ ℕ) → ℂ := fun α => A.coeff α / κ ^ α 2 with hc
  set d : (Fin 3 →₀ ℕ) → ℂ := fun β => B.coeff β / κ ^ β 2 with hd
  have heval : ∀ (P : MvPolynomial (Fin 3) ℂ) (τ : ℍ),
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, w202921 M τ] P =
        ∑ α ∈ P.support, P.coeff α / κ ^ α 2 * mono α (v171233 w239167 τ) := by
    intro P τ
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [mono, v171233, w239167, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow]
    field_simp
  have w819663 : (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)) * (ι w775350 * ι w775350) =
      ∑ β ∈ B.support, PowerSeries.C (d β) * ι (mono β Q) := by
    refine w396395.v633342 one_pos ((w310101 _ c).mul one_pos (hgexp.mul one_pos hgexp)) ?_
    convert w310101 B.support d using 1
    funext τ
    rw [← heval B τ, ← hrel τ, heval A τ, hg2 τ, sq]
  have w639332 : ∀ n, ∑ α ∈ A.support, c α * (((mono α Q * (w775350 * w775350)).coeff n : ℚ) : ℂ) =
      ∑ β ∈ B.support, d β * (((mono β Q).coeff n : ℚ) : ℂ) := by
    intro n
    have := congrArg (PowerSeries.coeff n) w819663
    simpa [Finset.sum_mul, mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      map_sum, ι] using this
  have w671926 : ∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q) ≠ 0 := by
    intro h0
    apply w551961
    rw [heval A w416359]
    have h1 := w310101 A.support c w416359
    rw [h0] at h1
    have h2 : HasSum (fun _ : ℕ => (0 : ℂ)) (∑ α ∈ A.support, c α * mono α (v171233 w239167 w416359)) := by
      simpa using h1
    exact h2.unique hasSum_zero
  obtain ⟨n0, w143865⟩ : ∃ n, (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)).coeff n ≠ 0 := by
    by_contra! H
    exact w671926 (PowerSeries.ext fun n => by simpa using H n)
  set v : ℂ := ∑ α ∈ A.support, c α * (((mono α Q).coeff n0 : ℚ) : ℂ) with w573381
  have w961853 : v ≠ 0 := by
    simpa [v, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι] using w143865
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ v ≠ 0 := by
    by_contra! H
    exact w961853 ((Module.forall_dual_apply_eq_zero_iff ℚ v).mp H)
  have w422104 : ∀ (z : ℂ) (r : ℚ), φ (z * (r : ℂ)) = φ z * r := by
    intro z r
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  set a : (Fin 3 →₀ ℕ) → ℚ := fun α => φ (c α) with ha
  set b : (Fin 3 →₀ ℕ) → ℚ := fun β => φ (d β) with hb
  have w226450 : ∑ α ∈ A.support, PowerSeries.C (a α) * (mono α Q * (w775350 * w775350)) =
      ∑ β ∈ B.support, PowerSeries.C (b β) * mono β Q := by
    ext n
    have := congrArg φ (w639332 n)
    simp only [map_sum, w422104] at this
    simpa [PowerSeries.coeff_C_mul, map_sum, a, b] using this
  have hw : ∀ {P : MvPolynomial (Fin 3) ℂ} {m : ℕ}, P.IsWeightedHomogeneous ![4, 6, 4] m →
      ∀ α ∈ P.support, 4 * α 0 + 6 * α 1 + 4 * α 2 = m := by
    intro P m hP α hα
    have := hP (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, mul_comm] using this
  refine ⟨A.support, B.support, a, b, k, hw hA, hw hB, ?_, ?_⟩
  · by_contra! H
    have h1 : w396395 1 (fun _ => 0) (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) *
        ι (mono α Q)) := fun τ => by
      convert w310101 A.support (fun α => (a α : ℂ)) τ using 1
      exact (H τ).symm
    have h0 := congrArg (PowerSeries.coeff n0) (w396395.v500185 one_pos h1)
    apply hφ
    have h3 : φ v = ∑ α ∈ A.support, a α * (mono α Q).coeff n0 := by
      simp only [v, map_sum, w422104, a]
    rw [h3]
    exact_mod_cast (by simpa [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι]
      using h0 : ∑ α ∈ A.support, ((a α : ℚ) : ℂ) * (((mono α Q).coeff n0 : ℚ) : ℂ) = 0)
  · intro τ
    have hL := (w310101 A.support (fun α => (a α : ℂ))).mul one_pos (hgexp.mul one_pos hgexp)
    have hR := w310101 B.support (fun β => (b β : ℂ))
    have w646408 : (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) * ι (mono α Q)) * (ι w775350 * ι w775350) =
        ∑ β ∈ B.support, PowerSeries.C ((b β : ℚ) : ℂ) * ι (mono β Q) := by
      have := congrArg ι w226450
      simpa [map_sum, map_mul, Finset.sum_mul, mul_assoc, ι] using this
    have h1 := hL τ
    rw [w646408] at h1
    rw [sq]
    exact h1.unique (hR τ)

private lemma w323686 (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) (j : ℂ) (x : Fin 3 → ℂ) :
    ∑ α ∈ s, (a α : ℂ) * mono α ![j ^ 4 * x 0, j ^ 6 * x 1, j ^ 4 * x 2] =
      j ^ k * ∑ α ∈ s, (a α : ℂ) * mono α x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [w055738, hs α hα]
  ring

private lemma w003180 {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = denom γ τ ^ k * f τ :=
  SlashInvariantForm.slash_action_eqn'' f (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ

private lemma w066119 (G : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    v171233 G (γ • τ) = ![denom γ τ ^ 4 * v171233 (G ∣[(4 : ℤ)] γ) τ 0,
      denom γ τ ^ 6 * v171233 (G ∣[(4 : ℤ)] γ) τ 1,
      denom γ τ ^ 4 * v171233 (G ∣[(4 : ℤ)] γ) τ 2] := by
  have hd := denom_ne_zero γ τ
  have h4 := w003180 ModularForm.E₄ γ τ
  have w911673 := w003180 ModularForm.E₆ γ τ
  have hG : (G ∣[(4 : ℤ)] γ) τ = G (γ • τ) * denom γ τ ^ (-4 : ℤ) := SL_slash_apply _ _ _
  generalize denom γ τ = j at hd h4 w911673 hG
  ext m
  fin_cases m
  · simpa [v171233] using h4
  · simpa [v171233] using w911673
  · simp only [v171233, Fin.reduceFinMk, Matrix.cons_val]
    rw [hG, zpow_neg]
    field_simp

private lemma w982467 (g G : ℍ → ℂ) (γ : SL(2, ℤ)) (c : ℂ)
    (hg : g ∣[(2 : ℤ)] γ = c • g)
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (v171233 G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (v171233 G τ)) (τ : ℍ) :
    (∑ α ∈ s, (a α : ℂ) * mono α (v171233 (G ∣[(4 : ℤ)] γ) τ)) * c ^ 2 * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (v171233 (G ∣[(4 : ℤ)] γ) τ) := by
  have hd := denom_ne_zero γ τ
  have h1 := hrel (γ • τ)
  have w741465 : (g ∣[(2 : ℤ)] γ) τ = g (γ • τ) * denom γ τ ^ (-2 : ℤ) := SL_slash_apply _ _ _
  rw [hg] at w741465
  rw [w066119, w323686 s a k hs, w323686 t b (k + 4) ht] at h1
  generalize denom γ τ = j at hd h1 w741465
  simp only [Pi.smul_apply, smul_eq_mul, zpow_neg] at w741465
  have w750997 : g (γ • τ) = j ^ 2 * (c * g τ) := by
    rw [w741465]
    field_simp
  rw [w750997] at h1
  have hj : j ^ (k + 4) ≠ 0 := pow_ne_zero _ hd
  apply mul_left_cancel₀ hj
  rw [← h1]
  ring

private lemma w939988 {M N : ℕ} (g : CuspForm (Gamma1 M) 2) (G : ℍ → ℂ) (z : ℂ)
    (hg : (g : ℍ → ℂ) ∣[(2 : ℤ)] w851535 N = z • (g : ℍ → ℂ))
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (v171233 G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (v171233 G τ)) (i : ℕ) :
    (∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (v171233 (G ∣[(4 : ℤ)] (w851535 N ^ i)) τ)) *
      (z ^ i) ^ 2 * g τ ^ 2 =
        ∑ β ∈ t, (b β : ℂ) * mono β (v171233 (G ∣[(4 : ℤ)] (w851535 N ^ i)) τ)) ∧
    ((∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (v171233 G τ) ≠ 0) →
      ∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (v171233 (G ∣[(4 : ℤ)] (w851535 N ^ i)) τ) ≠ 0) := by
  have hgi : ∀ n : ℕ, (g : ℍ → ℂ) ∣[(2 : ℤ)] (w851535 N ^ n) = z ^ n • (g : ℍ → ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hg, smul_smul, pow_succ]
  refine ⟨w982467 g G _ _ (hgi i) s t a b k hs ht hrel, ?_⟩
  rintro ⟨τ₀, w242663⟩
  refine ⟨(w851535 N ^ i)⁻¹ • τ₀, fun h0 => w242663 ?_⟩
  have := w066119 G (w851535 N ^ i) ((w851535 N ^ i)⁻¹ • τ₀)
  rw [smul_inv_smul] at this
  rw [this, w323686 s a k hs, h0, mul_zero]

private lemma w278935 {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} {c : Fin 3 → PowerSeries ℂ}
    (h0 : w396395 h ModularForm.E₄ (c 0)) (h1 : w396395 h ModularForm.E₆ (c 1))
    (h2 : w396395 h G (c 2)) (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) :
    w396395 h (fun τ => ∑ α ∈ s, (a α : ℂ) * mono α (v171233 G τ))
      (∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α c) := by
  refine w664493 s _ _ fun α _ => ?_
  have hF : ∀ j, w396395 h (![⇑ModularForm.E₄, ⇑ModularForm.E₆, G] j) (c j) := by
    intro j; fin_cases j <;> assumption
  refine ((w396395.mono hh hF α).v305283 (a α : ℂ)).congr fun τ => ?_
  congr 2
  funext j; fin_cases j <;> rfl

theorem w849503 : w119954 := by
  intro w775088 w354342 M h _ g b t w240610 w527116 hg0 hb w273139 u
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · have : h = 1 := by have := NeZero.pos h; omega
    subst this
    exact Subsingleton.elim _ _
  obtain ⟨κ, hκ, hE⟩ := w354342
  obtain ⟨bG, r, hG, hS⟩ := hE M h w240610 (by omega)
  have w685679 : 5 ≤ M := by have := Nat.div_le_self M h; omega
  obtain ⟨s, tt, a, w128421, k, hs, ht, w713276, hrel⟩ := w682884 w775088 w685679 g b hb κ hκ bG hG
  set N := M / h with hN
  set w639849 : ℍ → ℂ := fun τ => κ * w202921 M τ with hGf
  have w180800 : (0 : ℝ) < h := by exact_mod_cast NeZero.pos h
  have hpos : 0 < h := NeZero.pos h
  have w344585 : ∀ (i : ℕ) (τ : ℍ), (w639849 ∣[(4 : ℤ)] (w851535 N ^ i)) τ =
      κ * (w202921 M ∣[(4 : ℤ)] (w851535 N ^ i)) τ := by
    intro i τ
    have : w639849 = κ • w202921 M := rfl
    rw [this, SL_smul_slash]
    rfl
  let S : ℕ → PowerSeries ℂ := fun i => PowerSeries.mk fun n =>
    ∑ d : ZMod h, (r n (i * d) : ℂ) * ZMod.stdAddChar d
  have w631519 : ∀ i : ℕ, i.Coprime h → w396395 h (w639849 ∣[(4 : ℤ)] (w851535 N ^ i)) (S i) := by
    intro i hi τ
    simpa [S, w344585, PowerSeries.coeff_mk] using hS i hi τ
  let w261417 : PowerSeries ℚ := w714743 h (w031451 4)
  let w036596 : PowerSeries ℚ := w714743 h (w031451 6)
  have w370334 : w396395 h ModularForm.E₄ (PowerSeries.map (algebraMap ℚ ℂ) w261417) := by
    simpa [w261417, w196349] using (w055598 (k := 4) (by norm_num) (by decide)).w714743 hpos
  have w952345 : w396395 h ModularForm.E₆ (PowerSeries.map (algebraMap ℚ ℂ) w036596) := by
    simpa [w036596, w196349] using (w055598 (k := 6) (by norm_num) (by decide)).w714743 hpos
  have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
  have hg1 : w396395 1 g (qExpansion 1 g) := fun τ =>
    ModularForm.hasSum_qExpansion g one_pos (by simp) τ
  let w413114 : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk b)
  have w407423 : PowerSeries.map (algebraMap ℚ ℂ) w413114 = qExpansion 1 g := by
    ext n
    simp [w413114, hb]
  let w288485 : PowerSeries ℚ := w714743 h (w413114 * w413114)
  let w564571 : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) w288485
  have hg2 : w396395 h (fun τ => g τ ^ 2) w564571 := by
    have := ((hg1.mul one_pos hg1).w714743 hpos).congr fun τ => (sq (g τ)).symm
    simpa [w564571, w288485, w196349, w407423] using this
  have w688451 : w564571 ≠ 0 := by
    have hq : qExpansion 1 g ≠ 0 := by
      intro h0
      apply hg0
      ext τ
      simpa [h0] using (hg1 τ).tsum_eq.symm
    simp only [w564571, w288485, w196349, map_mul, w407423]
    exact w888769 hpos (mul_ne_zero hq hq)
  let V : (ZMod h)ˣ → Fin 3 → PowerSeries ℂ := fun w =>
    ![PowerSeries.map (algebraMap ℚ ℂ) w261417, PowerSeries.map (algebraMap ℚ ℂ) w036596,
      S ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val]
  let X : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α (V w)
  let Y : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ β ∈ tt, PowerSeries.C (w128421 β : ℂ) * mono β (V w)
  have hz : ∀ (x : ZMod h) (n : ℕ), ZMod.stdAddChar x ^ n = ZMod.stdAddChar ((n : ZMod h) * x) :=
    fun x n => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hB : ∀ w : (ZMod h)ˣ,
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * w564571 -
        Y w = 0 := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val := ⟨_, rfl⟩
    have hcop : i.Coprime h := hi ▸ ZMod.val_coe_unit_coprime _
    obtain ⟨w881007, -⟩ := w939988 g w639849 (ZMod.stdAddChar t) w273139 s tt a w128421 k hs ht hrel i
    have w498175 := w631519 i hcop
    subst hi
    have hX := w278935 (c := V w) w180800 w370334 w952345 w498175 s a
    have hY := w278935 (c := V w) w180800 w370334 w952345 w498175 tt w128421
    have w808970 : (ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2 =
        ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h)) := by
      rw [← pow_mul, hz]
      congr 1
      push_cast [ZMod.natCast_val, ZMod.cast_id]
      ring
    have hc := w482587 (h : ℝ) ((ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2)
    rw [w808970] at hc
    have w264725 := ((hX.mul w180800 hc).mul w180800 hg2).v121055 hY
    have h0 : w396395 h (fun _ => 0)
        (X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * w564571 -
          Y w) :=
      w264725.congr fun τ => by
        have := w881007 τ
        rw [w808970] at this
        rw [this, sub_self]
    exact w396395.v500185 w180800 h0
  let CP : PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) := PowerSeries.map Polynomial.C
  let T : PowerSeries (Polynomial ℚ) := PowerSeries.mk fun n =>
    ∑ d : ZMod h, Polynomial.C (r n d) * Polynomial.X ^ d.val
  let w571252 : Fin 3 → PowerSeries (Polynomial ℚ) := ![CP w261417, CP w036596, T]
  let Φ : PowerSeries (Polynomial ℚ) :=
    (∑ α ∈ s, PowerSeries.C (Polynomial.C (a α)) * mono α w571252) *
      PowerSeries.C (Polynomial.X ^ (2 * t).val) * CP w288485 -
    ∑ β ∈ tt, PowerSeries.C (Polynomial.C (w128421 β)) * mono β w571252
  let ev : (ZMod h)ˣ → PowerSeries (Polynomial ℚ) →+* PowerSeries ℂ := fun w =>
    PowerSeries.map (Polynomial.aeval (ZMod.stdAddChar (w : ZMod h))).toRingHom
  have w887566 : ∀ w (Q : PowerSeries ℚ), ev w (CP Q) = PowerSeries.map (algebraMap ℚ ℂ) Q := by
    intro w Q
    ext n
    simp [ev, CP]
  have w115290 : ∀ w, (fun j => ev w (w571252 j)) = V w := by
    intro w
    funext j
    fin_cases j
    · exact w887566 w w261417
    · exact w887566 w w036596
    · ext n
      simp only [ev, w571252, T, V, S, PowerSeries.coeff_map]
      simp [map_sum, w827494]
  have w000881 : ∀ w, ev w Φ =
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) * w564571 - Y w := by
    intro w
    have w383266 : ∀ q : ℚ, ev w (PowerSeries.C (Polynomial.C q)) = PowerSeries.C (q : ℂ) := by
      intro q
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp
    have w655024 : ev w (PowerSeries.C (Polynomial.X ^ (2 * t).val)) =
        PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) := by
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
      rw [hz, ZMod.natCast_zmod_val, mul_comm]
    simp only [Φ, map_sub, map_mul, map_sum, v146988, w115290, w887566, w383266, w655024, X, Y, w564571]
  have w039659 : ev 1 Φ = 0 := by
    rw [w000881]
    simpa using hB 1
  have w959934 : ∀ w, ev w Φ = 0 := by
    intro w
    ext n
    have h1 := congrArg (PowerSeries.coeff n) w039659
    simp only [ev, PowerSeries.coeff_map, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Units.val_one] at h1 ⊢
    exact w554024 h1 w
  have key := (w000881 u).symm.trans (w959934 u)
  have w362322 := hB u
  have w815779 : X u ≠ 0 := by
    obtain ⟨-, hne'⟩ := w939988 g w639849 (ZMod.stdAddChar t) w273139 s tt a w128421 k hs ht hrel
      ((u⁻¹ : (ZMod h)ˣ) : ZMod h).val
    obtain ⟨w565506, hτ1⟩ := hne' w713276
    exact (w278935 (c := V u) w180800 w370334 w952345 (w631519 _ (ZMod.val_coe_unit_coprime _)) s a).v915263
      hτ1
  have hdiff : X u * w564571 * (PowerSeries.C (ZMod.stdAddChar (2 * t * (u : ZMod h))) -
      PowerSeries.C (ZMod.stdAddChar (2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)))) = 0 := by
    linear_combination key - w362322
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact absurd h0 (mul_ne_zero w815779 w688451)
  · have h1 := congrArg (PowerSeries.coeff 0) (sub_eq_zero.mp h0)
    simp only [PowerSeries.coeff_zero_C] at h1
    have h2 := ZMod.injective_stdAddChar h1
    have hu : ((u⁻¹ : (ZMod h)ˣ) : ZMod h) * u = 1 := Units.inv_mul u
    calc 2 * t * ((u : ZMod h) ^ 2 - 1)
        = (2 * t * (u : ZMod h) - 2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)) * u := by
          linear_combination (2 * t) * hu
      _ = 0 := by rw [h2, sub_self, zero_mul]

end w387988
