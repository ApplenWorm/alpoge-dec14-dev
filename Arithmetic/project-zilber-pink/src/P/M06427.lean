import P.M58693
import P.M05032
import P.M72625
import P.M31925
import P.M22858
import P.M35708

set_option autoImplicit false

noncomputable section
namespace w810138.N
open w810138.w052580 w439130.w611278 Matrix Complex MvPolynomial

theorem w276103 : w960567.w486979 fun g => 1 / (v040221 g : ℝ) := fun g =>
  ⟨by have := w546157 g; positivity, fun τ hτ => by
    obtain ⟨γ, h⟩ := w638563 τ hτ
    obtain ⟨hs, r1, r2, w080042, w773159⟩ := w328104 h
    exact ⟨γ.1, γ.2, r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hs.1.apply i j] at this), w080042, w773159⟩⟩

theorem w495338 (g : ℕ) : 0 < w413882 g := Nat.succ_pos _

theorem w042119 : w960567.w269228 w413882 := by
  have h := w478942 _ _ w998996 w276103
    (w510488 _ w282400 w847109 w417382 w340673)
    w004208
  intro g a b ha hb
  have hr : (v040221 g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (w546157 g).ne'
  have hle : max (⌈2 * (((g : ℝ) + 3 * ((g : ℝ) + 1)) / (1 / (v040221 g : ℝ)) ^ 2)⌉₊ + 1) 1 ≤ w413882 g :=
    max_le (Nat.succ_le_succ (Nat.ceil_le.2 (le_of_eq (by push_cast; field_simp; ring)))) (w495338 g)
  exact h g a b (hle.trans ha) (hle.trans hb)

theorem w968571 (g n : ℕ) (hn : n = w413882 g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ k : ℕ,
    ∀ F, w182735 ((k + 1) * (2 * n) ^ 2) τ F → v208099 (2 * n) (k + 1) τ F := by
  have h := w042119 g
  rw [← hn] at h
  obtain ⟨N₀, rfl⟩ : ∃ N₀, n = N₀ + 1 := ⟨_, hn⟩
  intro τ hτ
  have hle : N₀ + 1 ≤ (2 * (N₀ + 1)) ^ 2 := by nlinarith
  have h1 : ∀ F, w182735 ((2 * (N₀ + 1)) ^ 2) τ F → v208099 (2 * (N₀ + 1)) 1 τ F := fun F hF =>
    w075794 (by rintro _ ⟨u, rfl⟩; exact w435486 (by omega) hτ u)
      (w847109 g _ τ (by positivity) hτ F hF)
  intro k
  induction k with
  | zero => intro F hF; rw [zero_add, one_mul] at hF; exact h1 F hF
  | succ k ih =>
    intro F hF
    rw [add_mul (k + 1), one_mul] at hF
    refine w075794 ?_ (h _ _ (hle.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) hle τ hτ F hF)
    rintro _ ⟨f, f', hf, hf', rfl⟩
    obtain ⟨P, hP, e⟩ := ih f hf
    obtain ⟨Q, hQ, e'⟩ := h1 f' hf'
    exact ⟨P * Q, hP.mul hQ, fun w => by simp [e, e']⟩

theorem w718096 (g n : ℕ) (en : n = w413882 g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    v818778.w889322 (w352600 (2 * n) τ) := by
  have h := w968571 g n en
  have hn : 0 < n := en ▸ w495338 g
  intro τ hτ
  have hN : 0 < 2 * n := by omega
  have hN' : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hd := fun c => w250189 g (2 * n) τ c hτ
  refine ⟨?_, fun z s v w573381 => ?_, fun w a b => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := w049857 g (2 * n) τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : w574215 g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, w730529, w352600] using this
  · have hl := Fintype.linearIndependent_iff.1 (w439130.w611278.w949397.w574557 g (2 * n) τ z hN ⟨n, rfl⟩ hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← w573381]
        congr 1
        ext c
        have e1 : fderiv ℂ (w352600 (2 * n) τ) z v c =
            fderiv ℂ (fun w => w304546 (2 * n) τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => w304546 (2 * n) τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] w935068 g (2 * n) → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩
  · obtain ⟨P, hP, e⟩ := h τ hτ 7
      (fun x => w304546 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x - w) a *
        w304546 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x + w) b)
      ⟨((hd a).comp (by fun_prop)).mul ((hd b).comp (by fun_prop)), fun m x => ⟨by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, w463226 hN hτ.1], by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, w450118 hN hτ.1]
        rw [mul_mul_mul_comm, ← exp_add]
        congr 2
        simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        push_cast; ring⟩⟩
    refine ⟨fun x => eval x P, ⟨P, hP, fun _ => rfl⟩, fun z => ?_⟩
    have := e (((2 * n : ℕ) : ℂ)⁻¹ • z)
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hN', mul_one, one_smul] at this
    exact this

theorem w900138 (g N n : ℕ) (hN : 0 < N) (hn : n = ((g + 1) * N ^ 2) ^ g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ W : (w935068 g N → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ,
      ∃ F : MvPolynomial (Option (Option (Fin g))) ℂ, F ≠ 0 ∧ F.IsHomogeneous ((g + 1) * n) ∧
        ∀ z, eval (W (w352600 N τ z)) F = 0 := by
  classical
  have w143865 : 0 < n := by rw [hn]; positivity
  intro τ hτ W
  let d : (Option (Fin g) → Fin (n + 1)) → Option (Option (Fin g)) →₀ ℕ := fun e =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim ((g + 1) * n - ∑ j, (e j : ℕ)) fun j => e j
  have hdi : Function.Injective d := fun e e' h => funext fun j => Fin.ext (by
    simpa [d] using DFunLike.congr_fun h (some j))
  have w795580 : ∀ e, (monomial (d e) (1 : ℂ)).IsHomogeneous ((g + 1) * n) := by
    intro e
    refine isHomogeneous_monomial _ ?_
    have hle : ∑ j, (e j : ℕ) ≤ (g + 1) * n := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => (e j : ℕ)) n fun j _ => Nat.lt_succ_iff.1 (e j).2
      simpa using this
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel hle
  have hb := w339409 g N ((g + 1) * n) τ hN (by positivity) hτ
  generalize w352600 N τ = φ at hb ⊢
  clear_value d
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ | ∃ G : MvPolynomial (w935068 g N) ℂ,
    G.IsHomogeneous ((g + 1) * n) ∧ f = fun z => eval (φ z) G} with hV
  let Λ : MvPolynomial (w935068 g N) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ :=
    { toFun := fun G z => eval (φ z) G
      map_add' := fun G H => funext fun z => by simp
      map_smul' := fun c G => funext fun z => by simp [smul_eval] }
  have hfin : FiniteDimensional ℂ V := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := (restrictTotalDegree (w935068 g N) ℂ ((g + 1) * n)).map Λ) (Submodule.span_le.2 ?_)
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_restrictTotalDegree _ _ _).2 hG.totalDegree_le, rfl⟩
  have hmem : ∀ e, (fun z => eval (W (φ z)) (monomial (d e) (1 : ℂ))) ∈ V := by
    intro e
    obtain ⟨P, hP, w188036⟩ := v818778.w254252 (w795580 e) W
    refine Submodule.subset_span ⟨P, hP, ?_⟩
    funext z
    exact w188036 (φ z)
  obtain ⟨f, hf⟩ : ∃ f : (Option (Fin g) → Fin (n + 1)) → V,
      ∀ e z, (f e).1 z = eval (W (φ z)) (monomial (d e) (1 : ℂ)) := ⟨fun e => ⟨_, hmem e⟩, fun _ _ => rfl⟩
  have hnl : ¬ LinearIndependent ℂ f := by
    intro hl
    have h1 := hl.fintype_card_le_finrank.trans hb
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option] at h1
    have h2 : ((g + 1) * n * N ^ 2) ^ g = n ^ (g + 1) := by
      rw [mul_right_comm, mul_pow, ← hn, pow_succ']
    rw [h2] at h1
    exact absurd h1 (not_le.2 (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (Nat.succ_ne_zero g)))
  obtain ⟨c, hc, e₀, he₀⟩ := Fintype.not_linearIndependent_iff.1 hnl
  refine ⟨∑ e, C (c e) * monomial (d e) 1, fun h0 => he₀ ?_,
    IsHomogeneous.sum _ _ _ fun e _ => (w795580 e).C_mul _, fun z => ?_⟩
  · have := congrArg (fun P : MvPolynomial (Option (Option (Fin g))) ℂ => P.coeff (d e₀)) h0
    simpa [coeff_sum, coeff_monomial, hdi.eq_iff] using this
  · have := congrFun (congrArg Subtype.val hc) z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf,
      Submodule.coe_zero, Pi.zero_apply] at this
    simp only [map_sum, map_mul, eval_C]
    exact this

theorem w921309 (g N K : ℕ) (hN : 0 < N) (h2 : 2 ∣ N) : ∀ M : ℕ, 0 < M → N * K.factorial ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → v818778.v527894 (w352600 N τ) (w560527 τ M) K := by
  let m : ℕ → ℕ := fun k => N * (k + 1).factorial
  have hm : ∀ k, 0 < m k := fun k => Nat.mul_pos hN (Nat.factorial_pos _)
  have h := fun k => w949397.w040948 g N (k + 1) hN h2
  intro M hM hd τ hτ k hk G hG w573381 z
  cases k with
  | zero =>
    have h1 := hG.w711540 0 (w352600 N τ z)
    have h2 := hG.w711540 0 (w352600 N τ (w560527 τ M 0))
    rw [zero_smul, pow_zero, one_mul] at h1 h2
    rw [← h1, h2, w573381]
  | succ k =>
    obtain ⟨P, hP, e⟩ := hG
    obtain ⟨l, hl⟩ : m k ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial hk)).trans hd
    rw [e]
    refine h k τ P hτ hP (fun p q => ?_) z
    have w308160 : (l : ℂ) ≠ 0 := by
      rintro h0
      rw [Nat.cast_eq_zero.1 h0] at hl
      omega
    have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hm k).ne'
    have : w560527 τ M (l • (p, q)) = w030968 τ (m k) p q := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
      show (l : ℂ) • (M : ℂ)⁻¹ • w778996 τ p q = (m k : ℂ)⁻¹ • w778996 τ p q
      rw [smul_smul, hl]
      congr 1
      push_cast; field_simp
    show eval (w352600 N τ (w030968 τ (m k) p q)) P = 0
    rw [← this, ← e]
    exact w573381 _

theorem w015186 (g M : ℕ) (hM : 0 < M) (w157548 : w756520 g ∣ M) (τ τ' : w300491 g) (hτ : w137641 τ) (hτ' : w137641 τ')
    (w031074 : w760747 M τ τ') :
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, w823174 (M * 2) γ ∧ τ' = w004090 γ τ := by
  obtain ⟨n, en⟩ : ∃ n, n = w413882 g := ⟨_, rfl⟩
  have hn : 0 < n := en ▸ w495338 g
  have w887369 := w718096 g n en
  have hN : 0 < 2 * n := by omega
  have hrel := w900138 g (2 * n) _ hN rfl
  have hden := w921309 g (2 * n) (w208090 g) hN ⟨n, rfl⟩
  have hmM : 2 * n * (w208090 g).factorial ∣ M := by rw [en]; exact w157548
  have hNM : 2 * n ∣ M := (dvd_mul_right _ _).trans hmM
  have h2 : 2 ∣ M := (dvd_mul_right _ _).trans hNM
  have eK : w208090 g = Fintype.card (w935068 g (2 * n)) * ((g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g) +
      (g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g + 16 := by
    rw [w208090, ← en, add_mul, one_mul, two_mul g, pow_add]
    simp
  obtain ⟨R, b, hR⟩ := v818778.w350738 (κ := Option (Fin g)) (w887369 τ hτ) (w887369 τ' hτ') (w560527 τ M) (w560527 τ' M)
    (by simp [add_comm]) (hrel τ hτ) (by omega) (by omega) (by omega) (hden M hM hmM τ hτ) (hden M hM hmM τ' hτ')
    fun a => by
      obtain ⟨s, hs, e⟩ := w227491 g (2 * n) M τ τ' a.1 a.2 hM hNM hτ.1 hτ'.1 w031074
      refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
      show w352600 (2 * n) τ (w030968 τ M a.1 a.2) =
        s⁻¹ • w352600 (2 * n) τ' (w030968 τ' M a.1 a.2)
      rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hF : ∀ z, w807951 2 τ τ' z
      (LinearMap.toMatrix' (R : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) *ᵥ z + b) := by
    intro z
    obtain ⟨s, hs, e⟩ := hR z
    refine ⟨s, hs, funext fun c => ?_⟩
    obtain ⟨c', hc'⟩ := v768555 hn c
    have := congrFun e c'
    simp only [w352600, Pi.smul_apply, hc'] at this
    rw [LinearMap.toMatrix'_mulVec]
    exact this
  refine w178087 w925158 w949397.w556755
    (w999776 w250189 w949397.w556755
      w949397.w756777 w925158 w606140)
    g M τ τ' _ b hM h2 hτ hτ' hF fun p q => ?_
  obtain ⟨κ₁, hκ₁, e₁⟩ := hF (w030968 τ M p q)
  obtain ⟨κ₂, hκ₂, e₂⟩ := w227491 g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 w031074
  rw [Nat.cast_ofNat]
  refine w949397.w756777 g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
  rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]

end w810138.N
