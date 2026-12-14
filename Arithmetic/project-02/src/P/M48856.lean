import P.M19408

section

open w403962.w732699
namespace w595962

open MvPolynomial Height Module

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : v748001 g k C Γ}
  {F F' F'' G G' : w340506 (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → w340506 (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem v748001.w528823.w366776 [Fintype ι] [DecidableEq ι] (s : X.w528823 ψ) {r : ℕ}
    (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M) (h : X.v149832 M B ω) (low : ∀ i,
      X.w773997 M B' (ψ i)) {K : Type} [Field K]
    [NumberField K] (e : K →+* ℂ) (fixed : ∀ z, IsAlgebraic ℚ z → (∀ σ : Γ, σ.1 z = z) →
      z ∈ e.range)
    {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous r) (zero : ∀ x, eval (fun i => ψ i x) Q = 0)
      {y : ι → ℂ}
    (ne : eval y Q ≠ 0) : ∃ v : (Fin r → ι) → K, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∑ μ, e (v μ) * ∏ j, y (μ j) ≠ 0 ∧ ∀ μ,
        logHeight₁ (v μ) ≤ ((Fintype.card ι ^ r) ^ 2 * (w764789 B (r * B') + 1) * finrank ℚ K :
          ℕ) := by
  obtain ⟨w, rfl⟩ := v834990.w354140 r Q hQ
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
  obtain ⟨n, hn, a, ha⟩ := w578874 h.orbit
  let T := {x // X.map (M • x) = 0}
  let row : T → (Fin r → ι) → ℂ := fun x μ => ∏ j, ψ (μ j) x
  have conj : ∀ (σ : Γ) (x : T), ∃ x' : T, ∀ μ, σ.1 (row x μ) = row x' μ := fun σ x => by
    obtain ⟨x', h₁, h₂⟩ := v748001.w767608 σ⁻¹ M₀ x.2
    refine ⟨⟨x', h₁⟩, fun μ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rw [h₂ _ _ (s.w192247 _ _)]
    exact σ.1.apply_symm_apply _
  have traces :=
    fun x : T => ha ((Fin r → ι) → ℂ) (fun σ => σ.1.toAddMonoidHom.compLeft _) (fun _ _ _ => rfl)
    (fun σ c v => funext fun μ => map_mul σ.1 c (v μ)) (row x) fun σ hσ => funext fun μ =>
      (map_prod σ.1 _ _).trans (Finset.prod_congr rfl fun j _ =>
        ((s.w192247 σ _).w293580 M₀ (h.fixed σ hσ) x.2).symm)
  let t : T × Fin n → (Fin r → ι) → ℂ := fun l μ => ∑ j, (a j).1 ω ^ (l.2 : ℕ) * (a j).1 (row l.1 μ)
  have ht : ∀ l, t l = ∑ j, (a j).1 ω ^ (l.2 : ℕ) • (a j).1.toAddMonoidHom.compLeft _ (row l.1) :=
    fun l =>
    funext fun μ => by rw [Finset.sum_apply]; rfl
  have w050075 : ∀ l μ, w623600 (w764789 B (r * B')) (t l μ) := fun l μ =>
    w623600.trace hn (l.2.2.le.trans hn) (fun j => h.low.map _) fun j =>
      (Nat.cast_mul (α := ℝ) r B' ▸ w623600.v227210 fun i => (low (μ i)).low _ l.1.2).map _
  choose ρ hρ using fun l μ => fixed (t l μ) (w050075 l μ).v021012 fun σ => by
    have := congrFun ((traces l.1).1 l.2 σ) μ
    rwa [← ht l] at this
  obtain ⟨v, h₁, h₂, ⟨μ₀, h₃⟩, h₄⟩ := v834990.w696618 e ρ (by positivity)
    (fun l => w397309 (i := e) fun μ => hρ l μ ▸ w050075 l μ) (fun μ => ∏ j,
      y (μ j)) w (fun l => by
      choose x hx using fun j => conj (a j) l.1
      simp only [hρ, t, hx, Finset.mul_sum, mul_left_comm (w _)]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, zero, mul_zero]) ne
  refine ⟨v, fun x => ?_, h₂, fun μ => ?_⟩
  · have hom : (∑ μ, MvPolynomial.C (e (v μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial ι ℂ).IsHomogeneous r :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
          isHomogeneous_X ℂ (μ j)) _
    have sec := w884518.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).v262091) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (v748001.w803867 sec M₀ hM fun x hx => ?_) x
    let L : ((Fin r → ι) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun μ => e (v μ)
    have : row ⟨x, hx⟩ ∈ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := congrArg e (h₁ (⟨x, hx⟩, i))
      simp only [map_sum, map_mul, hρ, map_zero] at this
      refine (congrArg L (ht (⟨x, hx⟩, i))).symm.trans ?_
      rw [← this, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _) (traces ⟨x, hx⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans this
  · have e₁ : ![v μ, 1] = v ∘ ![μ, μ₀] := by
      ext i
      fin_cases i <;> simp [h₃]
    rw [logHeight₁_eq_logHeight, e₁]
    refine ((logHeight_comp_le _ _).trans h₄).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

end w595962

end

section

open w403962 w403962.w864268 w403962.v724242 w403962.v227629
namespace w595962

open Height Module

theorem w860312 {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) :
    w100696 g N ≤ w100696 b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : w158202} [NumberField K]

theorem w709096 (e : w687479 →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : w523151 (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K w687479)).range := by
  obtain ⟨w, rfl⟩ := v227629.w673185 e hz
  refine ⟨⟨w, w188045 fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := w723346 e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem w683817.v372544.w540575 (frames : w506796) (linear : v314152)
    {A : w440208 K} {e : w687479 →+* ℂ}
    {g k b n B : ℕ} {F : w683817 A e g} {X : v748001 g k _ _} (cover : F.v372544 X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.v149832 (w660788 g k) B ω)
    (low : ∀ b, X.w773997 (w660788 g k) B (c • X.v414582 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (w660788 g k • x) = 0 → σ (c * X.v414582 b x) = c * X.v414582 b x) :
    w811898 (w419404 b n k B) (logHeight₁ · ≤ w419404 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : w660788 g k ≠ 0 := by
    unfold w660788 w100696
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    v748001.w401965 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.w039242
  obtain ⟨A', ch, iso, origin, points⟩ :=
    w144128 frames linear cover s model fun i => (hψ i).w363672
  have zero : X.map (w660788 g k • 0) = 0 := by simp
  choose o ho using fun i =>
    w709096 (K := K) e ((hψ i).low 0 zero).v021012 fun σ => by
    simpa using s.w192247 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := w860312 (N := 16 * k) (by omega) hg
  have value (v : (Fin (w100696 g (16 * k)) → Fin m) → K) (y : Fin m → w687479) :
      e (∑ μ, (v μ : w687479) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K w687479) (v μ) * ∏ j,
        (e ∘ y) (μ j) := by simp
  refine w811898.w206666 ⟨m, by unfold w419404; omega, w100696 g (16 * k),
    by unfold w419404; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K w687479) (v μ) * ∏ j,
      ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ w419404 b n k B}, origin _ (funext ho), fun i => ?_, fun _ w573381 =>
        w573381.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off =>
      ?_⟩)⟩ iso
  · refine (w623600.w443546 (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (w764789 B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, w419404]
    omega
  · rintro ⟨z, a, hz⟩ v w573381
    obtain ⟨P, hP⟩ := X.w499241.w643088
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, w573381.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.w261796 s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a
        hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, w573381⟩ := s.w366776 M₀ dvd_rfl h hψ (e.comp (algebraMap K w687479))
      (fun _ => w709096 e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ =>
      (w573381 μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, w419404, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold w764789
      gcongr

end w595962

end
