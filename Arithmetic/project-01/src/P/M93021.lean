import P.M49330
import P.M32229
import P.M61083

namespace w595962

open w242173.K w242173.K.w561525 Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : v748001 g q C ⊥} {ψ : Fin m → V (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def w935886 (F G : V (Fin g) → ℂ) (x : V (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem w676415 (F G : V (Fin g) → ℂ) (w : V (Fin g)) :
    v159054 1 ((2 : ℝ) • w) (w935886 F G) = w935886 (v159054 1 w F) (v159054 1 w G) := by
  funext x
  have e : ex ((1 : ℝ) * sym ((2 : ℝ) • w) x) = ex ((1 : ℝ) * sym w ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [ex, ex, ← Complex.exp_nat_mul, w370283, w542873]
    congr 1
    push_cast
    ring
  simp only [v159054, w935886, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem w346772 (a b : ℂ) (F G : V (Fin g) → ℂ) :
    w935886 (a • F) (b • G) = (a * b ^ 3) • w935886 F G := by
  funext x
  simp only [w935886, Pi.smul_apply, smul_eq_mul]
  ring

private theorem w627837 {F : V (Fin g) → ℂ} (hF : w750543 Ω 1 F) :
    w750543 Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, w024670, w371225, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem w772980 {k k' : ℝ} {F G : V (Fin g) → ℂ} (hF : w750543 Ω k F) (hG : w750543 Ω k' G) :
    w750543 Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, w958366]
  ring

private theorem w682351 (h : w421579 Ω) (p u : V (Fin g)) : w750543 Ω 1 (w935886 (v159054 1 p (w385834 Ω)) (v159054 1 u (w385834 Ω))) ∧
    w935886 (v159054 1 p (w385834 Ω)) (v159054 1 u (w385834 Ω)) ≠ 0 := by
  have w499379 (t) := w627837 (h.w499379.v159054 h t)
  have ne (t) : (fun x => v159054 1 t (w385834 Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 := fun z => h.w202960 (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, v159054, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (w714227 _))
  have h₂ := w772980 (w499379 u) (w499379 u)
  have h₃ := w772980 h₂ (w499379 u)
  have e : w935886 (v159054 1 p (w385834 Ω)) (v159054 1 u (w385834 Ω)) = _ * (_ * _ * _) := funext fun x =>
    congrArg (v159054 1 p (w385834 Ω) ((2 : ℝ)⁻¹ • x) * ·) (pow_three' (v159054 1 u (w385834 Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num] using w772980 (w499379 p) h₃,
    (w499379 p).v930846 h h₃ (ne p) (h₂.v930846 h (w499379 u) ((w499379 u).v930846 h (w499379 u) (ne u) (ne u)) (ne u))⟩

private theorem w453775 (h : w421579 Ω) (l) (p : V (Fin g)) : v159054 1 (w502884 l) (v159054 1 p (w385834 Ω)) =
    (ex (2 * sym p (w502884 l)) * ex (l.1 ⬝ᵥ l.2 : ℤ)) • v159054 1 p (w385834 Ω) := by
  have e := w883849 1 p (w502884 l) (w385834 Ω)
  rw [h.w518426, w006831, ← w158689] at e
  rw [mul_smul, e, w883849, add_comm p, smul_smul, ← w958366, w129431 (w502884 l)]
  congr 2
  push_cast
  ring

private theorem w954767 (h : w421579 Ω) (t : V (Fin g)) : v159054 1 t (w385834 Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    w935886 (v159054 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • w502884 l) (w385834 Ω)) (v159054 1 ((4 : ℝ)⁻¹ • w502884 l) (w385834 Ω))) := by
  obtain ⟨w499379, ne⟩ := w682351 h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using w451127 (m := 2) h even_two w499379 fun l => by
    rw [Nat.cast_ofNat, w676415, w453775 h, w453775 h, w346772, pow_three', w370283,
      w370283]
    simp only [← w958366]
    rw [w001669 (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), w287139, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((w502575 (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (v159054 1 (t - v749107 b)) (hc b)
  rw [w006831, w883849, sub_add_cancel, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (w714227 _)), P, w760938] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - v749107 b + w502884 (up d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t + (4 : ℝ)⁻¹ • w502884 ((2 : ℤ) • up d + (-1 : ℤ) • up b)) := by
    rw [w240570, w586524, w586524, w971033]
    push_cast
    module
  rw [S, w006831, w006831, w883849, w, w676415, w883849, w883849, w346772]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • up d + (-1 : ℤ) • up b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem w679935 (Q : MvPolynomial (Fin m) ℂ) (x : V (Fin g)) : aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem v748001.w528823.w888166 (s : X.w528823 ψ) (j : ℕ) {t : V (Fin g)}
    (ht : w101243 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) : (fun x => v159054 1 t (w385834 X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.w489998 ht
    have : (fun x => v159054 1 t (w385834 X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i, isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_ (w954767 X.w499241 t)
    rintro _ ⟨l, rfl⟩
    have dual : w101243 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • w502884 l) := fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [w370283, w370283, w370283, w319795]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • w502884 l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [w935886, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem v748001.w528823.w559776 (s : X.w528823 ψ) (j : ℕ) {F : V (Fin g) → ℂ} (w499379 : w750543 X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → v159054 1 ((16 * 2 ^ j) • l) F = F) : ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : V (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, w976298, -, hY⟩ := X.w666821 (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := w348252 _ _ _ _ Y F ⟨w976298 ▸ w499379, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ := (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold v748001.v414582
      split_ifs with d
      · rw [w976298]
        refine s.w888166 j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, w370283, w542873]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← w679935]; exact (congrFun e x).symm⟩

theorem v748001.w528823.w465916 (s : X.w528823 ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.w559776 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end w595962
