import P.M41451

set_option autoImplicit false
noncomputable section
namespace w228282.w990568
open Matrix MvPolynomial

section
variable {σ : Type} [Fintype σ] (x y : σ → ℂ)
def w269440 : MvPolynomial σ ℂ →+ ℂ :=
  .mk' (fun P => ∑ e, eval x (pderiv e P) * y e) fun P Q => by simp only [map_add, add_mul, Finset.sum_add_distrib]
theorem w837436 (P Q : MvPolynomial σ ℂ) : w269440 x y (P * Q) = w269440 x y P * eval x Q + eval x P * w269440 x y Q := by
  simp only [w269440, AddMonoidHom.mk'_apply, pderiv_mul, map_add, map_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem w378419 (c : σ → ℂ) : w269440 x y (∑ e, C (c e) * X e) = eval y (∑ e, C (c e) * X e) := by
  classical
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun e _ => by simp [w269440, pderiv_X, Pi.single_apply, apply_ite (eval x)]
end

variable {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ}
open Classical in
def o153732 (A : Fin m → ι → ℂ) (L : (κ → ℂ) →ₗ[ℂ] Fin m → ℂ) : Matrix (Fin m) (Fin m) (MvPolynomial (ι × κ) ℂ) :=
  Matrix.of fun k l => ∑ e, C (A k e.1 * L (Pi.single e.2 1) l) * X e
theorem w847212 (A : Fin m → ι → ℂ) (L : (κ → ℂ) →ₗ[ℂ] Fin m → ℂ) (x : ι → κ → ℂ) (k l : Fin m) :
    eval (fun e => x e.1 e.2) (o153732 A L k l) = L (∑ i, A k i • x i) l := by
  classical
  rw [o153732, of_apply, map_sum, map_sum, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pi_eq_sum_univ' (A k i • x i), map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, eval_C, eval_X, map_smul, Pi.smul_apply, smul_eq_mul]
  ring
theorem w652520 (A : Fin (m + 1) → ι → ℂ) (L : (κ → ℂ) →ₗ[ℂ] Fin (m + 1) → ℂ) (x : ι → κ → ℂ)
    (h : (Set.range x).finrank ℂ ≤ m) : eval (fun e => x e.1 e.2) (o153732 A L).det = 0 := by
  by_contra n
  rw [RingHom.map_det] at n
  have := (LinearIndependent.of_comp (v := fun k => (⟨∑ i, A k i • x i, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : Submodule.span ℂ (Set.range x)))
    (L ∘ₗ Submodule.subtype _) (by
      convert linearIndependent_rows_of_det_ne_zero n using 1
      exact funext fun k => funext fun l => (w847212 A L x k l).symm)).fintype_card_le_finrank.trans h
  simp at this
theorem v904143 {v : Fin m → κ → ℂ} (h : LinearIndependent ℂ v) :
    ∃ L : (κ → ℂ) →ₗ[ℂ] Fin m → ℂ, ∀ k, L (v k) = Pi.single k 1 := by
  obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 h.fintypeLinearCombination_injective)
  exact ⟨L, fun k => by simpa using LinearMap.congr_fun hL (Pi.single k 1)⟩
theorem w750734 (x : ι → κ → ℂ) (h : m ≤ (Set.range x).finrank ℂ) :
    ∃ A : Fin m → ι → ℂ, LinearIndependent ℂ fun k => ∑ i, A k i • x i := by
  obtain ⟨v, w573381⟩ := exists_linearIndependent_of_le_finrank h
  choose A hA using fun k => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (v k).2
  exact ⟨A, funext hA ▸ w573381.map' _ (Submodule.ker_subtype _)⟩

theorem v015178 : w177050 := by
  intro ι κ _ _ μ
  obtain ⟨n, P, hP⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian
    (⨅ x : {x : ι → κ → ℂ // (Set.range x).finrank ℂ ≤ μ}, RingHom.ker (eval fun e : ι × κ => x.1 e.1 e.2)))
  have mem : ∀ (A : Fin (μ + 1) → ι → ℂ) L, ∃ c : Fin n → MvPolynomial (ι × κ) ℂ, ∑ l, c l • P l = (o153732 A L).det :=
    fun A L => (Submodule.mem_span_range_iff_exists_fun _).1
      (hP.ge ((Submodule.mem_iInf _).2 fun x => w652520 A L x.1 x.2))
  have z : ∀ x : ι → κ → ℂ, (Set.range x).finrank ℂ ≤ μ → ∀ l, eval (fun e => x e.1 e.2) (P l) = 0 := fun x h l =>
    (Submodule.mem_iInf _).1 (hP.le (Submodule.subset_span ⟨l, rfl⟩)) ⟨x, h⟩
  refine ⟨n, P, fun x => ⟨⟨fun h => by_contra fun c => ?_, z x⟩, fun e y h a ha => by_contra fun c => ?_⟩⟩
  · obtain ⟨A, hA⟩ := w750734 x (not_le.1 c)
    obtain ⟨L, hL⟩ := v904143 hA
    obtain ⟨b, hb⟩ := mem A L
    have := congrArg (eval fun e => x e.1 e.2) hb
    rw [RingHom.map_det, show (eval fun e => x e.1 e.2).mapMatrix (o153732 A L) = 1 from Matrix.ext fun k l =>
      (w847212 A L x k l).trans (by rw [hL, one_apply, Pi.single_apply]; simp only [eq_comm])] at this
    simp [h] at this
  · obtain ⟨A, hA⟩ := w750734 x e.ge
    obtain ⟨L, hL⟩ := v904143 (hA.finCons fun m => c (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) m))
    obtain ⟨b, hb⟩ := mem (Fin.cons a A) L
    have e0 : ∀ l, w269440 (fun e => x e.1 e.2) (fun e => y e.1 e.2) (P l) = 0 := h
    have e1 : ∀ l, eval (fun e => x e.1 e.2) (o153732 (Fin.cons a A) L 0 l) = 0 := fun l => by
      rw [w847212, Fin.cons_zero, ha, map_zero]; rfl
    have e2 : ∀ l, w269440 (fun e => x e.1 e.2) (fun e => y e.1 e.2) (o153732 (Fin.cons a A) L 0 l) = if l = 0 then 1 else 0 :=
      fun l => (w378419 _ _ _).trans ((w847212 (Fin.cons a A) L y 0 l).trans
        ((congrFun (hL 0) l).trans (Pi.single_apply _ _ _)))
    have w694113 : (eval fun e => x e.1 e.2).mapMatrix ((o153732 (Fin.cons a A) L).submatrix Fin.succ Fin.succ) = 1 :=
      Matrix.ext fun k l => (w847212 (Fin.cons a A) L x k.succ l.succ).trans ((congrFun (hL k.succ) l.succ).trans (by
        rw [one_apply, Pi.single_apply]; simp only [Fin.succ_inj, eq_comm]))
    have := congrArg (w269440 (fun e => x e.1 e.2) fun e => y e.1 e.2) hb
    simp only [det_succ_row_zero, map_sum, smul_eq_mul, w837436, map_mul, e0, e1, e2, z x e.le, mul_zero, zero_mul,
      add_zero, zero_add, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.succAbove_zero,
      RingHom.map_det, w694113] at this
    simp at this

end w228282.w990568
