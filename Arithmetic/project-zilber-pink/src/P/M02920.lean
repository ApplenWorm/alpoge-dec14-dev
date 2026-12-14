import P.M17472
import P.M63792

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w399838.w424436.w946992
open w581521 Matrix w581521.LT w581521.LT.A w581521.L Complex Submodule w581521.w933418.w959494 w581521.w243304.w830886
variable {F G : Sc} {R : ℕ} {D : w063846} {c : w295602 D.n ℝ} {𝔱 U : w508236 D.n}
open MvPolynomial (C X eval eval_X eval_C)

theorem w517646 {n : ℕ} {ι : Type} (e : Module.Basis ι ℂ (w295602 n ℂ)) {M N : w427199 n ℂ} (h : ∀ i, M *ᵥ e i = N *ᵥ e i) : M = N :=
  toLin'.injective (e.ext fun i => by rw [toLin'_apply, toLin'_apply, h i])

def row {n : ℕ} (p : Fin n) (y : w295602 n ℂ) (w : Fin n × Fin n) : ℂ := if w.1 = p then y w.2 else 0
def v152324 {n : ℕ} (x : Fin n × Fin n → ℂ) : w427199 n ℂ := of fun u v => x (u, v)
theorem w737934 {n : ℕ} (p : Fin n) (y : w295602 n ℂ) (x : Fin n × Fin n → ℂ) : row p y ⬝ᵥ x = (v152324 x *ᵥ y) p := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single p (fun u _ d => by simp [row, d]) (by simp)]
  simp [row, v152324, mulVec, dotProduct, mul_comm]

theorem v407895 (g : w265480 F) (b : w524132 R) (n : D.n ≤ R) (ρ : v169275.w816339 D 𝔱) (s : ∀ i, w734571 R (ρ.e i)) : ∃ (ω : w427199 D.n ℤ) (a : Fin ρ.r → ℂ),
    w943200 (F^[3] R) ω ∧ Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ ρ.e i = a i.1 • ρ.e i := by
  classical
  choose q hq using fun σ => Function.ne_iff.1 (ρ.e.ne_zero (σ, 1))
  replace hq : ∀ σ, ρ.e (σ, 1) (q σ) ≠ 0 := hq
  have w057762 : ρ.r ≤ R := by
    have := Module.finrank_eq_card_basis ρ.e
    rw [Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    omega
  have sq : ∀ {m}, m ≤ R → m * m ≤ F (F R) := fun h => (sq _).symm.trans_le
    ((w060607.v049081 (h.trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _)).trans ((w578259 (k := 1) g b).trans (w389279 g _)))
  let l : (Fin ρ.r × Fin 3) × Fin D.n → Fin D.n × Fin D.n → ℂ := fun i =>
    row i.2 (ρ.e (i.1.1, 1) (q i.1.1) • ρ.e i.1) - row (q i.1.1) (ρ.e i.1 i.2 • ρ.e (i.1.1, 1))
  let a : (Fin D.n × Fin D.n → ℂ) → Fin ρ.r → ℂ := fun x σ => (v152324 x *ᵥ ρ.e (σ, 1)) (q σ) / ρ.e (σ, 1) (q σ)
  have hl : ∀ x, (∀ k ∈ Set.range l, k ⬝ᵥ x = 0) ↔ ∀ i, v152324 x *ᵥ ρ.e i = a x i.1 • ρ.e i := fun x => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun i => Iff.trans (forall_congr' fun p => ?_) funext_iff.symm
    simp only [l, a, sub_dotProduct, w737934, mulVec_smul, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
    rw [div_mul_eq_mul_div, eq_div_iff (hq _), mul_comm, mul_comm (ρ.e i p)]
  let P : Fin ρ.r → MvPolynomial (Fin D.n × Fin D.n) ℂ := fun σ => ∑ v, C (ρ.e (σ, 1) v / ρ.e (σ, 1) (q σ)) * X (q σ, v)
  have p1 : ∀ σ, (P σ).totalDegree ≤ 1 := fun σ => (MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ =>
    (MvPolynomial.isHomogeneous_X _ _).C_mul _).totalDegree_le
  have p2 : ∀ x, eval x (∏ t ∈ Finset.univ.offDiag, (P t.1 - P t.2)) ≠ 0 ↔ Function.Injective (a x) := fun x => by
    have : ∀ σ, eval x (P σ) = a x σ := fun σ => by
      simp only [P, a, map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct, Finset.sum_div, v152324, of_apply]
      exact Finset.sum_congr rfl fun v _ => by ring
    simp only [map_prod, map_sub, this, Finset.prod_ne_zero_iff, Finset.mem_offDiag, Finset.mem_univ, true_and, sub_ne_zero]
    exact ⟨fun h σ τ e => of_not_not fun d => h (σ, τ) d e, fun h t d e => d (h e)⟩
  have w641249 : ∀ (p : Fin D.n) (t : ℂ) (y : w295602 D.n ℂ), w123946 R t → w734571 R y → w734571 (F R) (row p (t • y)) := fun p t y u v w => by
    unfold row
    split_ifs
    exacts [w063907 g b u (v _), w060607.w031921 (w583709 (w774495 g b))]
  have e0 : v152324 (fun w => (((ρ.ω w.1 w.2 : ℤ) : ℚ) : ℂ)) = ρ.ω.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
  have a0 : a (fun w => (((ρ.ω w.1 w.2 : ℤ) : ℚ) : ℂ)) = ρ.a := funext fun σ => by
    simp only [a]
    rw [e0, ρ.w481399.2.2, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hq σ)]
  obtain ⟨x, ⟨x1, w838305⟩, w862646⟩ := (K.v783589.w153067 (Fin D.n × Fin D.n) (F (F R)) (Set.range l) (w244288 g b 2)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact sq n)
    (by rintro _ ⟨i, rfl⟩; exact w105967.2 fun w => w639463 g (w774495 g b) (w641249 _ _ _ (s _ _) (s _) w) (w641249 _ _ _ (s _ _) (s _) w))).2
    (∏ t ∈ Finset.univ.offDiag, (P t.1 - P t.2)) ((MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun t _ => (MvPolynomial.totalDegree_sub _ _).trans (max_le (p1 _) (p1 _))).trans (by
        rw [smul_eq_mul, mul_one]
        exact (Finset.card_le_univ _).trans (by rw [Fintype.card_prod, Fintype.card_fin]; exact sq w057762))))
    ⟨fun w => (ρ.ω w.1 w.2 : ℤ), (hl _).2 (by rw [e0, a0]; exact ρ.w481399.2.2), (p2 _).2 (by rw [a0]; exact ρ.w481399.1)⟩
  replace x1 := (hl _).1 x1
  have e1 : (of fun u v => (x (u, v)).num).map (Int.castRingHom ℂ) = v152324 fun w => (x w : ℂ) := Matrix.ext fun u v =>
    (Rat.cast_intCast _).symm.trans (congrArg _ (Rat.coe_int_num_of_den_eq_one (w838305 _).1))
  refine ⟨of fun u v => (x (u, v)).num, _, fun u v => ?_, (p2 _).1 w862646, fun z => ?_, fun i => (congrArg (· *ᵥ _) e1).trans (x1 i)⟩
  · have := (w838305 (u, v)).2
    rw [← Rat.coe_int_num_of_den_eq_one (w838305 _).1] at this
    exact w060607.w758391 (w060607.w511838 (K := ℤ) (by exact_mod_cast this) (w583709 ((w244288 g b 2).trans (K.P.w214441 1 _)))) (w476376 g _)
  · refine Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective ?_
    have t := congrArg (·.map (Int.castRingHom ℂ)) (ρ.w481399.2.1 z)
    simp only [Matrix.map_mul] at t ⊢
    rw [e1]
    generalize (ad D.L ℤ z).map (Int.castRingHom ℂ) = T at t
    refine w517646 ρ.e fun i => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, x1, mulVec_smul]
    refine Module.End.mem_eigenspace_iff.1 (v049065 ρ.e (W := Module.End.eigenspace (v152324 fun w => (x w : ℂ)).mulVecLin _) fun j d =>
      Module.End.mem_eigenspace_iff.2 ?_)
    rw [← ρ.w481399.1 (w210605 ρ.e (f := (ρ.ω.map (Int.castRingHom ℂ)).mulVecLin) ρ.w481399.2.2 (l := ρ.a i.1) (by
      rw [mulVecLin_apply, mulVec_mulVec, t, ← mulVec_mulVec, ← mulVec_smul]; exact congrArg _ (ρ.w481399.2.2 i)) d)]
    exact x1 j
end w399838.w424436.w946992
