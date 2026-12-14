import P.M39739
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
namespace w341589
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {k : ℕ}

theorem v639272 {j : ℕ} (f : Fin (j + 1) → Matrix (Fin k) (Fin k) ℂ) (x : Fin k → ℂ) :
    (List.ofFn f).prod *ᵥ x = f 0 *ᵥ ((List.ofFn fun i : Fin j => f i.succ).prod *ᵥ x) := by
  rw [List.ofFn_succ, List.prod_cons, mulVec_mulVec]

theorem v665726 (f : Fin 0 → Matrix (Fin k) (Fin k) ℂ) (x : Fin k → ℂ) : (List.ofFn f).prod *ᵥ x = x := by
  rw [List.ofFn_zero, List.prod_nil, one_mulVec]

theorem gen (θ : B → B →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (x : B → Fin k → ℂ) (s : B) (j : ℕ) (v : Fin j → B) :
    v893965 θ (fun _ => {x}) s fun t => (List.ofFn fun i => θ t (v i)).prod *ᵥ x t := by
  induction j with
  | zero =>
    simp only [v665726]
    exact v893965.base x rfl
  | succ j ih =>
    simp only [v639272]
    exact v893965.field _ (v 0) (ih fun i => v i.succ)

theorem w770535 (β : Fin k → ℂ) : w142498 β = ‖ev β‖ ^ 2 := (EuclideanSpace.norm_sq_eq (ev β)).symm

end w341589

open w341589 in
theorem w302472 : w248145 → w334738 fun _ J _ _ _ D => w056596.v509967 J D.ϑ ∧ w056596.v791119 J D.θ D.ϑ D.ν ∧ w056596.w499379 J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy v => ?_, fun p U G G' P hc y hy j v₀ v => ?_, fun p U G G' P hc y hy => ?_⟩
  all_goals obtain ⟨k, O, θ, x, w983405, hi, h⟩ := o.w284653 σ J J' D hD p U G G' P hc y hy
  · obtain ⟨-, -, ι, hι⟩ := h y w983405
    have z := hi.nil y w983405 (List.ofFn v) (by simp)
    rw [List.map_ofFn] at z
    rw [hι, show (List.ofFn fun i => θ y (v i)).prod = 0 from z, zero_mulVec]
    exact map_zero ι
  · obtain ⟨rk, nm, ι, hι⟩ := h y w983405
    have a := ((o.M0 k).2 (θ y v₀) 0).2.2.2.2.1 ((List.ofFn fun i => θ y (v i)).prod *ᵥ x y)
    rw [w770535, w770535, ← mul_pow, nm] at a
    rw [hι, hι, v639272, LinearIsometry.norm_map, LinearIsometry.norm_map]
    refine ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 a).trans ?_
    gcongr
    rw [v999155.ν, rk]
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨C, A, Y, a1, a2, a3, w560602, w531508, w142267⟩ := (o.C1 _ _ k O θ _ hi).1.frame y w983405
    have ex : ∀ t, ∃ ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] w807669, t ∈ O → ∀ (j : ℕ) (v : Fin j → E p),
        v858917 D.ϑ G' P t v = ι (ev ((List.ofFn fun i => θ t (v i)).prod *ᵥ x t)) := fun t => by
      by_cases ht : t ∈ O
      · exact (h t ht).2.2.imp fun _ h _ => h
      · exact (h y w983405).2.2.imp fun _ _ h => (ht h).elim
    choose ι hι using ex
    have w869122 : w467075 (σ.r * σ.n) k O θ fun s => {z | s = y ∧ ∃ a, z = fun t => A t *ᵥ a} := by
      refine ⟨hi.isOpen, hi.comm, hi.nil, hi.w779923, fun s hs => ?_⟩
      by_cases e : s = y
      · subst e
        refine ⟨C, A, Y, a1, a2, a3, w560602, w531508, ?_⟩
        rintro _ ⟨-, a, rfl⟩
        exact w560602.eventually_nhds.mono fun t d => (differentiableAt_const a).congr_of_eventuallyEq
          (d.mono fun t d => by
            dsimp only
            rw [mulVec_mulVec, d.1, one_mulVec])
      · obtain ⟨C, A, Y, a1, a2, a3, w560602, w531508, -⟩ := hi.frame s hs
        exact ⟨C, A, Y, a1, a2, a3, w560602, w531508, fun _ m => (e m.1).elim⟩
    refine ⟨k, fun t => (ι t).toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm.toLinearMap ∘ₗ (A t).mulVecLin,
      fun a b => ?_, fun a b e => ?_, fun j v => ⟨_, o.w725849 _ _ _ _ (w142267 _ (w341589.gen θ x y j v)), ?_⟩⟩
    · exact (((o.C1 _ _ k O θ _ w869122).2 y w983405).2 _ ⟨rfl, a, rfl⟩ _ ⟨rfl, b, rfl⟩).congr
        (.of_forall fun t => ((ι t).inner_map_map _ _).symm)
    · have e' : ev (A y *ᵥ a) = ev (A y *ᵥ b) := (ι y).injective e
      rw [a2, one_mulVec, one_mulVec] at e'
      exact congrArg WithLp.ofLp e'
    · filter_upwards [w560602, hi.isOpen.mem_nhds w983405] with t d ht
      refine (hι t ht j v).trans (congrArg (fun u => ι t (ev u)) ?_)
      change _ = A t *ᵥ ((Y t)ᴴ *ᵥ _)
      rw [mulVec_mulVec _ (A t), mul_eq_one_comm.1 d.1, one_mulVec]

end w675311.w776185
