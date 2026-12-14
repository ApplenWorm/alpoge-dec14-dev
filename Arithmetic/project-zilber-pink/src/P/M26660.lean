import P.M17705

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem w703946 (G : w486896) (l : w326116) {M : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) {𝔨 : Lie (g + r)} {p p' : w300491 (g + r)}
    (h : w496948 𝔨 p) (hp' : p' ∈ w982834 g r) (h1 : v460018 𝔨 p ⊆ D.v657442 p') (h2 : w457948 (w240665 𝔲 p') p' = w457948 (w240665 𝔲 p) p) :
    w481299 𝔨 p ≤ w481299 (w240665 𝔲 p) p := by
  have : Countable (v460876 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have m := fun T hT => (((l.w556812 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  have t := fun γ : w457624 g r M => ((w120770 G l (w822929 l γ.2) (w905032 G l (w822929 l γ.2) 𝔲 hp')).2.2 p' hp').2
  obtain ⟨U, Φ, Ξ, ⟨⟨a1, a2, a3, -, w560602⟩, w531508, -, -, -, -⟩⟩ := l.w447628 g r 𝔨 p h
  obtain ⟨_, ⟨γ, rfl⟩, w747348⟩ := l.w966735 g r _ U Φ (Set.range fun γ : w457624 g r M => v460018 (w240665 𝔲 (v089970 γ.1.1 p')) (v089970 γ.1.1 p')) a1
    (a2.isConnected ⟨0, a3⟩) w531508 (Set.countable_range _) (Set.forall_mem_range.2 fun γ => ⟨_, _, ((t γ).1 (m _ hp')).w831843 l, rfl⟩)
    (w560602.le.trans fun _ a => a.1) ⟨0, a3, eventually_of_mem (a1.mem_nhds a3) fun w hw =>
      (h1 (w560602.le ⟨w, hw, rfl⟩)).elim fun γ ⟨a, T, b, c⟩ => ⟨_, ⟨⟨γ, a⟩, rfl⟩, (t ⟨γ, a⟩).2.1.le ⟨T, b, c.symm⟩⟩⟩
  rw [w560602] at w747348
  have w583709 := (t γ).1 (m _ hp')
  have w462446 := w583709.w784722.1 (w747348 (w529582 _ h.1))
  have w810668 := ((l.w077218 g r _ _ (w462446.w831843 l)).2.2.2.1 _ ((m _ h.1).w831843 l)).2.2.2.1.2 (((w583709.w796677 l w462446).trans
    ((t γ).2.2.trans h2)).trans_le (w177861 (le_inf (sup_le (w462446.w731507 l) le_sup_right) le_rfl) p))
  exact (Submodule.eq_of_le_of_finrank_le (w666415 inf_le_left p) (w875499 l h ((m _ h.1).w831843 l)
    (w747348.trans ((w583709.w898133 w462446).ge.trans w810668)))).ge.trans (w666415 inf_le_right p)

theorem w751479 {n : ℕ} {T : ℂ → w300491 n} (h : w750543 (w536605 T)) {s : w300491 n}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, ∃ γ : w467740 n, v089970 γ.1 s = T t) : ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht =>
  have : Countable (v460876 n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  Matrix.ext fun i j => (Set.countable_range fun γ : w467740 n => v089970 γ.1 s i j).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t ht => (h1 t ht).imp fun _ e => congrFun (congrFun e i) j)
    ((convex_ball _ _).isPreconnected.image _ (h (i, j)).continuousOn) ⟨t, ht, rfl⟩ ⟨0, mem_ball_self one_pos, rfl⟩

theorem w877365 {n : ℕ} (L : v460876 n ℤ) (Δ : w300491 n) :
    ∑ j : v297605 n, (L (.inr j.2) (.inl j.1) : ℂ) * v676901 Δ j = (toC (v886128 L) * fromBlocks 0 Δ 0 0).trace := by
  rw [Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, toC, v886128, v676901]
theorem w345936 {n : ℕ} {L : v460876 n ℤ} {Y : v460876 n ℂ} {a b : ℝ} (h : ∀ i j, |(L i j : ℝ)| ≤ a) (h' : ∀ i j, ‖Y i j‖ ≤ b) :
    ‖(toC (v886128 L) * Y).trace‖ ≤ (n + n) * ((n + n) * (a * b)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine le_of_le_of_eq (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ (n := fun _ => a * b) fun j _ => ?_) (by simp)
  rw [norm_mul]
  exact mul_le_mul (by simpa [toC, v886128] using h i j) (h' j i) (norm_nonneg _) ((abs_nonneg _).trans (h i j))

end N
end w228282
