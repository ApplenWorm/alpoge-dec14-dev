module

public import P.M01257
public import P.M58930

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace w357961.w080701.w011453
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}

theorem w165818 (l : OnePoint k) (x y : k[X]) : w465446 (l.map φ) (x.map φ) (y.map φ) = (w465446 l x y).map φ := by
  cases l <;> simp [w465446]

theorem w165177 (b : OnePoint k) (D : ℕ) (q : k[X]) : w698702 (b.map φ) D (q.map φ) = w698702 b D q := by
  cases b
  · simp [w698702]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem w436064 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]} (h : w590808 n N b l D x y) :
    w590808 n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v w573381 => ?_⟩
  simpa only [w165818, w165177, Polynomial.map_eq_zero] using h.2.2 v w573381

theorem w420621 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    w630136 n N (fun v => (b v).map φ) = (w630136 n N b).map φ := by
  rw [w630136, w630136, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp

theorem w413183 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : w912014 (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    w057002 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ w203314 (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := w097415 n N id id (Set.injOn_id _)
  have up : w057002 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2 * G := by
    have w938749 := w567745 (Option.map_injective φ.injective).injOn hG (w436064 φ s) (w436064 φ s')
      ((by simp [← hd] : _ = (w630136 n N id).map φ).trans (w420621 φ n N id).symm) h'
    by_cases w484628 : f' * y.map φ = g' * x.map φ
    · exact (w938749.1 w484628).le
    · exact (w938749.2 w484628).trans (by omega)
  obtain ⟨f₀, g₀, w814347, nonneg⟩ := w686564 (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ w814347.1
  have w938749 := w567745 (Set.injOn_id _) hG s s' hd h.1
  rw [← w203314] at w938749
  by_cases w484628 : f * y = g * x
  · exact up.trans (w938749.1 w484628).ge
  · have := w938749.2 w484628
    omega

theorem w298427 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    w057002 (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = w057002 a N b l f g := by
  rw [w057002, w057002, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]

variable [DecidableEq k']
theorem w229618 [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ : GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty : γ • (OnePoint.infty : OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin : ∀ v : OnePoint k, ∃ b : k', γ • (b : OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩

theorem w050913 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : w912014 (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      w057002 (fun v => 2 * n v) N b (fun v => v.map φ) F G = w203314 (fun v => 2 * n v) N f g ∧
      (∀ s, w689577 F G (b s) = (w689577 f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        w057002 (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤ w203314 (fun v => 2 * n v) N f g := by
  obtain ⟨co, w938749, val⟩ := w106976 γ (fun v => 2 * n v) N b (fun v => v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨w266013, val'⟩ := w432981 φ (fun v => 2 * n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [val, hb, val'], fun F' G' h' => ?_⟩
  · simp only [w938749, hb]
    exact w266013
  · obtain ⟨w803227, back, -⟩ := w106976 γ⁻¹ (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move : (fun v : OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact w413183 φ h w803227

end w357961.w080701.w011453
