import P.M75183

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix MvPolynomial w581521.L w581521.w234091
variable {D : w063846} {V : w508236 D.n} {y : w295602 D.n ℝ}

theorem w100812 (o : D.w496948 V y) {N B : ℕ} (w314287 : 0 < N) {v : w427199 D.n ℤ} (b : ∀ i j, |v i j| ≤ B)
    (h : ∀ a, w684624 (v *ᵥ a) ∈ V ∧ ∀ x ∈ V, ((N : ℚ) • w684624 a - w684624 (v *ᵥ a)) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) : w591806 V B := fun a ha => by
  have e1 : (N : ℚ) • a = ∑ j, a j • (N : ℚ) • w684624 (Pi.single j 1) :=
    ((congrArg ((N : ℚ) • ·) (pi_eq_sum_univ' a)).trans Finset.smul_sum).trans
      (Finset.sum_congr rfl fun j _ => by rw [w360149, smul_comm])
  have z := v286093.w458269 o (sub_mem (V.smul_mem (N : ℚ) ha) (sum_mem fun j (_ : j ∈ Finset.univ) =>
    V.smul_mem (a j) (h (Pi.single j 1)).1)) fun x hx => by
      rw [e1, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (h _).2 x hx, smul_zero]
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 w314287.ne' : (N : ℚ) ≠ 0) a, sub_eq_zero.1 z]
  exact Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(h _).1, _, rfl, fun i => by
    rw [mulVec_single_one]; exact b i j⟩))

theorem w265778 (w777923 : w220970) : ∃ c₁ c₂ : ℕ, ∀ (V : w508236 D.n) y (B : ℕ), D.w496948 V y → w591806 V B → ∃ (m : ℕ) (a : Fin m → w295602 D.n ℤ), m ≤ D.n ∧
    (∀ l, w684624 (a l) ∈ V ∧ (∀ i, |a l i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧ ∃ G q μ, w656009 D (a l) (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) ∧
    LinearIndependent ℚ (fun l => w684624 (a l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => w684624 (a l)) := by
  obtain ⟨c₁, h1⟩ := w727795 D
  obtain ⟨c₂, h2⟩ := w777923 D
  refine ⟨c₁, c₂, fun V y B o sp => v072991 (fun t => w684624 t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, w656009 D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (w255389 (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [w946604, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, w042049, w182631⟩ := h1 V y B 1 _ o sp ((w344394 _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (w182631 i).trans_eq (by push_cast; ring)
  exact w042049 ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (w567354 _))).1 s⟩, rfl⟩))))

end w581521.w209888.w417231
