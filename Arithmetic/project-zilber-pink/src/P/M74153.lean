import P.M81118
import P.M04731

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix w228282.w753698 w228282.LT.w605654 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

theorem w914503 (𝔩 : Lie G) (T : w300491 G) : w457948 𝔩 T ≤ G ^ 2 := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix, sq])
theorem w177861 {𝔩 𝔨 : Lie G} (h : 𝔩 ≤ 𝔨) (T : w300491 G) : w457948 𝔩 T ≤ w457948 𝔨 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem w573185 (l : w326116) {s : w300491 (g₁ + r₁)} {T₀ T : w300491 (g + r)} {𝔩 : Lie (g + r)} (hs : s ∈ w982834 g₁ r₁) (n0 : w496948 𝔩 T₀)
    (w : T ∈ v460018 𝔩 T₀) : sd (w228578 (w228578 s T₀) T) ≤ sd (w228578 s T₀) + w457948 (𝔩 ⊓ v804134 T) T := by
  have h0 := (w505129 s T₀).2 ⟨hs, n0.1⟩
  have h := (w505129 _ T).2 ⟨h0, w.1⟩
  have n1 := ((l.w077218 _ _ _ _ n0).2.1 T w).1
  obtain ⟨a1, -, a2, a3, -⟩ := (l.w556812 g r).2.2 T w.1
  obtain ⟨w747348, -, -, w462446, -⟩ := (l.w556812 g r).2.2 T₀ n0.1
  have w966260 := (a3 𝔩 n0.2.1).1 n1
  have key := w969021 l.w751528 h (fun A B => B ∈ v804134 T ∧ ∃ A' B₀, A = w496204 A' B₀ ∧ B₀ ∈ 𝔩.normalizer ∧ B - B₀ ∈ 𝔩)
    ⟨zero_mem _, 0, 0, w649876.symm, zero_mem _, by simp⟩ (by
      rintro _ B _ B' ⟨x1, A, C, rfl, w838305, w862646⟩ ⟨w223984, A', C', rfl, y2, w501625⟩
      refine ⟨⟨add_mem x1 w223984, _, _, w682522 .., add_mem w838305 y2, add_sub_add_comm B B' C C' ▸ add_mem w862646 w501625⟩,
        LieSubalgebra.lie_mem _ x1 w223984, _, _, w032830 .., LieSubalgebra.lie_mem _ w838305 y2, ?_⟩
      have := sub_mem ((𝔩.mem_normalizer_iff _).1 w838305 _ w501625) ((𝔩.mem_normalizer_iff _).1 (w966260 w223984) _ w862646)
      convert this using 1
      simp only [Ring.lie_def]
      noncomm_ring) (by
      rintro c _ B ⟨x1, A, C, rfl, w838305, w862646⟩
      exact ⟨LieSubalgebra.smul_mem _ c x1, _, _, w410701 .., LieSubalgebra.smul_mem _ c w838305, smul_sub c B C ▸ 𝔩.smul_mem c w862646⟩)
    fun f => ⟨w101330.1 a1.2.2 f, _, _, by rw [w787954 l.w751528 s T₀ h0, w360105 _ f.map_zero],
      (w462446 𝔩 n0.2.1).1 n0 (w101330.1 w747348.2.2 f), Matrix.map_sub f f.map_sub (w779923 T) (w779923 T₀) ▸ w101330.1 w.2 f⟩
  obtain ⟨𝔨, w456038, w475049, w303567⟩ := w877959 l _ _ _ _ _ h0 T w.1
  refine w303567.le.trans (Nat.add_le_add_left ((((l.w077218 _ _ _ _ w456038).2.2.2.1 _ ((l.w077218 _ _ _ _ n1).2.2.2.1 _
    (a2 _ a1).1).1).2.2.2.1.1 fun T' h' => ⟨h'.1, w101330.2 fun f => ?_⟩).trans (w177861 inf_le_right T)) _)
  have c := w475049.le h'
  have d := w101330.1 (sub_mem c.2.2 ((l.w556812 _ _).2.2 _ h).1.2.2) f
  rw [w787954 l.w751528 _ T' c.1, w787954 l.w751528 _ T h, w097241, sub_self, w360105 _ f.map_zero,
    Matrix.map_zero _ f.map_zero] at d
  obtain ⟨_, B, ⟨x1, A, C, rfl, -, w862646⟩, e⟩ := key _ d
  obtain ⟨e1, rfl⟩ := w592851 e
  obtain ⟨-, rfl⟩ := w592851 (w649876.trans e1)
  rw [sub_zero] at w862646
  exact ⟨w862646, x1⟩

theorem w183696 (l : w326116) : w335341 := by
  intro g r j 𝔩 τ₀ p n h
  induction j with
  | zero => exact (w914503 _ _).trans (by simp)
  | succ j ih =>
    rcases j with _ | j
    · exact (w914503 _ _).trans (by simp)
    have a := (l.w077218 _ _ _ _ n).2.1 _ (h (Fin.last j).castSucc)
    have := w573185 l (w419421 j (Fin.init (Fin.init p)) fun _ => (h _).1) a.1 (a.2.1.ge (h (Fin.last (j + 1))))
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact this.trans (Nat.add_le_add_right (ih (Fin.init p) fun _ => h _) _)

end w228282.w018871
