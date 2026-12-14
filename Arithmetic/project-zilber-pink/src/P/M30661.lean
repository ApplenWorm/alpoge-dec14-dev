import P.M86010

set_option autoImplicit false
noncomputable section
namespace w581521.w476154.X
open Matrix Filter Topology
theorem v989340 : w024916 := by
  intro A _ _ _ _ γ c r hc hr hrc hγ hd κ _ _ U hU
  choose f g hf hfg w044520 hgn using hd
  have c0 : 0 ≤ c := by linarith
  set q := r * c ^ 2 with hq
  have q0 : 0 ≤ q := by positivity
  have w087246 : q < 1 := lt_of_le_of_lt (by rw [hq]; nlinarith [mul_nonneg hr (sq_nonneg c)]) hrc
  let Res : Matrix κ κ A × Matrix κ κ A → Matrix κ κ A := fun w => U * (1 + w.1.map γ) - (1 + w.1) * (1 + w.2)
  let w : ℕ → Matrix κ κ A × Matrix κ κ A := fun n =>
    Nat.rec (0, 0) (fun _ w => (w.1 - (Res w).map g, w.2 + (Res w).map f)) n
  have w247127 : ∀ n, (w (n + 1)).1 = (w n).1 - (Res (w n)).map g := fun _ => rfl
  have w187560 : ∀ n, (w (n + 1)).2 = (w n).2 + (Res (w n)).map f := fun _ => rfl
  have w086941 : ∀ {δ : ℝ} {R : Matrix κ κ A}, w536022 δ R → w536022 (c * δ) (R.map f) ∧ w536022 (c * δ) (R.map g) := fun h =>
    ⟨fun i j => (w044520 _).trans (mul_le_mul_of_nonneg_left (h i j) c0), fun i j => (hgn _).trans (mul_le_mul_of_nonneg_left (h i j) c0)⟩
  have key : ∀ n, w536022 (r * q ^ n) (Res (w n)) ∧ w536022 (r * c) (w n).1 ∧ w536022 (r * c) (w n).2 ∧ (w n).2.map γ = (w n).2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, v665726 (by positivity), v665726 (by positivity), ?_⟩
      · have : Res (w 0) = U - 1 := by
          show U * (1 + (0 : Matrix κ κ A).map γ) - (1 + 0) * (1 + 0) = _
          rw [Matrix.map_zero _ (map_zero γ)]; simp
        rw [this]; simpa using hU
      · exact Matrix.map_zero _ (map_zero γ)
    | succ n ih =>
      obtain ⟨a, b, d, e⟩ := ih
      set δ := r * q ^ n with hδ
      have δ0 : 0 ≤ δ := by positivity
      have w480636 : δ ≤ r := by rw [hδ]; exact mul_le_of_le_one_right hr (pow_le_one₀ q0 w087246.le)
      obtain ⟨x, y⟩ := w086941 a
      have w439957 : c * δ ≤ r * c := by nlinarith
      have hR : Res (w n) = (Res (w n)).map f + (((Res (w n)).map g).map γ - (Res (w n)).map g) := by
        ext i j; exact hfg _
      refine ⟨?_, by rw [w247127]; exact v121055 b (mono y w439957), by rw [w187560]; exact add d (mono x w439957), ?_⟩
      · have : Res (w (n + 1)) = -((U - 1) * ((Res (w n)).map g).map γ) + (Res (w n)).map g * (w n).2
            - (w n).1 * (Res (w n)).map f + (Res (w n)).map g * (Res (w n)).map f := by
          have m : ((w n).1 - (Res (w n)).map g).map γ = (w n).1.map γ - ((Res (w n)).map g).map γ := by
            ext i j; simp
          have hR' : U * (1 + (w n).1.map γ) - (1 + (w n).1) * (1 + (w n).2) =
            (Res (w n)).map f + (((Res (w n)).map g).map γ - (Res (w n)).map g) := hR
          show U * (1 + (w (n + 1)).1.map γ) - (1 + (w (n + 1)).1) * (1 + (w (n + 1)).2) = _
          rw [w247127, w187560, m]
          generalize (Res (w n)).map f = X at *
          generalize ((Res (w n)).map g).map γ = Z at *
          generalize (Res (w n)).map g = Y at *
          have := sub_eq_iff_eq_add.1 hR'
          calc _ = U * (1 + (w n).1.map γ) - U * Z - (1 + ((w n).1 - Y)) * (1 + ((w n).2 + X)) := by noncomm_ring
            _ = _ := by rw [this]; noncomm_ring
        rw [this]
        have e1 : r * q ^ (n + 1) = r * c * (c * δ) := by rw [hδ, hq]; ring
        have p1 : 0 ≤ c * δ := by positivity
        have p2 : 0 ≤ r * c := by positivity
        rw [e1]
        refine add (v121055 (add (v480196 ?_) ?_) (mul p2 p1 b x)) (mono (mul p1 p1 y x) (mul_le_mul_of_nonneg_right w439957 p1))
        · exact mono (mul hr p1 hU (map γ (fun x => (hγ x).le) y)) (mul_le_mul_of_nonneg_right (by nlinarith) p1)
        · rw [mul_comm]; exact mul p1 p2 y d
      · rw [w187560]; ext i j
        have := congrFun (congrFun e i) j
        simp only [Matrix.map_apply, Matrix.add_apply, map_add] at this ⊢
        rw [this, hf]
  obtain ⟨V, hV⟩ := v054060 (fun n => (w n).1) (C := c * r) w087246 fun n => by
    rw [w247127, mul_assoc]; simpa using v480196 (w086941 (key n).1).2
  obtain ⟨X, hX⟩ := v054060 (fun n => (w n).2) (C := c * r) w087246 fun n => by
    rw [w187560, mul_assoc]; simpa using (w086941 (key n).1).1
  have fx : X.map γ = X := tendsto_nhds_unique (w145740 γ hγ hX) (by simpa only [(key _).2.2.2] using hX)
  have m1 : ∀ Y : Matrix κ κ A, (1 + Y).map γ = 1 + Y.map γ := fun Y => by
    rw [Matrix.map_add _ (map_add γ), Matrix.map_one _ (map_zero γ) (map_one γ)]
  refine ⟨1 + V, 1 + X, ?_, ?_, by rw [m1, fx], ?_⟩
  · simpa using w019138 hV tendsto_const_nhds (.of_forall fun n => (key n).2.1)
  · simpa using w019138 hX tendsto_const_nhds (.of_forall fun n => (key n).2.2.1)
  · have t : Tendsto (fun n => Res (w n)) atTop (𝓝 (U * (1 + V.map γ) - (1 + V) * (1 + X))) :=
      (((w145740 γ hγ hV).const_add 1).const_mul U).sub ((hV.const_add 1).mul (hX.const_add 1))
    rw [m1, ← sub_eq_zero]
    exact w999366 fun ε e => mono (w019138 t (w281695 q0 w087246) (.of_forall fun n => (key n).1)) e.le
end w581521.w476154.X
