import P.M10298
import P.M70614
set_option autoImplicit false

open w249175.v843837 in
theorem w249175.P.v729578 (ex : w249175.w818606) : w249175.w758992 := by
  intro ι Z _ y S p v r k a t g z z' P P' ϖ I w085426 w253539 hS d d' sp hP h0 h1 cl fr
  have w173738 := w085426.2.1
  obtain ⟨θ, w423733, ξ, w568561, h⟩ := w370229 w173738 (v688623 t y) P P' hP (w088295 w253539 t) (Sum.elim z z') h0 h1
  have q := fun i => h (.inl i) _ _ rfl rfl
  have q' := fun i => h (.inr i) _ _ rfl rfl
  simp only [Sum.elim_inl, Sum.elim_inr] at q q'
  have u : ∀ i, z i ∈ S ∧ (θ ^ a) (z i) ≠ 0 := fun i => ⟨(hS i).1, pow_ne_zero a (q i).1⟩
  have u' : ∀ i, z' i ∈ S ∧ (θ ^ a) (z' i) ≠ 0 := fun i => ⟨(hS i).2, pow_ne_zero a (q' i).1⟩
  obtain ⟨M, T, inj, e⟩ := w369847 w253539 u d sp (w252397 w423733 a) (w252397 w568561 a)
  have w : ∀ x, v ((ξ ^ a) x / (θ ^ a) x) = v (ξ x / θ x) ^ a := fun x => by
    rw [Pi.pow_apply, Pi.pow_apply, ← div_pow, map_pow]
  have p0 := v.pos h0
  have w277002 := pow_pos p0 a
  have lo : ∀ i, v ϖ ^ a ≤ v ((ξ ^ a) (z i) / (θ ^ a) (z i)) := fun i => by
    rw [w]
    exact pow_le_pow_left₀ p0.le (q i).2.1 a
  have f := ex v r (w249175.v857391 k y S) _ _ M T _ _ ((v ϖ ^ a) ^ (r - I.card)) ((v ϖ ^ a) ^ w249175.v857391 k y S) d d' inj
    (fun i => v.pos_iff.1 (w277002.trans_le (lo i))) (e z u) (e z' u') (pow_pos w277002 _) fun J w513829 =>
      ⟨w938532 w277002.le (pow_le_one₀ p0.le h1.le) lo (fun i m => by
        have w314287 := mul_pos (v638756 (v := v) (fr i m).1) (v638756 (v := v) (fr i m).2.1)
        rw [w]
        exact one_le_pow₀ ((q i).2.2.2 w314287 (w278090 w314287 (fr i m).2.2))) J, by
        rw [← w513829, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => by
          rw [w]
          exact pow_le_pow_left₀ (v.nonneg _) ((q' i).2.2.1 (cl i)) a⟩
  have c : I.card ≤ r := I.card_le_univ.trans_eq (Fintype.card_fin r)
  rw [w249175.wt, if_pos w173738, Real.log_one] at f
  simp only [Real.log_pow, Nat.cast_sub c] at f
  linarith
