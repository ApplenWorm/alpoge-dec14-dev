import P.M42459
import P.M74524
import P.M12672
import P.M11525
set_option autoImplicit false

noncomputable section
open MvPolynomial

theorem w249175.P.v387518 (w573453 : w249175.w865545) : w249175.w720146 := by
  intro E I I' J _ _ _ _ _ _ e α β f C ha hb w713276 hf hC hcov
  let γ : E → I ⊕ I' → ℂ := fun z => Sum.elim (α z) (β z)
  have hγ : ∀ z, γ z ≠ 0 := fun z h => (w713276 z).1 (funext fun i => congrFun h (Sum.inl i))
  have hcs : w242173.K.v144735 (J := Unit) (ι := fun _ => J) Set.univ (fun _ => f) :=
    { isOpen := hf.isOpen
      conn := hf.conn
      w464246 := fun _ => hf.w464246
      ne := fun u hu _ => hf.ne u hu
      w115587 := by
        obtain ⟨K, h1, h2, h3⟩ := hf.w115587
        refine ⟨K, h1, h2, fun u hu => ?_⟩
        obtain ⟨k, hk, c, hc⟩ := h3 u hu
        exact ⟨k, hk, fun _ => ⟨c, hc⟩⟩
      w729444 := fun u hu t ht => by
        obtain ⟨c, hc⟩ := ht ()
        exact hf.w729444 u hu t c hc }
  obtain ⟨S₀, w209012⟩ := w242173.K.v144735.w916092 (J := Unit) (ι := fun _ => I ⊕ I') (f := fun _ => γ) hcs
    (fun _ => w242173.K.w605986 isOpen_univ (w249175.P.w478512.w082161 ha hb).differentiableOn)
    (fun u _ _ => hγ u) ⟨C, hC, Set.subset_univ _, fun u _ => by
      obtain ⟨w, hw, c, c', h1, h2, h3⟩ := hcov u
      refine ⟨w, hw, fun _ => ⟨c, funext fun i => ?_⟩, fun _ => ⟨c', h3⟩⟩
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i⟩
  obtain ⟨B, hB⟩ := w573453 I I' e {P | (∃ n, P.IsHomogeneous n) ∧ ∀ z, eval (γ z) P = 0} (fun P hP => hP.1) (by
    intro y hy h0
    by_contra hy0
    have hm : w242173.K.w619142 (J := Unit) (ι := fun _ => I ⊕ I') (RingHom.id ℂ) S₀ (fun _ => y) := by
      intro c m hm
      refine (w249175.P.w478512.w510774 m c y).trans ?_
      refine w249175.P.w478512.w006037 γ y (fun P h1 h2 => hy P ⟨h1, h2⟩) _ (fun z c' => ?_) _
      have h1 := (w209012 (fun _ => γ z) (fun _ => hγ z)).2
        ⟨z, Set.mem_univ _, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun _ => c') m hm
      exact (w249175.P.w478512.w510774 m (fun _ => c') (γ z)).symm.trans h1
    obtain ⟨u, -, hu⟩ := (w209012 (fun _ => y) (fun _ => hy0)).1 hm
    obtain ⟨c, hc⟩ := hu ()
    have hc' : y = c • γ u := hc
    have hc0 : c ≠ 0 := fun h => hy0 (by rw [hc', h, zero_smul])
    rcases h0 with h0 | h0
    · refine (w713276 u).1 (funext fun i => ?_)
      have h1 : y (Sum.inl i) = 0 := congrFun h0 i
      have h2 : y (Sum.inl i) = c * α u i := congrFun hc' (Sum.inl i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0
    · refine (w713276 u).2 (funext fun i => ?_)
      have h1 : y (Sum.inr i) = 0 := congrFun h0 i
      have h2 : y (Sum.inr i) = c * β u i := congrFun hc' (Sum.inr i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0)
  refine ⟨B, fun z a b s t h1 h2 => hB a b s t ?_ fun P hP => ?_⟩
  · rw [← h1]
    exact (w713276 z).1
  · rw [← h1, ← h2]
    exact hP.2 z
