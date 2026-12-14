import P.M17190

namespace w439130.w705092.v262492

theorem w637473 : w069302 := by
  intro w727006 w118515 _ w966067 w346223 n X _ U β hU hβ h ε hε
  have hα : U.w021741 U.α :=
    Submodule.subset_span (w727006.w998366 (n + 1) X U hU.1).2.2.2.2.2.2.1
  have w117673 : (0 : ℝ) < ε / 2 := by positivity
  have hsum : U.w021741 ((ε / 2) • U.α + β) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hα) hβ
  have key : 0 < U.w907786 ((ε / 2) • U.α + β) := by
    rcases h with h | h
    · have ht := h (2 / ε) (by positivity)
      have w123776 : U.w021741 (U.α + (2 / ε) • β) :=
        Submodule.add_mem _ hα (Submodule.smul_mem _ _ hβ)
      have w269974 := (w118515 n X U _ hU w123776).2.1 (ε / 2) w117673
      have heq : (ε / 2) • (U.α + (2 / ε) • β) = (ε / 2) • U.α + β := by
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [← heq, w269974]
      exact mul_pos (pow_pos w117673 _) ht
    · have w114966 := w966067 n X U hU
      have hle := (w346223 n X Empty U (fun i => i.elim) hU (fun i => i.elim)).2 ((ε / 2) • U.α) β
        (Submodule.smul_mem _ _ hα) hβ h
      rw [(w118515 n X U U.α hU hα).2.1 (ε / 2) w117673, w114966.2.1] at hle
      exact lt_of_lt_of_le (mul_pos (pow_pos w117673 _) (Nat.cast_pos.mpr w114966.1)) hle
  have w362547 := (w118515 n X U _ hU hsum).2.2.2.2.2.2.1 key (ε / 2) w117673
  convert w362547 using 1
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end w439130.w705092.v262492
