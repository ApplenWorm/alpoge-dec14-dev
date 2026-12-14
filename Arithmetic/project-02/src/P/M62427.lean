module
public import P.M46962

@[expose] public section

namespace w439130.w250134.w453766

open NumberField Module

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E] {ι : Type}

private lemma w847063 [Fintype ι] (b : Basis (Option ι) K E) (s : E) :
    b.repr s none • b none + ∑ a, b.repr s (some a) • b (some a) = s := by
  rw [← Fintype.sum_option (fun o => b.repr s o • b o), b.sum_repr]

private lemma w539502 [Finite ι] (b : Basis (Option ι) K E)
    (b' : Basis ι K (E ⧸ Submodule.span K {b none}))
    (hb : ∀ a, (Submodule.span K {b none}).mkQ (b (some a)) = b' a) (s : E) (a : ι) :
    b.repr s (some a) = b'.repr ((Submodule.span K {b none}).mkQ s) a := by
  have h₀ : (Submodule.span K {b none}).mkQ (b none) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)
  have := Fintype.ofFinite ι
  conv_rhs => rw [← w847063 b s, map_add, map_smul, h₀, smul_zero, zero_add,
    map_sum]
  simp only [map_smul, hb, b'.repr_sum_self]

theorem w959132 : w179528 := by
  intro K _ _ E _ _ _ _ M ι _ b b' I₁ I' w774095 hb h₁ h' s hs o
  have hq : ∀ a, IsIntegral ℤ ((I' : K) * b.repr s (some a)) := fun a => by
    rw [w539502 b b' hb]
    exact h' _ (Submodule.mem_map_of_mem hs) a
  rw [Nat.cast_mul, mul_assoc]
  cases o with
  | some a => exact (isIntegral_natCast I₁).mul (hq a)
  | none =>
    refine h₁ _ ?_
    let c : ι → 𝓞 K := fun a => ⟨_, hq a⟩
    have hc : ((I' : K) * b.repr s none) • b none =
        (I' : 𝓞 K) • s - ∑ a, c a • b (some a) := by
      calc _ = (I' : K) • (s - ∑ a, b.repr s (some a) • b (some a)) := by
            rw [mul_smul, ← eq_sub_of_add_eq (w847063 b s)]
        _ = (I' : K) • s - ∑ a, ((I' : K) * b.repr s (some a)) • b (some a) := by
            simp only [smul_sub, Finset.smul_sum, mul_smul]
        _ = _ := by
            congr 1
            · rw [← algebraMap_smul K (I' : 𝓞 K) s, map_natCast]
            · refine Finset.sum_congr rfl fun a _ => ?_
              rw [← algebraMap_smul K (c a)]
              rfl
    rw [hc]
    exact M.sub_mem (M.smul_mem _ hs) (M.sum_mem fun a _ => M.smul_mem _ (w774095 _))

end w439130.w250134.w453766
