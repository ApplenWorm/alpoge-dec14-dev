import P.M38924

namespace w595962

variable {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem w401219.mono {g M d D A D' A' : ℕ} (h : w401219 g M d D A) (hD : D ≤ D') (hA : A ≤ A') :
    w401219 g M d D' A' := fun K _ X S σ U t u a b c e => by
  obtain ⟨L, _, z, N, R, h₁, r₁, r₂, h₂, h₃⟩ := h K X S σ U t u a b c e
  have : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  exact ⟨L, _, z, N, R, h₁.trans hD, r₁, r₂, h₂, h₃.trans (by gcongr)⟩

theorem w877986 (p : w656138) (h : w528229 M C) : w791771 := fun g =>
  have ⟨_, _, p⟩ := p
  have ⟨a, b, c⟩ := h (8 * g)
  ⟨_, a, b, fun d => ⟨_, _, p g _ d _ _ a b c fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩

theorem w296488 (p : w656138) (h : w528229 M C) (hM : Computable M) (hC : Computable₂ C) :
    w377807 := by
  obtain ⟨D, hD, p⟩ := p
  have add := Primrec.nat_add.to_comp
  have e : Computable fun g : ℕ => 8 * g := Primrec.nat_mul.to_comp.comp (.const 8) .id
  have n : Computable fun x : ℕ × ℕ => D (x.1 + M (8 * x.1) + x.2) :=
    hD.comp (add.comp (add.comp .fst (hM.comp (e.comp .fst))) .snd)
  let s (g k : ℕ) : ℕ := k.rec 1 fun i r => r + C (8 * g) i
  have le (g k) : 1 ≤ s g k ∧ ∀ i < k, C (8 * g) i ≤ s g k := by
    induction k with
    | zero => exact ⟨le_rfl, nofun⟩
    | succ k r => exact ⟨r.1.trans le_self_add, fun i l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim
        (fun l => (r.2 i l).trans le_self_add) fun q => q ▸ le_add_self⟩
  refine ⟨_, fun g d => D (g + M (8 * g) + d) * s g (D (g + M (8 * g) + d) + 1), hM.comp e,
    Primrec.nat_mul.to_comp.comp n (Computable.nat_rec (Computable.succ.comp n) (.const 1)
      (add.comp (Computable.snd.comp .snd) (hC.comp (e.comp (Computable.fst.comp .fst))
        (Computable.fst.comp .snd))).to₂), fun g => ?_⟩
  obtain ⟨a, b, c⟩ := h (8 * g)
  exact ⟨a, b, fun d => (p g _ d _ _ a b c fun i l => (le g _).2 i (Nat.lt_succ_of_le l)).mono
    (Nat.le_mul_of_pos_right _ (le g (D (g + M (8 * g) + d) + 1)).1) le_rfl⟩

end w595962
