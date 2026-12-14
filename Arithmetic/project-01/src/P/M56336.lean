module
public import P.M43510
public import P.M13120
public import P.M62934
public import P.M97655

@[expose] public section

noncomputable section

namespace w439130.w611278.v281166

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem w398355 (g : ℕ) : Fintype.card (w574215 g) = w957111 g := by
  rw [w957111, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private def w929995 {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) : MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial m (c ^ m none * P.coeff m)

private theorem w336211 {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) (m : Option σ →₀ ℕ) :
    (w929995 c P).coeff m = c ^ m none * P.coeff m := by
  classical
  rw [w929995, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, mul_zero]

private theorem w686721 {σ : Type} [Fintype σ] (c : ℤ) (P : MvPolynomial (Option σ) ℤ)
    (z : Option σ → ℂ) :
    aeval z (w929995 c P) = aeval (fun o => Option.elim o ((c : ℂ) * z none) fun i => z (some i)) P := by
  conv_rhs => rw [P.as_sum]
  rw [w929995, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow,
    mul_pow]
  ring

private theorem w309523 {σ : Type} {P : MvPolynomial σ ℤ} {a : σ →₀ ℕ}
    (ha : a ∈ P.support) (s : σ) : a s ≤ P.totalDegree :=
  (Finsupp.le_degree s a).trans (le_totalDegree ha)

theorem w290310 (hM : 0 < M) {k H E C δ : ℕ} (w307406 : w764859 g M C) (hC : 1 ≤ C)
    (hk : 1 ≤ k) (hH : 2 ^ g ≤ H) (hδ : 0 < δ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) (U : w034115 g)
    (V : w985452 g M → w034115 g) (hU : U ∈ w666587 g M)
    (w250039 : ∀ x : w144373 g, U.1 x = x.1 none ^ k * u (w144437 x.1))
    (hV : ∀ Γ : w398124 g M, Γ.v576004 (V Γ.w925134) = (δ : ℂ) • U)
    (w704091 : ∀ κ, w401280 M k H E (V κ)) : w681483 (w131092 g M k H E C δ) M k u := by
  classical
  intro f
  let X : Option (Option (w574215 g)) → w034115 g :=
    fun o => Option.elim o ((δ : ℂ) • U) fun i => w252331 M (f i)
  let Y : w985452 g M → Option (Option (w574215 g)) → w034115 g :=
    fun κ o => Option.elim o (V κ) fun i => w470528 κ (f i)
  let w : Option (Option (w574215 g)) → ℕ := fun o => Option.elim o k fun _ => 1
  have hcard : Fintype.card (Option (Option (w574215 g))) = w957111 g + 2 := by
    rw [Fintype.card_option, Fintype.card_option, w398355]
  have hX : ∀ o, X o ∈ w666587 g M ∧ w912376 (w o) (X o) := by
    rintro (_ | i)
    · refine ⟨?_, w912376.smul ⟨u, w250039⟩ _⟩
      change (δ : ℂ) • U ∈ w666587 g M
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hU δ
    · exact ⟨w343485 M (f i), w246717 M (f i)⟩
  have hY : ∀ (Γ : w398124 g M) o, Γ.v576004 (Y Γ.w925134 o) = X o := by
    rintro Γ (_ | i)
    · exact hV Γ
    · exact w446586 hM Γ (f i)
  have w819663 : ∀ κ o, w401280 M (w o) H E (Y κ o) := by
    rintro κ (_ | i)
    · exact w704091 κ
    · exact ((w221390 hM (κ.1 (f i))).mono hH (Nat.zero_le E)).w830297 hM _
  have hw : ∀ o, 1 ≤ w o ∧ w o ≤ k := by
    rintro (_ | _)
    · exact ⟨hk, le_rfl⟩
    · exact ⟨le_rfl, hk⟩
  obtain ⟨P, hP0, hPdeg, w077374, w769764⟩ := w029774 hM X Y w (some none) hcard.ge rfl hw
    (Nat.one_le_two_pow.trans hH) hC hX hY w819663 w307406
  rw [hcard] at hPdeg w077374
  have w035517 : (δ : ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hsub : (w929995 (δ : ℤ) P).support ⊆ P.support := fun m hm => by
    rw [mem_support_iff, w336211] at hm
    exact mem_support_iff.mpr (right_ne_zero_of_mul hm)
  refine ⟨w929995 (δ : ℤ) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp hP0
    intro h
    have h' := congrArg (fun q => q.coeff m) h
    rw [w336211] at h'
    have h'' : (δ : ℤ) ^ m none * P.coeff m = 0 := h'
    exact hm ((mul_eq_zero.mp h'').resolve_left (pow_ne_zero _ w035517))
  · refine ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)).trans
      (hPdeg.trans (Nat.le_add_right _ _))
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    calc ∑ a ∈ (w929995 (δ : ℤ) P).support, ((w929995 (δ : ℤ) P).coeff a).natAbs
        ≤ ∑ a ∈ P.support, ((w929995 (δ : ℤ) P).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ a ∈ P.support, δ ^ a none * (P.coeff a).natAbs := by
          simp only [w336211, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ ∑ a ∈ P.support, δ ^ w196472 g M (w957111 g + 2) k C * (P.coeff a).natAbs :=
          Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right hδ ((w309523 ha none).trans hPdeg))
      _ = δ ^ w196472 g M (w957111 g + 2) k C * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ δ ^ w196472 g M (w957111 g + 2) k C * w709602 g M (w957111 g + 2) k H E C :=
          Nat.mul_le_mul_left _ w077374
      _ ≤ w131092 g M k H E C δ := by
          rw [w131092, mul_comm]
          exact Nat.le_add_left _ _
  · rintro ⟨μ, τ⟩ hτ
    obtain ⟨x, w972444, w450180⟩ := w959643 hτ μ
    have w107972 : aeval (fun o => (X o).1 x) P = 0 := by
      have h := comp_aeval_apply (f := X) ((w439130.w056416.w999892.v080867 x).restrictScalars ℤ) P
      rw [w769764, map_zero] at h
      exact h.symm
    rw [w686721]
    refine (congrArg (fun z => aeval z P) (funext fun o => ?_)).trans w107972
    rcases o with _ | i
    · change ((δ : ℤ) : ℂ) * (μ ^ k * u τ) = w439130.w056416.w999892.v080867 x ((δ : ℂ) • U)
      rw [map_smul, smul_eq_mul]
      change _ = _ * U.1 x
      rw [w250039, w972444, w450180, Int.cast_natCast]
    · change μ * w667951 M τ (f i) = (w252331 M (f i)).1 x
      rw [w025360, w972444, w450180]

end w439130.w611278.v281166
