module
public import P.M83516
public import P.M52652

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K] {σ : v088177} {ξ υ : K}
  {x : σ.w420227 → k}

private theorem w620966 {A : w385141 k K} {s : Fin 3 → K} (h0 : s 0 ∈ w169090 A) (h1 : s 1 ∈ w169090 A)
    (hs0 : s 0 ≠ 0) (hx : w125730 s ≠ 0) : (w269440 k (w125730 s))⁻ ≤ w269440 k (s 0) + A := by
  have hmul : w125730 s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  rw [Finsupp.le_def]
  intro P
  have a := (w904456 hs0).1 h0 P
  have b := (w904456 hs1).1 h1 P
  have c := P.v232594 hx hs0
  rw [hmul] at c
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    w042603, Finsupp.coe_zero, Pi.zero_apply]
  omega

private theorem w471112 {A : w385141 k K} {s : Fin 3 → K} (hs0 : s 0 ≠ 0) (hx : w125730 s ≠ 0)
    (he : (w269440 k (w125730 s))⁻ = w269440 k (s 0) + A) (P : v921748 k K) : w279540 A (s 0) P ∨ w279540 A (s 1) P := by
  have hmul : w125730 s * s 0 = s 1 := div_mul_cancel₀ _ hs0
  have hs1 : s 1 ≠ 0 := hmul ▸ mul_ne_zero hx hs0
  have c := P.v232594 hx hs0
  rw [hmul] at c
  have e := DFunLike.congr_fun he P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
    w042603, Finsupp.coe_zero, Pi.zero_apply] at e
  unfold w279540
  rw [P.w719894 hs0, P.w719894 hs1, WithZero.exp_inj, WithZero.exp_inj]
  omega

namespace v088177

private theorem Core.w138712 (h : Core x) (hc : σ.w163507 ξ υ (w399135 x) (w872776 x))
    (c : σ.Γ) (j : Fin 3) :
    σ.w462496 ξ υ (w399135 x) (w872776 x) c j ∈ w169090 (((4 : ℕ) : ℤ) • w963748 k ξ) := by
  have hm := h.w762682 hc (σ.s c j)
  simp only [w000012, σ.w778034] at hm
  exact hm

omit [IsAlgClosed k] [w523590 k K] in
private theorem Core.w550339 (h : Core x) (hc : σ.w163507 ξ υ (w399135 x) (w872776 x)) :
    σ.w462496 ξ υ (w399135 x) (w872776 x) (σ.base 1) 0 ^ 19 =
      σ.w000012 ξ υ (w399135 x) (w872776 x) (σ.inf 0) *
          σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0 ^ 9 +
        σ.w000012 ξ υ (w399135 x) (w872776 x) (σ.inf 1) *
          σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0 ^ 8 := by
  obtain ⟨w618899, -, hy⟩ := hc.w761204
  have hinf := h.inf
  simp only [w762517] at hinf
  obtain ⟨q, hq⟩ := hinf
  have he := congrArg (aevalAeval ξ υ) hq
  rw [map_mul, w618899.aeval_eq_zero, zero_mul, map_sub, sub_eq_zero] at he
  simp only [map_add, map_mul, map_pow, pow_mul'] at he
  simp only [w462496, w000012, w777204, w916766, σ.w569330, pow_mul']
  have hz := pow_ne_zero σ.w095456 hy
  generalize aevalAeval ξ υ (derivative (w399135 x σ.w827718)) ^ σ.w095456 = z at hz he ⊢
  field_simp
  linear_combination he

private theorem Core.w381914 (h : Core x) (hc : σ.w163507 ξ υ (w399135 x) (w872776 x))
    (P : v921748 k K) :
    0 ≤ P.v121985 (σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0) + 4 * w963748 k ξ P ∧
      -(P.v121985 (σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0) + 4 * w963748 k ξ P) ≤ P.v121985 ξ ∧
      (1 ≤ P.v121985 (σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0) + 4 * w963748 k ξ P →
        P.v121985 ξ = -1 ∧ P.v121985 (σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0) + 4 * w963748 k ξ P = 1) := by
  obtain ⟨w618899, hsep, -⟩ := hc.w761204
  have hξ : ξ ≠ 0 := w618899.transcendental.ne_zero
  have hs0 := hc.ne_zero σ.w827718
  have hmul : ξ * σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0 =
      σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 1 := by
    calc ξ * σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0 =
        σ.w940468 ξ υ (w399135 x) (w872776 x) σ.w827718 *
          σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0 := by rw [hc.w598979]
      _ = _ := div_mul_cancel₀ _ hs0
  have hs1 : σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 1 ≠ 0 := hmul ▸ mul_ne_zero hξ hs0
  have a := (w904456 hs0).1 (h.w138712 hc σ.w827718 0) P
  have b := (w904456 hs1).1 (h.w138712 hc σ.w827718 1) P
  have c := P.v232594 hξ hs0
  rw [hmul] at c
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at a b
  refine ⟨by omega, by omega, fun ho => ?_⟩
  have hnot : ¬σ.w044132 ξ υ (w399135 x) (w872776 x) (σ.base 0) P := fun hg => by
    have he := h.w740742 hc hg
    unfold w279540 at he
    rw [P.w719894 hs0, WithZero.exp_inj] at he
    simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he
    omega
  have he1 := h.w740742 hc ((h.w377043 hc P).resolve_left hnot)
  unfold w279540 at he1
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at he1
  have w789970 := (w459524.1 (h.w762682 hc (σ.inf 0))) P
  have hga := (w459524.1 (h.w762682 hc (σ.inf 1))) P
  simp only [σ.w569330, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat] at w789970 hga
  have w573381 := P.1.map_add (σ.w000012 ξ υ (w399135 x) (w872776 x) (σ.inf 0) *
      σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0 ^ 9)
    (σ.w000012 ξ υ (w399135 x) (w872776 x) (σ.inf 1) *
      σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0 ^ 8)
  rw [← h.w550339 hc, map_pow, map_mul, map_mul, map_pow, map_pow, he1, P.w719894 hs0] at w573381
  have hv' := w573381.trans (max_le_max (mul_le_mul_left w789970 _) (mul_le_mul_left hga _))
  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_add,
    le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp] at hv'
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hv'
  have hW : w963748 k ξ P = P.v121985 (w093574 k P.u ξ) := w038727 hsep P
  have w937357 : ¬P.1 ξ ≤ 1 := fun hreg => by
    have := (P.w866371 _).2 (w182509 P hreg)
    omega
  have w936892 : ¬0 ≤ P.v121985 ξ := fun h0 => w937357 ((P.w866371 ξ).1 h0)
  have w579870 : w093574 k P.u ξ ≠ 0 := fun h0 => by
    rw [h0] at hW
    simp only [v921748.v121985, map_zero, WithZero.log_zero, neg_zero] at hW
    omega
  have hd := w852390 P hξ
  rw [P.w719894 w579870, WithZero.exp_le_exp] at hd
  omega

theorem Core.w638054 (h : Core x) (hc : σ.w163507 ξ υ (w399135 x) (w872776 x)) :
    (∀ P : v921748 k K, -1 ≤ P.v121985 ξ) ∧
      (w269440 k ξ)⁻ = w269440 k (σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0) +
        ((4 : ℕ) : ℤ) • w963748 k ξ := by
  refine ⟨fun P => ?_, Finsupp.ext fun P => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h.w381914 hc P
    by_cases ho : 1 ≤ P.v121985 (σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0) + 4 * w963748 k ξ P
    · exact (h2 ho).1.ge
    · omega
  · obtain ⟨h0, h1, h2⟩ := h.w381914 hc P
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_add, Pi.add_apply,
      w042603, Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
    by_cases ho : 1 ≤ P.v121985 (σ.w462496 ξ υ (w399135 x) (w872776 x) σ.w827718 0) + 4 * w963748 k ξ P
    · obtain ⟨h3, h4⟩ := h2 ho
      omega
    · omega

theorem Core.w630916 (h : Core x) (hk : w368040 k σ.w095456) (hc : w309741 ξ υ (w197318 x)) :
    w847755 x ξ υ := by
  have hp := h.w915059 hk hc
  obtain ⟨-, hsep, -⟩ := hp.w761204
  have w795580 : ∀ c, (w269440 k (σ.w940468 ξ υ (w399135 x) (w872776 x) c))⁻.degree = σ.w095456 := fun c => by
    rw [w674317 (hp.w284285 c).transcendental, ← (hp.w284285 c).natDegree_eq, hp.natDegree_eq c]
  have hdx := (w408814 hsep).1
  have hg := σ.two_le
  have w675291 : w236986 k K = σ.g := by
    have h1 := w795580 σ.w827718
    rw [hp.w598979, (h.w638054 hp).2, map_add, w559978, map_zsmul, hdx, w095456] at h1
    simp only [Nat.cast_ofNat, smul_eq_mul] at h1
    omega
  have w559697 : ∀ c P, w279540 (((4 : ℕ) : ℤ) • w963748 k ξ) (σ.w462496 ξ υ (w399135 x) (w872776 x) c 0) P ∨
      w279540 (((4 : ℕ) : ℤ) • w963748 k ξ) (σ.w462496 ξ υ (w399135 x) (w872776 x) c 1) P := fun c =>
    w471112 (hp.ne_zero c) (hp.w284285 c).transcendental.ne_zero <|
      w616513 (w620966 (h.w138712 hp c 0) (h.w138712 hp c 1) (hp.ne_zero c)
        (hp.w284285 c).transcendental.ne_zero) <| by
        have h1 := w795580 c
        simp only [w940468] at h1
        rw [h1, map_add, w559978, map_zsmul, hdx, w675291, w095456]
        simp only [Nat.cast_ofNat, smul_eq_mul]
        omega
  exact
    { w858492 := w675291
      natDegree_eq := hp.natDegree_eq
      w667821 := fun c =>
        { mem := h.w138712 hp c
          free := w559697 c
          transcendental := (hp.w284285 c).transcendental
          w477668 := (hp.w284285 c).w477668
          w284285 := hp.w284285 c
          w639936 := by rw [hp.natDegree_eq c]; exact hp.w639936 c
          w346957 := hp.w346957 c }
      w598979 := hp.w598979
      w739604 := hp.w739604
      mem := h.w762682 hp
      cover := h.w377043 hp
      w595605 := (h.w638054 hp).1
      value := h.w643050 hp }

theorem w847755.v469795 (h : w847755 x ξ υ) {α : Type} [Fintype α] [DecidableEq α] {d w : ℕ} {f : α → σ.w380327}
    {L : α → v126896 d → k} (hL : v754733 x f L) (hw : 2 ≤ w) (hf : ∀ a, σ.wt (f a) = w)
    (hcard : Fintype.card α = (2 * w - 1) * (σ.g - 1)) :
    (LinearIndependent k fun a => σ.w000012 ξ υ (w399135 x) (w872776 x) (f a)) ∧
      Submodule.span k (Set.range fun a => σ.w000012 ξ υ (w399135 x) (w872776 x) (f a)) = w943667 k ξ w := by
  obtain ⟨w618899, hsep, -⟩ := h.tov420879.w915059.w761204
  have w114966 : ∀ a, σ.w000012 ξ υ (w399135 x) (w872776 x) (f a) =
      w916766 ξ υ (w197318 x) σ.w095456 w (w872776 x (f a)) := fun a => by
    simp only [w000012, w777204, hf a]
  have hli : LinearIndependent k fun a => σ.w000012 ξ υ (w399135 x) (w872776 x) (f a) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    simp only [w114966] at ht
    rw [← w204041] at ht
    have h0 : w916766 ξ υ (w197318 x) σ.w095456 w (∑ a, t a • w872776 x (f a)) =
        w916766 ξ υ (w197318 x) σ.w095456 w 0 := by
      rw [ht]
      simp [w916766]
    rw [w618899.w174153 hsep, sub_zero] at h0
    exact congrFun (w693289.w003902 (w024196 x _) hL h0)
  refine ⟨hli, ?_⟩
  have hle : Submodule.span k (Set.range fun a => σ.w000012 ξ υ (w399135 x) (w872776 x) (f a)) ≤
      w943667 k ξ w := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
    have hm := h.mem (f a)
    rw [hf a] at hm
    exact hm
  have hg := σ.two_le
  have hrank := w931112 hsep hw (h.w858492 ▸ hg)
  rw [h.w858492] at hrank
  have hfin : Module.finrank k (w943667 k ξ w) = Fintype.card α := by
    have w753256 : ((Fintype.card α : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((σ.g : ℤ) - 1) := by
      rw [hcard, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    exact_mod_cast hrank.trans w753256.symm
  have : FiniteDimensional k (w943667 k ξ w) :=
    Module.finite_of_finrank_pos (by rw [hfin, hcard]; exact Nat.mul_pos (by omega) (by omega))
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hli, hfin])

end v088177

end w439130.w250134
