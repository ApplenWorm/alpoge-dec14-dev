module

public import P.M34854
public import P.M33771
public import P.M74183
public import P.M17797

@[expose] public section

noncomputable section
open scoped BigOperators

namespace w920300.v349236.w785909.w203786

open w357961 w357961.w080701 w357961.w080701.w063112 w883580.Field w920300.v349236.w785909

variable {S : w923560} {D : Type} [Fintype D] [DecidableEq D]

abbrev w774157 (S : w923560) (D : Type) : Type := w778835 D S.w211167 × ((j : Fin S.r) → w778835 D (S.N (j + 1)))

def w787119 (p : w774157 S D) (j : ℕ) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((p.1 c).val : ℤ)
  else if h : j ≤ S.r then ((p.2 ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def w613273 (p : w774157 S D) : (j : Fin S.r) → w778835 D (S.w997774 j) := fun j c =>
  ((w787119 p j c / S.P + w787119 p (j + 1) c : ℤ) : ZMod (S.w997774 j))

theorem w457417 : S.N S.r = S.w * S.P ^ (S.r + S.a) := by
  simp only [w923560.N, w923560.Ω, Nat.sub_self, zero_mul, add_zero]
  ring

def w893130 (p : w774157 S D) : D → Fin (S.P ^ (S.r + S.a)) := fun c =>
  ⟨(p.2 ⟨S.r - 1, by have := S.w879364; omega⟩ c).val / S.w, by
    refine (Nat.div_lt_iff_lt_mul S.w030100).2 ?_
    have h1 : (p.2 ⟨S.r - 1, by have := S.w879364; omega⟩ c).val < S.N (S.r - 1 + 1) := ZMod.val_lt _
    have h2 : S.r - 1 + 1 = S.r := by have := S.w879364; omega
    have h3 : S.N (S.r - 1 + 1) = S.w * S.P ^ (S.r + S.a) := by rw [h2, w457417]
    rw [mul_comm]
    exact h1.trans_eq h3⟩

def v926915 (S : w923560) (D : Type) [Fintype D] [DecidableEq D] (p : w774157 S D) :
    ((j : Fin S.r) → w778835 D (S.w997774 j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  (w613273 p, Fintype.equivFin _ (w893130 p))

theorem w321171 : Function.Injective (v926915 S D) := by
  intro p p' h
  simp only [v926915, Prod.mk.injEq] at h
  obtain ⟨hH, hT⟩ := h
  have hT' := (Fintype.equivFin _).injective hT
  have key : ∀ c, ∀ j ≤ S.r, w787119 p j c = w787119 p' j c := by
    intro c
    refine w247281.w201723 S (fun j => w787119 p j c) (fun j => w787119 p' j c) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨((p.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [w787119]⟩
    · exact ⟨((p'.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [w787119]⟩
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [w787119, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [w787119, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p'.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j hj
      exact congrFun (congrFun hH ⟨j, hj⟩) c
    · have hr0 : S.r ≠ 0 := by have := S.w879364; omega
      have hq := congrArg Fin.val (congrFun hT' c)
      simp only [w893130] at hq
      simp only [w787119, hr0, le_refl, dif_neg, dif_pos, not_false_eq_true]
      rw [← Int.natCast_div, ← Int.natCast_div, hq]
  refine Prod.ext (funext fun c => ?_) (funext fun i => funext fun c => ?_)
  · have h0 := key c 0 (Nat.zero_le _)
    simp only [w787119, dif_pos] at h0
    have w976298 : (S.Ω : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.Ω
    exact ZMod.val_injective _ (by exact_mod_cast mul_left_cancel₀ w976298 h0)
  · have h1 := key c (i + 1) (by omega)
    have w802658 : (i : ℕ) + 1 ≠ 0 := by omega
    have hir : (i : ℕ) + 1 ≤ S.r := by omega
    simp only [w787119, w802658, hir, dif_neg, dif_pos, not_false_eq_true, Nat.add_sub_cancel] at h1
    exact ZMod.val_injective _ (by exact_mod_cast h1)

theorem v547014 : Fintype.card (w774157 S D) =
    Fintype.card (((j : Fin S.r) → w778835 D (S.w997774 j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a))))) := by
  have hN : ∀ j, S.N j = S.P * S.w997774 j := v776857.w287948 S
  have h0 : ∏ j : Fin S.r, S.N j = S.P ^ S.r * ∏ j : Fin S.r, S.w997774 j := by
    simp only [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (∏ j : Fin S.r, S.N j) * S.N S.r = S.N 0 * ∏ j : Fin S.r, S.N (j + 1) := by
    have a := Fin.prod_univ_castSucc (fun j : Fin (S.r + 1) => S.N j)
    have b := Fin.prod_univ_succ (fun j : Fin (S.r + 1) => S.N j)
    simp only [Fin.coe_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ] at a b
    rw [← a, b]
  rw [v776857.w410180, w457417, h0] at h1
  have hpos : 0 < S.P ^ S.r * S.w := Nat.mul_pos (pow_pos (v776857.w086207 S) _) S.w030100
  have hbase : S.w211167 * ∏ j : Fin S.r, S.N (j + 1) = (∏ j : Fin S.r, S.w997774 j) * S.P ^ (S.r + S.a) := by
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc S.P ^ S.r * S.w * (S.w211167 * ∏ j : Fin S.r, S.N (j + 1))
        = S.Ω * S.w211167 * ∏ j : Fin S.r, S.N (j + 1) := by simp only [w923560.Ω]; ring
      _ = S.P ^ S.r * (∏ j : Fin S.r, S.w997774 j) * (S.w * S.P ^ (S.r + S.a)) := h1.symm
      _ = S.P ^ S.r * S.w * ((∏ j : Fin S.r, S.w997774 j) * S.P ^ (S.r + S.a)) := by ring
  simp only [w774157, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow, ← pow_mul, pow_mul, ← mul_pow, hbase]

def w152584 (S : w923560) (D : Type) [Fintype D] [DecidableEq D] :
    w774157 S D ≃ ((j : Fin S.r) → w778835 D (S.w997774 j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  Equiv.ofBijective (v926915 S D) ((Fintype.bijective_iff_injective_and_card _).2 ⟨w321171, v547014⟩)

variable (L : w673210 S D)

theorem w036120 : w369767 fun ω => (L.V ω, L.A ω) := by
  have h1 := w949131 (E := fun ω => L.w110366 ω) (E' := fun ω => (L.V ω, L.A ω, L.U ω)) L.w405995
  have h2 := w523873 h1 (Equiv.prodAssoc _ _ _).symm
  exact w812984 (E := fun ω => (L.V ω, L.A ω)) (E' := fun ω => L.U ω) h2

theorem w806964 (ω : w131897) : w152584 S D (L.V ω, L.A ω) =
    ((fun j : Fin S.r => L.H j ω), Fintype.equivFin _ (w893130 (L.V ω, L.A ω))) :=
  rfl

theorem w859888 : w369767 fun ω (j : Fin S.r) => L.H j ω := by
  have h := w523873 (w036120 L) (w152584 S D)
  simp only [w806964] at h
  exact w812984 h

theorem w727747 : ∃ (m : ℕ) (C : w131897 → Fin m),
    w369767 (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ w704569 C (fun ω => (L.V ω, L.A ω)) ∧
      w704569 (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) := by
  have h := w523873 (w036120 L) (w152584 S D)
  simp only [w806964] at h
  refine ⟨_, fun ω => Fintype.equivFin _ (w893130 (L.V ω, L.A ω)), h,
    w733382 (fun ω => (L.V ω, L.A ω)) (fun p => Fintype.equivFin _ (w893130 p)), ?_⟩
  intro ω ω' e
  refine (w152584 S D).injective ?_
  rw [w806964, w806964]
  exact e

end w920300.v349236.w785909.w203786
