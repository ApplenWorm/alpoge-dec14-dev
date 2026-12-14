import P.M92955
import P.M03498
import P.M69477

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace v287062

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem v841465 (b : w267866 L t) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : ∃ c : Ω, c ≠ 0 ∧ b.1 c = 1 ∧
    ∀ V : ValuationSubring F, (∀ a, b.1 a ≤ 1 → algebraMap Ω F a ∈ V) →
      ∃ i, ∃ a ∈ V, ∑ i, w220534 Ω (l i) * s i = c • (a * s i ^ 1) := by
  refine ⟨1, one_ne_zero, map_one _, fun V hV => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (s i)) ⟨i₀, Finset.mem_univ _⟩
  have hp : s i ≠ 0 :=
    (map_ne_zero _).1 (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))).ne'
  refine ⟨i, ∑ e, w220534 Ω (l e) * (s e / s i), sum_mem fun e _ => mul_mem (hV _ (b.v179990 _))
    ((V.valuation_le_one_iff _).1 ?_), by simp [Finset.sum_mul, mul_assoc, hp]⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hi e (Finset.mem_univ _)) zero_le'

theorem w765930 (Z : Finset (w877358 Ω F)) (g : w877358 Ω F → ℝ) :
    (∑ P ∈ Z, Finsupp.single P 1 : v211053 Ω F).sum (fun P k => (k : ℝ) * g P) = ∑ P ∈ Z, g P := by
  rw [← Finsupp.sum_finset_sum_index (by simp) (by simp [add_mul])]
  simp

end v287062

theorem w945493 : w988212 := by
  intro ⟨hC, hA⟩ w649543 hK hG L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S hS hd J _ R hR
  have := hx.closed
  have hm := hA.mean L Ω t ht
  choose Q w087246 w105579 using fun j => (hB.w482450 F y hy _ _ hS.v164908).w688782 _ _ (hR j).v164908
  obtain ⟨c, a, Z, c1, rfl, w915672, w905775⟩ := hG L Ω K t x ht hx F S hS hd (Finset.univ.biUnion Q) (by simp [w087246])
  obtain ⟨s1, -, s2⟩ := (w649543 Ω F).1 S hS
  have h1 : ∀ b : w267866 L t, w162444 (fun s : S => (s : F)) 1 b.1 (∑ s : S, w220534 Ω (c s) * (s : F)) = 1 := fun b => by
    refine IsLeast.csInf_eq ⟨v287062.v841465 b hS.v164908 c, ?_⟩
    rintro _ ⟨e, -, rfl, he⟩
    obtain ⟨P, hP⟩ := w905775 b
    obtain ⟨V, v1, v2⟩ := hK L Ω K t x ht hx F P b
    obtain ⟨i, u, hu, e1⟩ := he (V.comap (algebraMap F K)) fun a ha => by
      have := v1 a ha
      rwa [IsScalarTower.algebraMap_apply Ω F K] at this
    obtain ⟨u1, w780697⟩ := (v2 u).1 hu
    have w991243 := w194022 hC (s1 i i.2) P
    have u4 : b.1 (P.val (i * P.v901826 ^ w269440 Ω S P)) ≤ v807956 (fun s : S => (s : F)) P b.1 := by
      rw [(s2 P).1, zpow_neg, ← div_eq_mul_inv]
      exact Finset.le_sup (f := fun s : S => b.1 (P.val (s / P.v901826 ^ low (fun s : S => (s : F)) P)))
        (Finset.mem_univ i)
    rw [e1, pow_one, smul_mul_assoc, mul_assoc, P.v210575 hC e (by simpa using P.w058150 hC.w633397 u1 w991243),
      P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 u1 w991243, map_mul, map_mul] at hP
    have h0 := (hL.size _ (w673287 hS) P).v585129 b
    rw [(hL.cl S hS).2] at h0
    refine le_of_mul_le_mul_right ?_ h0
    rw [one_mul]
    exact hP.symm.trans_le (mul_le_mul_right ((mul_le_of_le_one_left' w780697).trans u4) _)
  have h2 : ∀ j, v580090 Ω y B (v510590 K (R j)) (v510590 K S) = -∑ P ∈ Z, v463997 fun b => w553964 (l (v510590 K (R j)) P b) := fun j => by
    have := (w105579 j c (fun z hz => c1 z (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩)) _ rfl).2.2
    rw [show w574403 Ω (fun s : S => (s : F)) = w269440 Ω S from rfl, w915672.2.2, v287062.w765930] at this
    simp only [w525959, h1, w094607, w745794 hA ht, zero_mul, add_zero, v818239, ← (hL.cl _ (hR j)).2,
      Finset.sum_neg_distrib] at this
    exact this
  refine ⟨_, Z, w915672, fun α => ?_⟩
  have h3 : ∀ P, (v463997 fun b => w553964 (l (v510590 K (∏ j, R j ^ α j)) P b)) =
      ∑ j, α j * v463997 fun b => w553964 (l (v510590 K (R j)) P b) := fun P => by
    have mul : ∀ T T' : Finset F, w534867 T → w534867 T' → (v463997 fun b => w553964 (l (v510590 K (T * T')) P b)) =
        (v463997 fun b => w553964 (l (v510590 K T) P b)) + v463997 fun b => w553964 (l (v510590 K T') P b) := fun T T' h h' => by
      have z := hL.size _ (w673287 h) P
      have z' := hL.size _ (w673287 h') P
      rw [(hL.add _ _ _ (w673287 h) (w673287 h') fun V _ => by rw [w633515 h h', w962835]).2,
        ← hm.w327158.add _ _ z.2 z'.2]
      exact congrArg _ (funext fun b => w309752 (z.v585129 b).ne' (z'.v585129 b).ne')
    have one : (v463997 fun b => w553964 (l (v510590 K (1 : Finset F)) P b)) = 0 := by simpa using mul 1 1 w605692 w605692
    have pow : ∀ T : Finset F, w534867 T → ∀ n : ℕ, (v463997 fun b => w553964 (l (v510590 K (T ^ n)) P b)) =
        n * v463997 fun b => w553964 (l (v510590 K T) P b) := fun T h n => by
      induction n with
      | zero => simpa using one
      | succ n ih => rw [pow_succ, mul _ _ (h.pow n) h, ih]; push_cast; ring
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simpa using one
    | insert j A hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, mul _ _ ((hR j).pow _) (w534867.v227210 _ fun i _ => (hR i).pow _),
        ih, pow _ (hR j)]
  simp only [h3]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, v580090, mono, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← mul_neg, ← h2, v580090, map_smul, LinearMap.smul_apply, Rat.smul_def, Rat.cast_natCast]
  ring

end w439130.w893729.w657597
