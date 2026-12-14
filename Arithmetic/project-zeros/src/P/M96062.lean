module
public import P.M10891

@[expose] public section

noncomputable section
open scoped ENNReal
namespace w883580.Field.w507421
open w357961
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem w464754 {K : Type} [CommRing K] {N : w322504.{0} K} {ρ : Type} [Fintype ρ] {A C : N.Sub ρ}
    (h : A ≤ C) (hl : w322504.w553964 A = w322504.w553964 C) : A = C := by
  rcases h.lt_or_eq with hlt | heq
  · exact absurd hl (w322504.w367611 hlt).ne
  · exact heq

theorem w362072 : Z.red (⊤ : M.Sub κ) = ⊤ := by
  apply w464754 le_top
  rw [Z.w884336, w322504.w038050, w322504.w038050, B.w136977, Z.w955167]

theorem w350110 : Z.red (⊥ : M.Sub κ) = ⊥ := by
  symm
  apply w464754 bot_le
  rw [Z.w884336, w322504.w629957, w322504.w629957]

theorem w675803 (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.v663963 (toF t)) ≤ (Z.red S).v663963 (t.map ι) := by
  rw [← v747052.Sub.w122697]
  exact (Z.w738573 t _).trans (Z.red.monotone (v747052.Sub.w122697.2 le_rfl))

theorem w445812 {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (w904492.w264436 U) = w904492.w264436 fun j => Z.red (U j) := by
  classical
  have hle : Z.red (w904492.w264436 U) ≤ w904492.w264436 fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let e : Matrix Unit J O := fun _ i => if i = j then 1 else 0
    have hF : (fun (_ : Unit) (i : J) => if i = j then (1 : 𝔽) else 0) = toF e := by
      funext a i
      show (if i = j then (1 : 𝔽) else 0) = algebraMap O 𝔽 (if i = j then 1 else 0)
      split_ifs <;> simp
    have hK : (fun (_ : Unit) (i : J) => if i = j then (1 : w637941 P) else 0) = e.map ι := by
      funext a i
      show (if i = j then (1 : w637941 P) else 0) = ι (if i = j then 1 else 0)
      split_ifs <;> simp
    have h1 : w904492.w264436 U ≤ (U j).v663963 (toF e) := by
      rw [← hF]
      exact iInf_le (fun j' => (U j').v663963 fun (_ : Unit) (i : J) => if i = j' then (1 : 𝔽) else 0) j
    rw [hK]
    exact (Z.red.monotone h1).trans (w675803 Z e (U j))
  apply w464754 hle
  rw [Z.w884336, w904492.w918782, w904492.w918782]
  exact Finset.sum_congr rfl fun j _ => (Z.w884336 (U j)).symm

end w883580.Field.w507421
