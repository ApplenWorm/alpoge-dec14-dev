import P.M88036

namespace w595962

open w242173.K MvPolynomial

variable {ν ρ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq ρ] {Ω : Matrix ν ν ℂ} {N : ℕ}

theorem w982579 (h : w421579 Ω) (hN : Even N) {H : MvPolynomial (ρ × w529675 ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (a : ρ → V ν) (i : ρ) :
    w884518 N Ω (d i) fun t => eval (fun v => v779970 N Ω (Function.update a i t v.1) v.2) H := by
  refine w884518.eval (w := fun v => (Pi.single v.1 1 : ρ → ℕ) i) (fun v => ?_) fun e he => ?_
  · by_cases w573381 : v.1 = i
    · simpa [w573381] using w727009 h hN v.2
    · simpa [w573381, Ne.symm w573381] using w884518.const _
  · simp [← hH he, Finsupp.weight_apply, Finsupp.sum]

omit [Fintype ν] [DecidableEq ν] in
theorem w635087 {H : MvPolynomial (ρ × w529675 ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (H₀ : H ≠ 0) (i : ρ) : d i ≤ H.totalDegree := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero H₀
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 he))
  simp only [← hH he, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem w111656 : w278816 := by
  intro g N M k r Ω S h hN M₀ hM hk hS
  choose! d hd using fun H m => (hS H m).1
  have key : ∀ s : Finset (Fin r), ∃ l : Fin r → _, ∀ H ∈ S, ∃ a : Fin r → V (Fin g),
      (∀ i ∈ s, a i = v422919 M (l i)) ∧ eval (fun v => v779970 N Ω (a v.1) v.2) H ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun H m => (hS H m).2.imp fun a ha => ⟨by simp, ha⟩⟩
    | insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      choose! a ha ha' using hl
      have sec := fun H m => w982579 h hN (hd H m) (a H) i
      obtain ⟨t, ht⟩ := (w884518.v227210 S sec).w553762 h hN M₀ hM
        ((Finset.sum_le_sum fun H m => w635087 (hd H m)
          (fun e => ha' H m (by rw [e, map_zero])) i).trans hk)
        (w884518.v364800 h S sec fun H m => Function.ne_iff.2 ⟨a H i, by simpa using ha' H m⟩)
      rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at ht
      refine ⟨Function.update l i t, fun H m => ⟨_, fun j hj => ?_, ht H m⟩⟩
      by_cases e : j = i
      · simp [e]
      · simp [e, ha H m j (Finset.mem_of_mem_insert_of_ne hj e)]
  obtain ⟨l, hl⟩ := key Finset.univ
  refine ⟨l, fun H m => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hl H m
  simpa only [ha _ (Finset.mem_univ _)] using ha'

end w595962
