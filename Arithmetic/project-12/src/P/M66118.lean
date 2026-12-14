module
public import P.M28455

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w365714 (e H n : ℕ) : ℕ := w378798 e (e, H + 1, n)

def w602439 (e H n : ℕ) : ℕ := w199487 e (e, H + 1, n)

theorem w745474 : w385720 w365714 w602439 := by
  intro f hf H n hH F _ _ B hB
  have hQ : w367886 (f.map (Int.castRingHom ℚ)) f.natDegree (H + 1) :=
    ((w876849 f hH).mono le_rfl (Nat.le_succ H)).w671067 (Nat.le_add_left 1 H)
  have hk : w303577 (f.map (Int.castRingHom ℚ)) ≤ f.natDegree :=
    (w323470 hf).trans (natDegree_map_le)
  exact w719547 f.natDegree (f.natDegree, H + 1, n) _ hf hk hQ F B hB

theorem w096101 {D C : ℕ → ℕ → ℕ → ℕ} (h : w385720 D C) (f : ℤ[X])
    (hf : (f.map (Int.castRingHom ℚ)).Separable) : w734400 (f.map (Int.castRingHom ℚ)) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set H : ℕ := ∑ i ∈ f.support, (f.coeff i).natAbs
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    rw [Int.abs_eq_natAbs]
    by_cases hi : i ∈ f.support
    · exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hi
    · simp only [Polynomial.mem_support_iff, not_not] at hi
      simp [hi]
  refine ⟨1 / ((D f.natDegree H n : ℝ) + 1), by positivity, C f.natDegree H n, ?_⟩
  intro F _ _ B hB
  exact w800978 hn.le (h f hf H n hH F B hB)

end w387988
