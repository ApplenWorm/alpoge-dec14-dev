import P.M94186
import P.M51105

namespace w439130.w893729.w771794

open NumberField MvPolynomial Module w439130.V.w618655

def v834915 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F),
  Fintype.card ι ≤ g → finrank ℚ F ≤ g → (∀ l, x l ≠ 0) → ∃ s ≤ G g, ∃ u : Fin s → ι → F,
    (∀ a p, v992012 g p → aeval x p = 0 → ∑ l, u a l * aeval x (pderiv l p) = 0) ∧
    (∀ n ≤ g, ∀ T : Fin n → ι, w536890 (G g) (x ∘ T) ∨ LinearIndependent F fun t a => u a (T t)) ∧
    (∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l') ∧
    (∀ (v : InfinitePlace F) a l, v (u a l / x l) ≤
      Real.exp ((∑ l, Height.logHeight₁ (x l) / finrank ℚ F) / (g + 1))) ∧ ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ,
      (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace F, w ((q : ℕ) : F) < 1 → ∀ l, ∃ c : F, w c ≤ 1 ∧
        (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

theorem w998951 (e n : ℕ) : {p : MvPolynomial (Fin n) ℤ | v992012 e p}.Finite := by
  classical
  have hS : {m : Fin n →₀ ℕ | m.degree ≤ e}.Finite := Finsupp.finite_of_degree_le e
  have : Finite {m : Fin n →₀ ℕ | m.degree ≤ e} := hS
  have key : ∀ p : MvPolynomial (Fin n) ℤ, v992012 e p → ∀ m : Fin n →₀ ℕ, ¬m.degree ≤ e → p.coeff m = 0 := by
    intro p hp m hm
    by_contra h
    exact hm ((le_totalDegree (mem_support_iff.2 h)).trans hp.1)
  refine Set.Finite.of_finite_image (f := fun p (m : {m : Fin n →₀ ℕ | m.degree ≤ e}) => p.coeff m.1)
    ((Set.Finite.pi' fun _ => Set.finite_Icc (-(2 ^ e : ℤ)) (2 ^ e)).subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩ m
    have h : (p.coeff m.1).natAbs ≤ 2 ^ e := by
      by_cases h0 : m.1 ∈ p.support
      · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) h0).trans hp.2
      · simp [notMem_support_iff.1 h0]
    have h' : |p.coeff m.1| ≤ 2 ^ e := by rw [← Int.natCast_natAbs]; exact_mod_cast h
    exact abs_le.1 h'
  · intro p hp p' hp' h
    ext m
    by_cases hm : m.degree ≤ e
    · exact congrFun h ⟨m, hm⟩
    · rw [key p hp m hm, key p' hp' m hm]

theorem w842760 {G : ℕ → ℕ} (h : v834915 G) : w723644 := by
  classical
  intro ι _ A d ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  set g := Fintype.card ι + d + k + A.sup fun p => p.totalDegree + ∑ a ∈ p.support, (p.coeff a).natAbs with hg
  refine ⟨fun n => (w998951 (G g) n).toFinset.erase 0, fun n => Finset.notMem_erase _ _, ?_⟩
  intro E _ _ x hd hx
  obtain ⟨s, -, u, h1, h2, h3, h4, h5⟩ := h g ι E x (by omega) (by omega) hx
  refine ⟨s, u, fun a p hp => h1 a p ?_, fun n hn T => (h2 n (by omega) T).imp_left ?_, h3, fun v a l => ?_, h5⟩
  · have := Finset.le_sup (f := fun p : MvPolynomial ι ℤ => p.totalDegree + ∑ a ∈ p.support, (p.coeff a).natAbs) hp
    have h2 : g < 2 ^ g := Nat.lt_two_pow_self
    exact ⟨by omega, by omega⟩
  · rintro ⟨p, h0, hb, hz⟩
    exact ⟨p, Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩, hz⟩
  · refine (h4 v a l).trans (Real.exp_le_exp.2 ?_)
    have hf : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast finrank_pos
    have hn : ∀ l, 0 ≤ Height.logHeight₁ (x l) := fun l => Height.zero_le_logHeight₁ _
    have hs : ∑ l, Height.logHeight₁ (x l) / finrank ℚ E ≤ ∑ l, Height.logHeight₁ (x l) :=
      Finset.sum_le_sum fun l _ => div_le_self (hn l) hf
    have hs0 : 0 ≤ ∑ l, Height.logHeight₁ (x l) := Finset.sum_nonneg fun l _ => hn l
    have w105152 : (k : ℝ) ≤ g := by exact_mod_cast (by omega : k ≤ g)
    have he : 1 / ((g : ℝ) + 1) ≤ ε := (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hk.le
    calc _ ≤ (∑ l, Height.logHeight₁ (x l)) / (g + 1) := by gcongr
      _ = 1 / ((g : ℝ) + 1) * ∑ l, Height.logHeight₁ (x l) := by ring
      _ ≤ _ := by gcongr

end w439130.w893729.w771794
