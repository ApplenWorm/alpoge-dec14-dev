import P.M87277

namespace w439130.w902588.Height

open scoped Classical

theorem w079799 : w720307 := by
  intro hA w955620 w188591 w948087 w269173 w965514 w935674 L Ω F _ _ _ _ _ _ t hb hg C ε hε
  obtain ⟨hka, hpos⟩ := w935674 L Ω F t hb hg C
  set c : ℕ := max 2 ⌈(1 + |C.la|) / ε⌉₊
  have w009678 : (2 : ℕ) ≤ c := le_max_left _ _
  have w674239 : 1 + |C.la| ≤ ε * c := by
    have h1 : (1 + |C.la|) / ε ≤ (c : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨s, hs, hs0, w968821⟩ := w965514 L Ω F t hb hg C (c : ℤ) (by exact_mod_cast w009678)
  have hvs : -w525959 (C.ν c) s ≤ ε * c := by
    have hg1 : (1 : ℝ) ≤ ((w236986 Ω F : ℝ) - 1) := by
      have : (2 : ℝ) ≤ w236986 Ω F := by exact_mod_cast hg
      linarith
    have hc1 : (3 : ℝ) ≤ 2 * (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ c := by exact_mod_cast w009678
      linarith
    have hD : (1 : ℝ) ≤ (2 * (c : ℝ) - 1) * ((w236986 Ω F : ℝ) - 1) := by nlinarith
    have hk : 0 ≤ (c : ℝ) * ((c : ℝ) - 1) / 2 * C.w488808 := by
      have : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
      positivity
    push_cast at w968821
    have hla : -|C.la| ≤ C.la := neg_abs_le _
    nlinarith [abs_nonneg C.la]
  obtain ⟨E, hE, -, hmul⟩ := w269173 L Ω F t hb hg C c (by exact_mod_cast w009678) s hs hs0
  obtain ⟨cF, n₀, w431676⟩ := w948087 L Ω F t hb hg C 0 (fun x h hh => hpos x h hh) E hE
  have w057948 : ∀ n ≥ (2 : ℤ), w092911 (C.ν n) (C.X.R n 0) := fun n hn => (w955620 L Ω F t hb hg C n hn).1
  have mono : ∀ n ≥ (2 : ℤ), ∀ a a', a ≤ a' → w961709 (C.ν n) (C.X.R n 0) a → w961709 (C.ν n) (C.X.R n 0) a' :=
    fun n hn a a' h => (w188591 L Ω t hb F (C.ν n) (C.X.R n 0) a (w057948 n hn)).2.1 a' h
  have ex : ∀ m : ℕ, ∃ a, w961709 (C.ν (2 + m)) (C.X.R (2 + m) 0) a := fun m =>
    (hA.degree L Ω t hb F F F).bounded _ _ (w057948 _ (by omega))
  choose a ha using ex
  set K : ℕ := (max 2 n₀ + c - 2).toNat
  set B : ℝ := ∑ m ∈ Finset.range K, |a m - ε * (2 + m)|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B + |cF| + |w525959 (C.ν c) s|, ?_⟩
  have key : ∀ m : ℕ, w961709 (C.ν (2 + m)) (C.X.R (2 + m) 0)
      (ε * ((2 + m : ℤ) : ℝ) + (B + |cF| + |w525959 (C.ν c) s|)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    by_cases hm : m < K
    · refine mono _ (by omega) _ _ ?_ (ha m)
      have h1 : a m - ε * (2 + m) ≤ B :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |a m - ε * (2 + m)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hm))
      push_cast
      linarith [abs_nonneg cF, abs_nonneg (w525959 (C.ν c) s)]
    · have w171211 : c ≤ m := by omega
      have hn₀ : n₀ ≤ 2 + (m :    ℤ) := by omega
      have h1 := ih (m - c) (by   omega)
      have h2 := (hmul (2 + ((m   - c : ℕ) : ℤ)) (by omega)).2 _ h1
      have heq : (c : ℤ) + (2     + ((m - c : ℕ) : ℤ)) = 2 + m := by omega
      rw [heq] at h2
      have w688553 : ((2 + ((m -  c : ℕ) : ℤ) : ℤ) : ℝ) + c = ((2 + m : ℤ) : ℝ) := by
        exact_mod_cast (show (2   + ((m - c : ℕ) : ℤ)) + c = 2 + m by omega)
      have hnn : (0 : ℝ) ≤ ((2    + ((m - c : ℕ) : ℤ) : ℤ) : ℝ) := by positivity
      have h3 := (w431676 _ hn₀).2 le_rfl _ ?_ h2
      · refine mono _ (by omega)  _ _ ?_ h3
        rw [← w688553]
        nlinarith
      · have := le_abs_self cF
        have := le_abs_self (w525959 (C.ν c) s)
        nlinarith
  intro n hn
  have h := key (n - 2).toNat
  rwa [show (2 : ℤ) + ((n - 2).toNat : ℤ) = n by omega] at h

end w439130.w902588.Height
