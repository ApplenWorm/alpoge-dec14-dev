import P.M80016

section

noncomputable section

namespace w403962.w972680

open _root_.MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

private def w705601 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S)
    (x : ι → S) (Θ : S) (v : Φ → S), (∀ f, w002467 c x dl * v f = w678977 c x Θ
        (el f)) →
      w002467 c x dl ^ N * aeval (w159130 c x Θ v) g = w678977 c x Θ a

private theorem w439840 (n : ℤ) : w705601 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun _ _ _ _ _ _ _ => by
    rw [w678977, Polynomial.eval₂_C]; simp [w002467]⟩

private theorem w746926 (n : (γ ⊕ ι) ⊕ Option Φ) : w705601 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m),
      fun _ _ _ _ _ _ _ => by simp [w159130, w678977, w002467]⟩
  · exact ⟨0, Polynomial.X, fun _ _ _ _ _ _ _ => by simp [w159130, w678977]⟩
  · exact ⟨1, el f, fun _ _ _ _ _ _ w573381 => by simpa [w159130] using w573381 f⟩

private theorem w759813 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : w705601 dl el g)
    (hh : w705601 dl el h) : w705601 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v w573381 => ?_⟩
  have h1 := ha S c x Θ v w573381
  have h2 := hb S c x Θ v w573381
  simp only [w678977, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, map_pow, map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem w228091 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : w705601 dl el g)
    (hh : w705601 dl el h) : w705601 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v w573381 => ?_⟩
  have h1 := ha S c x Θ v w573381
  have h2 := hb S c x Θ v w573381
  simp only [w678977, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem w010183 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : w705601 dl el g :=
  g.induction_on (w439840 dl el) (fun _ _ => w759813 dl el)
    fun _ n hp => w228091 dl el hp (w746926 dl el n)

private theorem w129216 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : w678977 c x Θ W = 0) :
    w678977 c x Θ (a %ₘ W) = w678977 c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [w678977, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

private theorem w163438 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, w002467 c x (r.coeff k) = 0) :
    w678977 c x Θ r = 0 := by
  have w428092 : r.map (w002467 c x) = 0 := Polynomial.ext fun k => by simp [hr k]
  rw [w678977, ← Polynomial.eval_map, w428092, Polynomial.eval_zero]

theorem w723419 : w123252 := by
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW w159613 w370961 w573381 hrel hunit hΘ hv' g hg
  rw [v064536, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := w010183 dl el g
  have hK := ha K c x ϑ v w573381
  rw [hg, mul_zero, ← w129216 c x ϑ a W w370961] at hK
  have w639332 := w159613 (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hK.symm
  have hr := w163438 c' x' Θ _ fun k => hrel _ (w639332 k)
  rw [w129216 c' x' Θ a W hΘ, ← ha S c' x' Θ v' hv'] at hr
  exact (hunit.pow N).mul_right_eq_zero.mp hr

end w403962.w972680
