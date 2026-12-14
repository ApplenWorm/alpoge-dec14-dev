module
public import P.M77135

@[expose] public section

noncomputable section
namespace w439130.V.w972680
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def w705601 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, w021680 c x dl * v f = w930919 c x Θ (el f)) →
      w021680 c x dl ^ N * aeval (w159130 c x Θ v) g = w930919 c x Θ a

theorem w439840 (n : ℤ) : w705601 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [w930919, Polynomial.eval₂_C]; simp [w021680]⟩

theorem w746926 (n : (γ ⊕ ι) ⊕ Option Φ) : w705601 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [w159130, w930919, w021680]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [w159130, w930919]⟩
  · exact ⟨1, el f, fun S _ c x Θ v w573381 => by simpa [w159130] using w573381 f⟩

theorem w759813 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : w705601 dl el g) (hh : w705601 dl el h) :
    w705601 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v w573381 => ?_⟩
  have h1 := ha S c x Θ v w573381
  have h2 := hb S c x Θ v w573381
  simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem w228091 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : w705601 dl el g) (hh : w705601 dl el h) :
    w705601 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v w573381 => ?_⟩
  have h1 := ha S c x Θ v w573381
  have h2 := hb S c x Θ v w573381
  simp only [w930919, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem w010183 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : w705601 dl el g :=
  MvPolynomial.induction_on g (w439840 dl el) (fun _ _ => w759813 dl el)
    (fun _ n hp => w228091 dl el hp (w746926 dl el n))

theorem w129216 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : w930919 c x Θ W = 0) :
    w930919 c x Θ (a %ₘ W) = w930919 c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem w163438 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, w021680 c x (r.coeff k) = 0) : w930919 c x Θ r = 0 := by
  have w428092 : r.map (w021680 c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [w930919, ← Polynomial.eval_map, w428092, Polynomial.eval_zero]

theorem w723419 : w123252 := by
  unfold w123252 w094771
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW w159613 w370961 w573381 hrel hunit hΘ hv' g hg
  rw [v064536, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := w010183 dl el g
  have hK := ha K c x ϑ v w573381
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : w930919 c x ϑ (a %ₘ W) = 0 := (w129216 c x ϑ a W w370961).trans hK.symm
  have w639332 := w159613 (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : w930919 c' x' Θ (a %ₘ W) = 0 := w163438 c' x' Θ _ fun k => hrel _ (w639332 k)
  rw [w129216 c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end w439130.V.w972680
