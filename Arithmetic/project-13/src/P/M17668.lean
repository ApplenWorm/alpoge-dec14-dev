import P.M47699

section

noncomputable section
namespace w439130.V.w972680
open MvPolynomial
open w439130.w966260.Core (v827334)

def v064536 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def w159130 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def v896987 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → w930919 c x ϑ a = 0 → ∀ k, w021680 c x (a.coeff k) = 0

def w556898 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
      ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    w094771 (v064536 c) c' → ∀ f, w021680 c x f = 0 → w021680 c' x' f = 0

def w123252 : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S]
    (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
  (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → v896987 c x ϑ W →
  w930919 c x ϑ W = 0 → (∀ f, w021680 c x dl * v f = w930919 c x ϑ (el f)) →
  (∀ f, w021680 c x f = 0 → w021680 c' x' f = 0) → IsUnit (w021680 c' x' dl) → w930919 c' x' Θ W = 0 →
  (∀ f, w021680 c' x' dl * v' f = w930919 c' x' Θ (el f)) →
    w094771 (v064536 (w159130 c x ϑ v)) (w159130 c' x' Θ v')

end w439130.V.w972680

end

end

section

noncomputable section
namespace w439130.V.w972680
open MvPolynomial

theorem w252738 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def w029517 (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι
    (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem w242304 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 c x f = (w029517 γ ι f).eval₂
        (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : w021680 c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (w029517 γ ι).toRingHom := by
    apply w252738
    intro i
    cases i <;> simp [w021680, w029517]
  exact RingHom.congr_fun h f

theorem w864393 : w556898 := by
  unfold w556898
  intro K _ _ κ γ ι c x hc hx S _ c' x' w577065 f hf
  set F := w029517 γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom =
      (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply w252738
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← w242304]
    exact hf
  have w428092 : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) w428092
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [w242304, eval₂_eq_eval_map, ← hF]
  have w579418 : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using w577065 _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [w579418, map_zero]

end w439130.V.w972680

end

end

section

noncomputable section
namespace w439130.V.w972680
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def w705601 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, w021680 c x dl * v f = w930919 c x Θ (el f)) →
      w021680 c x dl ^ N * aeval (w159130 c x Θ v) g = w930919 c x Θ a

theorem w439840 (n : ℤ) : w705601 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [w930919, Polynomial.eval₂_C]; simp [w021680]⟩

theorem w746926 (n : (γ ⊕ ι) ⊕ Option Φ) : w705601 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [w159130, w930919, w021680]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [w159130, w930919]⟩
  · exact ⟨1, el f, fun S _ c x Θ v w573381 => by simpa [w159130] using w573381 f⟩

theorem w759813 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : w705601 dl el g)
    (hh : w705601 dl el h) :
    w705601 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v w573381 => ?_⟩
  have h1 := ha S c x Θ v w573381
  have h2 := hb S c x Θ v w573381
  simp only [w930919, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem w228091 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : w705601 dl el g)
    (hh : w705601 dl el h) :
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
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, w021680 c x (r.coeff k) = 0) :
        w930919 c x Θ r = 0 := by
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

end

end
