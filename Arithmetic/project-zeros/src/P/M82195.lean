module
public import P.M88772
public import P.M25879
public import P.M35387
public import P.M13805
public import P.M66013
public import P.M60505
public import P.M92537
public import P.M68071
public import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w234407

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w761928.w297494

theorem w725621 {K : Type} [Field K] (W : w058570 K) {Pl w776805 σ : Type} [Fintype Pl]
    [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] (u : ℤ) {w716763 T : ℝ} (w513829 : 2 ≤ w716763) (hT : 100 ≤ T) (w328243 : w152899 e N (|u| * w716763) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : w131897 → Box Q) (Z : w131897 → Box N) (h : w369767 (v908891 B' Z)) :
    dist (w851296 W (v908891 (w938815 e u Z) (w938815 e u B')))
      (w851296 W (v908891 (w938815 e u fun o => w961946 (B' o) (Z o)) (w938815 e u Z))) ≤
        √(Fintype.card σ) * (4 * √(10 * Real.log w716763 / w716763) + 4 / T) := by
  classical
  have hu : ∀ π, |u| * (N (e.lo π) : ℤ) ≤ N (e.up π) := by
    intro π
    have h1 := w328243 π
    have w595136 : (0 : ℝ) ≤ N (e.lo π) := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ |(u : ℝ)| := abs_nonneg _
    have hk : |(u : ℝ)| * N (e.lo π) * 1 ≤ |(u : ℝ)| * N (e.lo π) * w716763 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha w595136)
    have h2 : |(u : ℝ)| * (N (e.lo π) : ℝ) ≤ N (e.up π) := by
      push_cast at h1
      linarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have w068227 : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have w795835 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have w595136 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have h2 : (N α : ℝ) * 1 ≤ N α * T ^ 8 := mul_le_mul_of_nonneg_left w795835 w595136
    have : (N α : ℝ) ≤ Q α := by linarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have key : ∀ (b : Box Q) (z : Box N) (π : Pl), e.w381272 u (w961946 b z) (e.up π) =
      e.w381272 u b (e.up π) +
        (((if w861512 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((if w810592 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((e.w381272 u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    have h1 : e.w381272 u (w961946 b z) (e.up π) = w175179 e u b z (e.up π) +
        (((e.w381272 u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
      simp only [w175179, sub_add_cancel]
    rw [h1, w645462 e u b z π (hu π) (w068227 _), e.w449472 u b π]
  have w415429 : ∀ (b : Box Q) (z : Box N) (π : Pl), e.w381272 u b (e.up π) =
      e.w381272 u (w961946 b z) (e.up π) -
        (((if w861512 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((if w810592 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((e.w381272 u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    rw [key b z π]
    ring
  have w051356 : Loc (v908891 (w938815 e u Z) (w938815 e u B')) :=
    hloc fun p => ((fun π => e.w381272 u p.2 (e.up π)), fun π => e.w381272 u p.1 (e.up π))
  have w769967 : Loc (v908891 (w938815 e u fun o => w961946 (B' o) (Z o)) (w938815 e u Z)) :=
    hloc fun p => ((fun π => e.w381272 u (w961946 p.1 p.2) (e.up π)), fun π => e.w381272 u p.2 (e.up π))
  have w778106 : Loc (fun o (π : Pl) => (w861512 e u (Z o) π, w810592 e (B' o) (Z o) π)) :=
    hloc fun p π => (w861512 e u p.2 π, w810592 e p.1 p.2 π)
  have h1 : H (v908891 (v908891 (w938815 e u Z) (w938815 e u B')) (v908891 (w938815 e u fun o => w961946 (B' o) (Z o))
      (w938815 e u Z))) - H (v908891 (w938815 e u Z) (w938815 e u B')) ≤
      H (fun o (π : Pl) => (w861512 e u (Z o) π, w810592 e (B' o) (Z o) π)) := by
    have hm := w899499 (hloc fun p => (((fun π => e.w381272 u p.2 (e.up π)), fun π => e.w381272 u p.1 (e.up π)),
        fun π => (w861512 e u p.2 π, w810592 e p.1 p.2 π)))
      (Z' := v908891 (v908891 (w938815 e u Z) (w938815 e u B')) (v908891 (w938815 e u fun o => w961946 (B' o) (Z o))
        (w938815 e u Z))) (by
        intro x y hxy
        simp only [v908891, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨hs, ht⟩, hl⟩ := hxy
        refine ⟨⟨hs, ht⟩, ?_, hs⟩
        funext π
        have hw : w861512 e u (Z x) π = w861512 e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : w810592 e (B' x) (Z x) π = w810592 e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.w381272 u (Z x) (e.up π) = e.w381272 u (Z y) (e.up π) := congrFun hs π
        have ht' : e.w381272 u (B' x) (e.up π) = e.w381272 u (B' y) (e.up π) := congrFun ht π
        simp only [w938815]
        rw [key, key, hw, hc, hs', ht'])
    have hp := w011795 w051356 w778106
    have hm' : H (v908891 (v908891 (w938815 e u Z) (w938815 e u B')) (v908891 (w938815 e u fun o => w961946 (B' o) (Z o)) (w938815 e u Z))) ≤
        H (v908891 (v908891 (w938815 e u Z) (w938815 e u B')) (fun o (π : Pl) => (w861512 e u (Z o) π, w810592 e (B' o) (Z o) π))) := hm
    linarith
  have h2 : H (v908891 (v908891 (w938815 e u Z) (w938815 e u B')) (v908891 (w938815 e u fun o => w961946 (B' o) (Z o))
      (w938815 e u Z))) - H (v908891 (w938815 e u fun o => w961946 (B' o) (Z o)) (w938815 e u Z)) ≤
      H (fun o (π : Pl) => (w861512 e u (Z o) π, w810592 e (B' o) (Z o) π)) := by
    have hm := w899499 (hloc fun p => (((fun π => e.w381272 u (w961946 p.1 p.2) (e.up π)),
        fun π => e.w381272 u p.2 (e.up π)), fun π => (w861512 e u p.2 π, w810592 e p.1 p.2 π)))
      (Z' := v908891 (v908891 (w938815 e u Z) (w938815 e u B')) (v908891 (w938815 e u fun o => w961946 (B' o) (Z o))
        (w938815 e u Z))) (by
        intro x y hxy
        simp only [v908891, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨ha, hs⟩, hl⟩ := hxy
        refine ⟨⟨hs, ?_⟩, ha, hs⟩
        funext π
        have hw : w861512 e u (Z x) π = w861512 e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : w810592 e (B' x) (Z x) π = w810592 e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.w381272 u (Z x) (e.up π) = e.w381272 u (Z y) (e.up π) := congrFun hs π
        have ha' : e.w381272 u (w961946 (B' x) (Z x)) (e.up π) = e.w381272 u (w961946 (B' y) (Z y)) (e.up π) :=
          congrFun ha π
        simp only [w938815]
        rw [w415429 (B' x) (Z x), w415429 (B' y) (Z y), hw, hc, hs', ha'])
    have hp := w011795 w769967 w778106
    have hm' : H (v908891 (v908891 (w938815 e u Z) (w938815 e u B')) (v908891 (w938815 e u fun o => w961946 (B' o) (Z o)) (w938815 e u Z))) ≤
        H (v908891 (v908891 (w938815 e u fun o => w961946 (B' o) (Z o)) (w938815 e u Z)) (fun o (π : Pl) => (w861512 e u (Z o) π, w810592 e (B' o) (Z o) π))) := hm
    linarith
  have w632629 : (0 : ℝ) < w716763 := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w943276 : 1 / w716763 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) w513829
  have hpT : (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have w376869 : (2 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    rw [one_div]
    exact inv_anti₀ (by norm_num) w376869
  have w829438 : ∀ π : Pl, H (fun o => (w861512 e u (Z o) π, w810592 e (B' o) (Z o) π)) ≤
      (1 / w716763) * Real.log (1 / (1 / w716763)) + 2 * (1 / w716763) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) := by
    intro π
    have hw := w818912 (hloc fun p => w861512 e u p.2 π) (w657795 e u h.snd w632629 w328243 π) w943276
    have hc := w818912 (hloc fun p => w810592 e p.1 p.2 π) (w995400 e h w404670 hQ π) hpT
    have hp := w011795 (hloc fun p => w861512 e u p.2 π) (hloc fun p => w810592 e p.1 p.2 π)
    simp only [v908891] at hp
    linarith
  have hΛ := w899047 (fun (π : Pl) o => (w861512 e u (Z o) π, w810592 e (B' o) (Z o) π))
    (fun π => hloc fun p => (w861512 e u p.2 π, w810592 e p.1 p.2 π))
  have hsum := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => w829438 π
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have w551916 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) fun a b hab => by
      simpa [w561867.up] using hab
  have hnum := w614048 w513829 hT (Nat.cast_nonneg _) w551916 (hΛ.trans hsum)
  have hd := w626059 (W := W) w051356 w769967
  have hs1 := Real.sqrt_le_sqrt h1
  have w344415 := Real.sqrt_le_sqrt h2
  linarith

end w920300.v307400.w234407
