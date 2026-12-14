module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M92537
public import P.M88772
public import P.M60505
public import P.M35387
public import P.M13805
public import P.M25879
public import P.M66013

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928.w300622

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w761928.w297494

theorem w482675 (w : w883580.w178017) {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ]
    [DecidableEq σ] (e : w561867 Pl w776805 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ)
    {w716763 T : ℝ} (w513829 : 2 ≤ w716763) (hT : 100 ≤ T) (w328243 : w152899 e N (|u| * w716763) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : w131897 → Box Q) (Z : w131897 → Box N) (h : w369767 (v908891 B' Z)) :
    ∃ B : w131897 → Box Q, w369767 (v908891 B fun o => e.w381272 u (Z o)) ∧
      (∀ o, e.w381272 u (w961946 (B' o) (Z o)) = w961946 (B o) (e.w381272 u (Z o))) ∧
      dist (w851296 w.A.tow058570 B') (w851296 w.A.tow058570 B) ≤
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
      nlinarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have w068227 : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have w795835 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have w595136 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have : (N α : ℝ) ≤ Q α := by nlinarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have w247376 : ∀ π, ¬ e.w907039 (e.lo π) := by
    rintro π ⟨π', h'⟩
    simp [w561867.up, w561867.lo] at h'
  have hinv : ∀ (b b' : Box Q) (z z' : Box N), w175179 e u b z = w175179 e u b' z' →
      (∀ π, w861512 e u z π = w861512 e u z' π) → (∀ π, w810592 e b z π = w810592 e b' z' π) → b = b' := by
    intro b b' z z' hm hw hc
    have hlo : ∀ π, b (e.lo π) = b' (e.lo π) := by
      intro π
      have := congrFun hm (e.lo π)
      rwa [w252639 e u b z _ (w247376 π), w252639 e u b' z' _ (w247376 π)] at this
    funext α
    by_cases hα : e.w907039 α
    · obtain ⟨π, rfl⟩ := hα
      have := congrFun hm (e.up π)
      rw [w645462 e u b z π (hu π) (w068227 _), w645462 e u b' z' π (hu π) (w068227 _), hw π, hc π, hlo π] at this
      linear_combination this
    · have := congrFun hm α
      rwa [w252639 e u b z _ hα, w252639 e u b' z' _ hα] at this
  have w319936 : ∀ (b : Box Q) (z z' : Box N), (∀ π, w861512 e u z π = w861512 e u z' π) →
      (∀ π, w810592 e b z π = w810592 e b z' π) → w175179 e u b z = w175179 e u b z' := by
    intro b z z' hw hc
    funext α
    by_cases hα : e.w907039 α
    · obtain ⟨π, rfl⟩ := hα
      rw [w645462 e u b z π (hu π) (w068227 _), w645462 e u b z' π (hu π) (w068227 _), hw π, hc π]
    · rw [w252639 e u b z _ hα, w252639 e u b z' _ hα]
  let f : Box N → Box Q ≃ Box Q := fun z =>
    ((Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α)))).trans (e.w381272 u)).trans
      (Equiv.subRight (fun α => (((e.w381272 u z α).val : ℕ) : ZMod (Q α))))
  have hf : ∀ b z, f z b = w175179 e u b z := fun b z => rfl
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (e.w381272 u) f).trans (Equiv.prodComm _ _))
  refine ⟨fun o => w175179 e u (B' o) (Z o), ?_, ?_, ?_⟩
  · have := h.comp (w546029 Φ)
    convert this using 1
    funext o
    simp [Φ, hf]
  · intro o
    funext α
    simp only [w961946, w175179, sub_add_cancel]
  have w216594 : Loc B' := hloc Prod.fst
  have w279848 : Loc (fun o => w175179 e u (B' o) (Z o)) := hloc fun p => w175179 e u p.1 p.2
  have w778106 : Loc (fun o (π : Pl) => (w861512 e u (Z o) π, w810592 e (B' o) (Z o) π)) :=
    hloc fun p π => (w861512 e u p.2 π, w810592 e p.1 p.2 π)
  have h1 : H (v908891 B' fun o => w175179 e u (B' o) (Z o)) - H (fun o => w175179 e u (B' o) (Z o)) ≤
      H (fun o (π : Pl) => (w861512 e u (Z o) π, w810592 e (B' o) (Z o) π)) := by
    have hm := w899499 (hloc fun p => (w175179 e u p.1 p.2, fun π => (w861512 e u p.2 π, w810592 e p.1 p.2 π)))
      (Z' := v908891 B' fun o => w175179 e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [v908891, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hinv _ _ _ _ hb (fun π => congrArg Prod.fst (congrFun hl π))
          (fun π => congrArg Prod.snd (congrFun hl π)), hb⟩)
    have hp := w011795 w279848 w778106
    simp only [v908891] at hm hp ⊢
    linarith
  have h2 : H (v908891 B' fun o => w175179 e u (B' o) (Z o)) - H B' ≤
      H (fun o (π : Pl) => (w861512 e u (Z o) π, w810592 e (B' o) (Z o) π)) := by
    have hm := w899499 (hloc fun p => (p.1, fun π => (w861512 e u p.2 π, w810592 e p.1 p.2 π)))
      (Z' := v908891 B' fun o => w175179 e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [v908891, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hb, ?_⟩
        have hw : ∀ π, w861512 e u (Z x) π = w861512 e u (Z y) π := fun π => congrArg Prod.fst (congrFun hl π)
        have hc : ∀ π, w810592 e (B' y) (Z x) π = w810592 e (B' y) (Z y) π := fun π => by
          have := congrArg Prod.snd (congrFun hl π)
          simp only at this
          rw [hb] at this
          exact this
        rw [hb]
        exact w319936 _ _ _ hw hc)
    have hp := w011795 w216594 w778106
    simp only [v908891] at hm hp ⊢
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
  have hd := w626059 (W := w.A.tow058570) w216594 w279848
  have hs1 := Real.sqrt_le_sqrt h1
  have w344415 := Real.sqrt_le_sqrt h2
  linarith

end w920300.v307400.w761928.w300622
