module
public import P.M94808
public import P.M08898
public import P.M59085
public import P.M90789
public import P.M91008
public import P.M14974
public import P.M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w442165

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.v307400 w920300.w502244 w883580.w642899

variable {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ]

open Classical in
theorem w871785 (w : w883580.w178017) (e : w561867 Pl w776805 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, w849085 n (st α)) (w829438 : w535324 e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (w134757 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o α => E α o)
    {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (w733617 : (σ' : ℝ) ≤ lo)
    (w804753 : Fin k → (w.A.res P).M.F) {t δ₁ w237649 : ℝ} (ht : 0 ≤ t)
    (hxr : ∀ v, ∃ w012213 : (w.core P).W'.M.F, w406324 w012213 ∧
      dist (w804753 v) ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => w255659 (w.sys P w134757) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w012213)) ≤ t)
    (hnx : ∀ v, w225675 (w804753 v) ≤ w237649) (s : ℤ) (yr : (w.A.res P).M.F)
    (hyr : dist yr ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => w255659 (w.sys P w134757) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ t)
    (w283547 : Fin k → (w.A.res P).M.F) (hzr : ∀ v, dist (w283547 v) (σ' • w804753 v) ≤ δ₁)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hsize : 8 * √(n : ℝ) * (k * (σ' * (w237649 + t))) ≤ (P : ℕ)) :
    ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F, (∀ v, z (w332670 P ν v) = w283547 v) →
      k * σ' * w249205 n st - w216725 e n st - 2 * Fintype.card Pl -
          (k * (δ₁ + σ' * t) * w225675 yr + t * (k * (σ' * (w237649 + t)))) ≤
        w530770 (w926984 (P : ℕ) (Finset.univ.image (w332670 P ν)) z ((s : w637941 P) : OnePoint (w637941 P))) yr := by
  intro z hz
  choose w012213 w152904 hd using hxr
  set w809348 : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x => w381257 Finset.univ (Sum.elim
    (fun π => w372404 (w.sys P w134757) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) x)
    (fun i => w255659 (w.sys P w134757) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) with hBt
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hC
  let zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x =>
    if h : ∃ v, (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = x then σ' • (w809348 x ⊞₂ w012213 h.choose) else 0
  have w100591 : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
      σ' • (w809348 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ w012213 v) := by
    intro v
    have h : ∃ v', (((ν v' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨v, rfl⟩
    have w573381 : h.choose = v := hinj (OnePoint.coe_injective h.choose_spec)
    simp only [zc, dif_pos h, w573381]
  have w072843 : ∀ α, w369767 (E α) := fun α =>
    hE.comp (w904530 (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have w713276 : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have w343041 : ∀ π, w369767 (v908891 (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (w904530 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(w713276 π).symm]
  have w379563 : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => w255659 (w.sys P w134757) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ σ' • w012213 v := by
    intro v
    rw [w100591 v, w903466.w658576, hBt, w357961.w080701.w024786]
    congr 2
    funext j
    rcases j with π | i
    · exact (w883580.Cone.w569116.w487934 (w.sys P w134757) (hst _) (hst _) σ' (w343041 π) _).symm
    · exact (w524991 (w.sys P w134757) (hst _) σ' (w072843 _)).symm
  have hIP : ∀ v, w406324 (σ' • w012213 v) := by
    intro v
    obtain ⟨I, hI⟩ := w152904 v
    exact ⟨I, w849039.w979112 hI σ'⟩
  have w925635 : ∀ v, w225675 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ σ' * (w237649 + t) := by
    intro v
    rw [w100591 v, w903466.w889675]
    have h1 := v887503.w572884 ((w.core P).v133105
      (w809348 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ w012213 v)) (w804753 v)
    rw [((w.core P).w870966 (w809348 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ w012213 v)
      (w809348 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ w012213 v)).2, dist_comm] at h1
    have h2 : w225675 (w809348 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ w012213 v) ≤ w237649 + t := by
      have := hd v
      linarith [hnx v]
    exact mul_le_mul_of_nonneg_left h2 σ'.2
  have hsum : ∑ x ∈ C, w225675 (zc x) ≤ k * (σ' * (w237649 + t)) := by
    rw [hC, Finset.sum_image (fun a _ b _ h => hinj (OnePoint.coe_injective h))]
    calc ∑ v, w225675 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        ≤ ∑ _v : Fin k, (σ' : ℝ) * (w237649 + t) := Finset.sum_le_sum fun v _ => w925635 v
      _ = k * (σ' * (w237649 + t)) := by simp
  have w136683 : 8 * √(n : ℝ) * w225675 (v812354 (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_left ((w931272 C zc _).trans hsum) (by positivity)
  have key := w024820 w e st n hst w829438 hle hsupp hlo hlh hhi hs1 P w134757 hLp E hE ν hinj σ' w733617 zc
    (fun v => ⟨σ' • w012213 v, hIP v, w379563 v⟩) s hp w136683
  set δ : ℝ := max (δ₁ + σ' * t) 0 with w930953
  have w522544 : 0 ≤ δ := le_max_right _ _
  have w775185 : ∀ v, dist (z (w332670 P ν v)) ((w.core P).v133105 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ := by
    intro v
    rw [hz v, w100591 v, Core.w460046]
    refine le_trans ?_ (le_max_left _ _)
    calc dist (w283547 v) (σ' • (w.core P).v133105 (w809348 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ w012213 v))
        ≤ dist (w283547 v) (σ' • w804753 v) + dist (σ' • w804753 v)
            (σ' • (w.core P).v133105 (w809348 (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ w012213 v)) :=
          dist_triangle _ _ _
      _ ≤ δ₁ + σ' * t := by
          rw [w903466.v039638]
          exact add_le_add (hzr v) (mul_le_mul_of_nonneg_left (hd v) σ'.2)
  have w137697 := w426970 w P ν s zc _ key z w522544 w775185 yr hyr
  have w383500 : (k : ℝ) * δ * w225675 yr ≤ k * (δ₁ + σ' * t) * w225675 yr := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h0 : 0 ≤ δ₁ := dist_nonneg.trans (hzr ⟨0, hk⟩)
      rw [w930953, max_eq_left (by positivity)]
  have ht' : t * ∑ x ∈ C, w225675 (zc x) ≤ t * (k * (σ' * (w237649 + t))) := mul_le_mul_of_nonneg_left hsum ht
  linarith

end w920300.w442165
