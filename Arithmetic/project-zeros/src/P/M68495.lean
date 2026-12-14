module

public import P.M15032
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

namespace w920300.v307400.w605670

open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.v307400 w920300.w502244 w883580.w642899

variable {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ]

def v259673 {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) ν v₀

@[simp] theorem w539595 {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) (u : Fin k) : v259673 ν v₀ u.castSucc = ν u := by
  simp [v259673]

@[simp] theorem w063441 {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : v259673 ν v₀ (Fin.last k) = v₀ := by
  simp [v259673]

open Classical in
theorem w818358 (w : w883580.w178017) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (w281531 : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ w530770 (v812354 (P : ℕ)
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) w281531)
    (z : OnePoint (w637941 P) → (w.A.res P).M.F) (d : Fin k → ℝ) {δ' : ℝ}
    (hz : ∀ v, dist (z (w332670 P ν v)) ((w.core P).v133105 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).v133105 w281531) ≤ δ') :
    b - ((∑ v, d v) * w225675 y + δ' * ∑ v ∈ (Finset.univ.image fun v =>
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), w225675 (zc v)) ≤
      w530770 (w926984 (P : ℕ) (Finset.univ.image (w332670 P ν)) z ((s : w637941 P) : OnePoint (w637941 P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with w517777
  set w990750 : Finset (OnePoint (w637941 P)) := Finset.univ.image (w332670 P ν) with w624311
  set r := w357961.w080701.v343061 (P : ℕ) (K := w637941 P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have w923854 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = w332670 P ν v := fun v => by
    rw [hr, w020703]; rfl
  have hC : C.map r = w990750 := by
    rw [w517777, w624311, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (w637941 P) → (w.A.res P).M.F := fun t => (w.core P).v133105 (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : w637941 P) : OnePoint (w637941 P)) := by
    rw [hr, w020703]
  have e1 : w530770 (v812354 (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) w281531 =
      w530770 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) ((w.core P).v133105 w281531) := by
    rw [w920300.v307400.v001542.w278444 w P C zc _ w281531, hC, hs]
  have w604623 : 0 ≤ δ' := dist_nonneg.trans hy
  have w925635 : ∀ v, dist (z (w332670 P ν v)) (z' (w332670 P ν v)) ≤ d v := by
    intro v
    have : z' (w332670 P ν v) = (w.core P).v133105 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
      rw [← w923854 v]
      exact congrArg (fun x => (w.core P).v133105 (zc x)) (hinv _)
    rw [this]; exact hz v
  have hlip : dist (w926984 (P : ℕ) w990750 z ((s : w637941 P) : OnePoint (w637941 P)))
      (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) ≤ ∑ v, d v := by
    refine (w228926 _ _ _ _ _).trans ?_
    rw [w624311]
    refine (Finset.sum_image_le_of_nonneg fun t _ => dist_nonneg).trans ?_
    exact Finset.sum_le_sum fun v _ => w925635 v
  have hn' : w225675 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) ≤ ∑ v ∈ C, w225675 (zc v) := by
    refine (w575052 _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show w225675 ((w.core P).v133105 (zc (Function.invFun r (r v)))) = w225675 (zc v)
    rw [hinv]
    exact (Core.w870966 (w.core P) (zc v) (zc v)).2
  have m1 := w366186 y (w926984 (P : ℕ) w990750 z ((s : w637941 P) : OnePoint (w637941 P)))
    (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P)))
  have w066881 := w366186 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) y ((w.core P).v133105 w281531)
  rw [w044525 y, w044525 y] at m1
  have a1 := neg_abs_le (w530770 (w926984 (P : ℕ) w990750 z ((s : w637941 P) : OnePoint (w637941 P))) y -
    w530770 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) y)
  have a2 := neg_abs_le (w530770 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) y -
    w530770 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) ((w.core P).v133105 w281531))
  have hny := w603083 y
  have w747348 : w225675 y * dist (w926984 (P : ℕ) w990750 z ((s : w637941 P) : OnePoint (w637941 P)))
      (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) ≤ w225675 y * (∑ v, d v) :=
    mul_le_mul_of_nonneg_left hlip hny
  have w583709 : w225675 (w926984 (P : ℕ) w990750 z' ((s : w637941 P) : OnePoint (w637941 P))) * dist y ((w.core P).v133105 w281531) ≤
      (∑ v ∈ C, w225675 (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((w603083 _).trans hn')
  rw [e1] at hwit
  nlinarith

open Classical in
theorem w047551 (w : w883580.w178017) (e : w561867 Pl w776805 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, w849085 n (st α)) (w829438 : w535324 e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (w134757 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (v₀ : ℤ)
    (hinj : Function.Injective fun u : Fin (k + 1) => ((v259673 ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (s : ℤ) (hs : ∀ u : Fin (k + 1), ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v259673 ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (w733617 : (σ' : ℝ) ≤ lo)
    (x : Fin k → (w.A.res P).M.F) (x₀ y : (w.A.res P).M.F) {δ₁ δ₂ δ₃ δ : ℝ}
    (hx : ∀ u, ∃ w012213 : (w.core P).W'.M.F, w406324 w012213 ∧
      dist (x u) ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => w255659 (w.sys P w134757) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w012213)) ≤ δ₁)
    (hx₀ : ∃ ev : (w.core P).W'.M.F, w406324 ev ∧
      dist x₀ ((w.core P).v133105 (w381257 Finset.univ
        (fun π => w372404 (w.sys P w134757) n (w398937 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
          ((((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤ δ₂)
    (hy : dist y ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => w255659 (w.sys P w134757) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₃)
    (z : OnePoint (w637941 P) → (w.A.res P).M.F)
    (hz : ∀ u : Fin k, dist (z (w332670 P (v259673 ν v₀) u.castSucc)) (σ' • x u) ≤ δ)
    (hz₀ : dist (z (w332670 P (v259673 ν v₀) (Fin.last k))) (lo.toNNReal • x₀) ≤ δ)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (w619423 : 8 * √(n : ℝ) * (σ' * ∑ u, (w225675 (x u) + δ₁) + lo * (w225675 x₀ + δ₂)) ≤ (P : ℕ)) :
    k * σ' * w249205 n st - w216725 e n st + lo * w750798 e n st - 2 * Fintype.card Pl -
        (((k + 1) * δ + k * σ' * δ₁ + lo * δ₂) * w225675 y + δ₃ * (σ' * ∑ u, (w225675 (x u) + δ₁) + lo * (w225675 x₀ + δ₂))) ≤
      w530770 (w926984 (P : ℕ) (Finset.univ.image (w332670 P (v259673 ν v₀))) z ((s : w637941 P) : OnePoint (w637941 P))) y := by
  classical
  have w971163 : 0 ≤ lo := by linarith
  have w378106 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ w971163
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
  have hB1 : w849085 n (w398937 n fun _ => (1 : ℝ≥0)) := by
    refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold w883580.Cone.w398937; split_ifs <;> exact measurable_const
    · unfold w883580.Cone.w398937; split_ifs <;> simp
    · unfold w883580.Cone.w398937; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
    · unfold w883580.Cone.w398937; rw [if_neg (by omega)]
  have w019127 : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have w046396 : ∀ (t : ℝ≥0) (v : OnePoint (ZMod (P : ℕ))),
      t • w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => w255659 (w.sys P w134757) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) = w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (t • st (e.up π)) (t • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => w255659 (w.sys P w134757) n (t • st (e (Sum.inr i))) (E (e (Sum.inr i))))) := by
    intro t v
    rw [w357961.w080701.w024786]
    congr 1
    funext j
    rcases j with π | i
    · exact (w883580.Cone.w569116.w487934 (w.sys P w134757) (hst _) (hst _) t (w343041 π) _).symm
    · exact (w524991 (w.sys P w134757) (hst _) t (w072843 _)).symm
  have w465220 : ∀ v : OnePoint (ZMod (P : ℕ)),
      lo.toNNReal • w381257 Finset.univ
        (fun π => w372404 (w.sys P w134757) n (w398937 n fun _ => (1 : ℝ≥0)) 0 (E (e.up π)) (E (e.lo π)) v) = w381257 Finset.univ
        (fun π => w372404 (w.sys P w134757) n (w398937 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) v) := by
    intro v
    rw [w357961.w080701.w024786]
    congr 1
    funext π
    have h := w883580.Cone.w569116.w487934 (w.sys P w134757) hB1 w019127 lo.toNNReal (w343041 π) v
    have h1 : lo.toNNReal • (w398937 n fun _ => (1 : ℝ≥0)) = w398937 n fun _ => lo.toNNReal := by
      funext j μ
      simp only [w883580.Cone.w398937, Pi.smul_apply]
      split_ifs <;> simp
    rw [h1, _root_.smul_zero] at h
    exact h.symm
  choose w012213 w152904 hxu using hx
  obtain ⟨ev, w000881, hxv⟩ := hx₀
  obtain ⟨g, w783857, hgl⟩ : ∃ g : Fin (k + 1) → (w.core P).W'.M.F,
      (∀ u : Fin k, g u.castSucc = σ' • (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => w255659 (w.sys P w134757) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w012213 u)) ∧
      g (Fin.last k) = lo.toNNReal • (w381257 Finset.univ
        (fun π => w372404 (w.sys P w134757) n (w398937 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev) :=
    ⟨Fin.snoc (α := fun _ => (w.core P).W'.M.F) (fun u => σ' • (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => w255659 (w.sys P w134757) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w012213 u))
      (lo.toNNReal • (w381257 Finset.univ
        (fun π => w372404 (w.sys P w134757) n (w398937 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)), fun u => by simp, by simp⟩
  obtain ⟨zc, w100591⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      ∀ u, zc (((v259673 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = g u := by
    refine ⟨fun t => if h : ∃ u, t = (((v259673 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) then g h.choose else 0, fun u => ?_⟩
    have h : ∃ u', (((v259673 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = (((v259673 ν v₀ u' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨u, rfl⟩
    have hu : h.choose = u := (hinj (OnePoint.coe_injective h.choose_spec)).symm
    simp only [dif_pos h, hu]
  have w544014 : Function.Injective fun v : Fin k => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro a b h
    have : a.castSucc = b.castSucc := hinj (by simpa using h)
    exact Fin.castSucc_injective _ this
  have hv₀ : ∀ u, ((v₀ : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u h
    have := hinj (a₁ := Fin.last k) (a₂ := u.castSucc) (by simpa using h)
    exact (Fin.castSucc_lt_last u).ne' this
  have w401429 : ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v₀ : ℤ) : ZMod (P : ℕ)) := by simpa using hs (Fin.last k)
  have w109850 : ∀ u, ((s : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := fun u => by simpa using hs u.castSucc
  have hC : (Finset.univ.image fun u : Fin (k + 1) => (((v259673 ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ',
      w539595, w063441, @eq_comm _ t]
    tauto
  have w333021 : ∀ u : Fin k, ∃ w411761 : (w.core P).W'.M.F, w406324 w411761 ∧
      zc (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => w255659 (w.sys P w134757) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w411761 := by
    intro u
    refine ⟨σ' • w012213 u, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := w152904 u
      exact ⟨I, w849039.w979112 hI σ'⟩
    · have h1 := w100591 u.castSucc
      rw [w539595, w783857, w903466.w658576, w046396] at h1
      exact h1
  have w646681 : ∃ e₀ : (w.core P).W'.M.F, w406324 e₀ ∧
      zc (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = w381257 Finset.univ
        (fun π => w372404 (w.sys P w134757) n (w398937 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ e₀ := by
    refine ⟨lo.toNNReal • ev, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := w000881
      exact ⟨I, w849039.w979112 hI lo.toNNReal⟩
    · have h1 := w100591 (Fin.last k)
      rw [w063441, hgl, w903466.w658576, w465220] at h1
      exact h1
  have hsum : ∑ t ∈ insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), w225675 (zc t) ≤
      σ' * ∑ u, (w225675 (x u) + δ₁) + lo * (w225675 x₀ + δ₂) := by
    rw [← hC]
    refine (Finset.sum_image_le_of_nonneg fun t _ => w603083 _).trans ?_
    simp only [w100591]
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun u _ => ?_) ?_
    · rw [w783857, w903466.w889675]
      refine mul_le_mul_of_nonneg_left ?_ σ'.2
      have h1 := v887503.w572884 ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => w255659 (w.sys P w134757) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w012213 u)) (x u)
      rw [((w.core P).w870966 _ (w012213 u)).2, dist_comm] at h1
      linarith [hxu u]
    · rw [hgl, w903466.w889675, w378106]
      refine mul_le_mul_of_nonneg_left ?_ w971163
      have h1 := v887503.w572884 ((w.core P).v133105 (w381257 Finset.univ
        (fun π => w372404 (w.sys P w134757) n (w398937 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)) x₀
      rw [((w.core P).w870966 _ ev).2, dist_comm] at h1
      linarith [hxv]
  have w136683 : 8 * √(n : ℝ) * w225675 (v812354 (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ w619423
    exact mul_le_mul_of_nonneg_left ((w931272 _ zc _).trans hsum) (by positivity)
  have key := w304726.w876197 w e st n hst w829438 hle hsupp hlo hlh hhi hs1 P w134757 hLp E hE hk ν
    w544014 σ' w733617 zc w333021 v₀ hv₀ w646681 s w401429 w109850 hp w136683
  rw [← hC] at key
  obtain ⟨d, hdc, hdl⟩ : ∃ d : Fin (k + 1) → ℝ, (∀ u : Fin k, d u.castSucc = δ + σ' * δ₁) ∧
      d (Fin.last k) = δ + lo * δ₂ :=
    ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => δ + σ' * δ₁) (δ + lo * δ₂), fun u => by simp, by simp⟩
  have hd : ∀ v, dist (z (w332670 P (v259673 ν v₀) v)) ((w.core P).v133105 (zc (((v259673 ν v₀ v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [w100591, hgl, Core.w460046, hdl]
      refine (dist_triangle _ (lo.toNNReal • x₀) _).trans ?_
      rw [w903466.v039638, w378106]
      exact add_le_add hz₀ (mul_le_mul_of_nonneg_left hxv w971163)
    | cast u =>
      rw [w100591, w783857, Core.w460046, hdc]
      refine (dist_triangle _ (σ' • x u) _).trans ?_
      rw [w903466.v039638]
      exact add_le_add (hz u) (mul_le_mul_of_nonneg_left (hxu u) σ'.2)
  have w137697 := w818358 w P (v259673 ν v₀) s zc _ key z d hd y hy
  have w051224 : ∑ v, d v = (k + 1) * δ + k * σ' * δ₁ + lo * δ₂ := by
    rw [Fin.sum_univ_castSucc, hdl]
    have h1 : ∑ u : Fin k, d u.castSucc = ∑ _u : Fin k, (δ + σ' * δ₁) := Finset.sum_congr rfl fun u _ => hdc u
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [w051224, hC] at w137697
  have w642482 : 0 ≤ δ₃ := dist_nonneg.trans hy
  have hm := mul_le_mul_of_nonneg_left hsum w642482
  linarith

end w920300.v307400.w605670
