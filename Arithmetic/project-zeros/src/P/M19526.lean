module

public import P.M92190
public import P.M74070
public import P.M43364
public import P.M75659
public import P.M57486
public import P.M32515
public import P.M98903
public import P.M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w037233

open w883580 w357961 w357961.w080701 w903466 w904492 w883580.w642899 w920300.v307400.v001542 w920300.w502244 w920300.v307400 w920300.v307400.w153456

open Classical in
def w553284 (P : Nat.Primes) {k : ℕ} (ν : Fin k → ℤ) : Finset (OnePoint (ZMod (P : ℕ))) :=
  Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))

open w883580.Cone in
open Classical in
theorem w149848 (w : w883580.w178017) (sc : w816080) {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ]
    [DecidableEq σ] (e : w561867 Pl w776805 σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, w849085 sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (w618899 : w535324 e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (w733617 : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (w134757 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n)) (hE : w369767 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => (ν v : ZMod P))
    (s : ℤ) (w109850 : ∀ v, (ν v : ZMod P) ≠ (s : ZMod P))
    (x : Fin k → w.A.M.F) (w596062 y : w.A.M.F) {δ₁ η w048350 : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hx : ∀ v : Fin k, ∃ w012213 : (w.core P).W'.M.F, w406324 w012213 ∧
      dist (w.A.w420401 P (x v)) ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w012213)) ≤ δ₁)
    (hxi : ∃ w070244 : (w.core P).W'.M.F, w406324 w070244 ∧
      dist (w.A.w420401 P w596062) ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
        (fun π => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ w070244)) ≤ δ₁)
    (hy : dist (w.A.w420401 P y) ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₁)
    (D : w904492.v999155 w.A.M (k + 1)) (w051239 : ∀ u, w225675 (D.z u) ≤ w048350)
    (hDz : ∀ u : Fin k, dist (D.z u.castSucc) (σ' • x u) ≤ η)
    (w793388 : dist (D.z (Fin.last k)) (hi.toNNReal • w596062) ≤ η)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (w903077 : 8 * √(sc.n : ℝ) * ((k + 1) * (w048350 + η + ((σ' : ℝ) + hi) * δ₁)) ≤ (P : ℕ))
    (z : OnePoint (w637941 P) → (w.A.res P).M.F) (hz : ∀ v, z (w332670 P ν v) = w.A.w420401 P (D.z v.castSucc))
    (hzi : z OnePoint.infty = w.A.w420401 P (D.z (Fin.last k))) :
    k * σ' * w249205 sc.n st + hi * w849750 e sc.n st - 2 * Fintype.card Pl -
        ((k + 1) * (η + ((σ' : ℝ) + hi) * δ₁) * w225675 y + δ₁ * ((k + 1) * (w048350 + η + ((σ' : ℝ) + hi) * δ₁))) ≤
      w530770 (w926984 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (w332670 P ν))) z
        ((s : w637941 P) : OnePoint (w637941 P))) (w.A.w420401 P y) := by
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w094699 : (0 : ℝ) ≤ hi := by linarith
  have w790181 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ w094699
  have hι : Function.Injective fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hNcard : (w553284 P ν).card = k := by
    rw [w553284, Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have w814082 : OnePoint.infty ∉ w553284 P ν := by
    intro h
    rw [w553284, Finset.mem_image] at h
    obtain ⟨v, -, w573381⟩ := h
    exact OnePoint.coe_ne_infty _ w573381
  choose w012213 w152904 using hx
  obtain ⟨w070244, w429416⟩ := hxi
  obtain ⟨B, hB⟩ : ∃ B : Fin k → (w.core P).W'.M.F, ∀ u, B u = w381257 Finset.univ (Sum.elim
      (fun π => w372404 (w.sys P w134757) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) := ⟨_, fun u => rfl⟩
  obtain ⟨w962288, hBi⟩ : ∃ w962288 : (w.core P).W'.M.F, w962288 = w381257 Finset.univ (Sum.elim
      (fun π => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e.lo π)))
      (fun i => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e (Sum.inr i))))) := ⟨_, rfl⟩
  have w286948 : ∀ u, w406324 (w012213 u) ∧ dist (w.A.w420401 P (x u)) ((w.core P).v133105 (B u ⊞₂ w012213 u)) ≤ δ₁ := fun u => by
    rw [hB u]
    exact w152904 u
  have w845543 : w406324 w070244 ∧ dist (w.A.w420401 P w596062) ((w.core P).v133105 (w962288 ⊞₂ w070244)) ≤ δ₁ := by
    rw [hBi]
    exact w429416
  obtain ⟨zc, w100591, w960335⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      (∀ u, zc ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = σ' • (B u ⊞₂ w012213 u)) ∧
        zc OnePoint.infty = hi.toNNReal • (w962288 ⊞₂ w070244) := by
    refine ⟨fun v => if v = OnePoint.infty then hi.toNNReal • (w962288 ⊞₂ w070244) else
      Function.extend (fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun u => σ' • (B u ⊞₂ w012213 u)) (fun _ => 0) v, fun u => ?_, ?_⟩
    · simp only [if_neg (OnePoint.coe_ne_infty _)]
      exact hι.extend_apply _ _ u
    · exact if_pos rfl
  have w830813 : ∀ v ∈ w553284 P ν, ∃ w411761 : (w.core P).W'.M.F, w406324 w411761 ∧
      zc v = σ' • (w381257 Finset.univ (Sum.elim
        (fun π => w372404 (w.sys P w134757) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => w255659 (w.sys P w134757) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ w411761) := by
    intro v w573381
    rw [w553284, Finset.mem_image] at w573381
    obtain ⟨u, -, rfl⟩ := w573381
    exact ⟨w012213 u, (w152904 u).1, by rw [w100591 u, hB u]⟩
  have hzI : ∃ ei' : (w.core P).W'.M.F, w406324 ei' ∧
      zc OnePoint.infty = hi.toNNReal • (w381257 Finset.univ (Sum.elim
        (fun π => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e.lo π)))
        (fun i => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ ei') :=
    ⟨w070244, w429416.1, by rw [w960335, hBi]⟩
  have hs' : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ insert OnePoint.infty (w553284 P ν) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    rw [w553284, Finset.mem_image]
    rintro ⟨v, -, w573381⟩
    exact w109850 v (OnePoint.coe_injective w573381)
  have w254702 : ∀ (a : w.A.M.F) (b : (w.core P).W'.M.F), dist (w.A.w420401 P a) ((w.core P).v133105 b) ≤ δ₁ →
      w225675 b ≤ w225675 a + δ₁ := by
    intro a b hab
    rw [← (Core.w870966 (w.core P) b b).2, ← w357961.v746865.w466093 P a]
    have h2 := dist_triangle ((w.core P).v133105 b) (w.A.w420401 P a) 0
    rw [dist_comm ((w.core P).v133105 b) (w.A.w420401 P a)] at h2
    show dist ((w.core P).v133105 b) 0 ≤ dist (w.A.w420401 P a) 0 + δ₁
    linarith
  have w446003 : ∀ (a b : w.A.M.F), w225675 a ≤ w225675 b + dist b a := by
    intro a b
    show dist a 0 ≤ dist b 0 + dist b a
    linarith [dist_triangle a b 0, dist_comm a b]
  have w853978 : ∀ v ∈ insert OnePoint.infty (w553284 P ν), w225675 (zc v) ≤ w048350 + η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v w573381
    rw [Finset.mem_insert] at w573381
    rcases w573381 with rfl | w573381
    · rw [w960335, w903466.w889675, w790181]
      have h1 := w254702 w596062 _ w845543.2
      have h3 := w446003 (hi.toNNReal • w596062) (D.z (Fin.last k))
      rw [w903466.w889675, w790181] at h3
      have h4 := w051239 (Fin.last k)
      have h5 : hi * w225675 (w962288 ⊞₂ w070244) ≤ hi * w225675 w596062 + hi * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 w094699
      have w911673 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [w793388]
    · rw [w553284, Finset.mem_image] at w573381
      obtain ⟨u, -, rfl⟩ := w573381
      rw [w100591 u, w903466.w889675]
      have h1 := w254702 (x u) _ (w286948 u).2
      have h3 := w446003 (σ' • x u) (D.z u.castSucc)
      rw [w903466.w889675] at h3
      have h4 := w051239 u.castSucc
      have h5 : (σ' : ℝ) * w225675 (B u ⊞₂ w012213 u) ≤ σ' * w225675 (x u) + σ' * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg σ')
      have w911673 : 0 ≤ hi * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [hDz u]
  have hwit := w920300.v307400.w629701.w667355 w sc e st hst hle w618899 lo hi hsupp hs1 hhi hlh σ' hσ1 w733617 P w134757
    E hE (w553284 P ν) w814082 (by rw [hNcard]; exact hk) zc w830813 hzI _ hs' w853978 (by rw [hNcard]; exact hp)
    (by rw [hNcard]; exact w903077)
  rw [hNcard] at hwit
  have w761285 : ∀ v, dist (z (w332670 P ν v))
      ((w.core P).v133105 (zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))) ≤
      η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v
    rw [hz v, w100591 v, Core.w460046]
    have h1 := dist_triangle (w.A.w420401 P (D.z v.castSucc)) (w.A.w420401 P (σ' • x v))
      (σ' • (w.core P).v133105 (B v ⊞₂ w012213 v))
    rw [w357961.v746865.w817772, w903466.v039638] at h1
    have h2 := w.w429674 P (D.z v.castSucc) (σ' • x v)
    rw [w357961.v746865.w817772] at h2
    have h3 := mul_le_mul_of_nonneg_left (w286948 v).2 (NNReal.coe_nonneg σ')
    have h4 : 0 ≤ hi * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [hDz v]
  have w005921 : dist (z OnePoint.infty) ((w.core P).v133105 (zc OnePoint.infty)) ≤ η + ((σ' : ℝ) + hi) * δ₁ := by
    rw [hzi, w960335, Core.w460046]
    have h1 := dist_triangle (w.A.w420401 P (D.z (Fin.last k))) (w.A.w420401 P (hi.toNNReal • w596062))
      (hi.toNNReal • (w.core P).v133105 (w962288 ⊞₂ w070244))
    rw [w357961.v746865.w817772, w903466.v039638, w790181] at h1
    have h2 := w.w429674 P (D.z (Fin.last k)) (hi.toNNReal • w596062)
    rw [w357961.v746865.w817772] at h2
    have h3 := mul_le_mul_of_nonneg_left w845543.2 w094699
    have h4 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [w793388]
  have hfin := w920300.v307400.w298540.w298529 w P ν s zc _ hwit z w761285 w005921 (w.A.w420401 P y) hy
  rw [w357961.v746865.w466093] at hfin
  have hsum : ∑ v ∈ insert OnePoint.infty (w553284 P ν), w225675 (zc v) ≤
      (k + 1) * (w048350 + η + ((σ' : ℝ) + hi) * δ₁) := by
    calc ∑ v ∈ insert OnePoint.infty (w553284 P ν), w225675 (zc v)
        ≤ ∑ _v ∈ insert OnePoint.infty (w553284 P ν), (w048350 + η + ((σ' : ℝ) + hi) * δ₁) :=
          Finset.sum_le_sum w853978
      _ = (k + 1) * (w048350 + η + ((σ' : ℝ) + hi) * δ₁) := by
          rw [Finset.sum_const, Finset.card_insert_eq_ite, if_neg w814082, hNcard, nsmul_eq_mul]
          push_cast
          ring
  have hm := mul_le_mul_of_nonneg_left hsum hδ₁
  unfold w553284 at hm
  linarith

open Classical in
theorem w019257 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : w904492.v999155 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = w320320 (ν u)) →
      D.g (Fin.last k) = w904492.w004295 OnePoint.infty →
    ∀ η w048350 : ℝ, 0 ≤ η → η ≤ 5 * ((σ' : ℝ) + hi) → w048350 ≤ 10 * ((σ' : ℝ) + hi) * sc.T → (∀ u, w225675 (D.z u) ≤ w048350) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z)) ≤ η) →
      dist (D.z (Fin.last k)) (hi.toNNReal • w851296 w.A.tow058570 (w201639 e Z) ⊞₂ hi.toNNReal • w851296 w.A.tow058570 (w201639 e B')) ≤ η →
    sc.ω.w953472 (2 * (sc.T ^ c₁)⁻¹) fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F, (∀ v, z (w332670 P ν v) = w.A.w420401 P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.w420401 P (D.z (Fin.last k)) →
        k * σ' * w249205 sc.n st + hi * w849750 e sc.n st - 2 * Fintype.card Pl -
            ((k + 1) * (η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) * w225675 ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) +
              (sc.T ^ c₁)⁻¹ * ((k + 1) * (w048350 + η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹))) ≤
          w530770 (w926984 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (w332670 P ν))) z
            ((s : w637941 P) : OnePoint (w637941 P))) (w.A.w420401 P ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o)))) := by
  obtain ⟨w809109, hL⟩ := w920300.v307400.w658711.w924603 hS c₁
  refine ⟨w809109 + c₁ + 8, ?_⟩
  intro c hc w sc g w106278 hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 lo hi hsupp hhi hlh J k ν w544014 hk w602379
    w198784 σ' hσ1 w733617 w293437 hΛ B' Z w182151 s w944985 w109850 D w105040 w279917 η w048350 w458178 w807206 w513081 w051239 hDz w793388
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w743664 := sc.w935568
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w206306 : (1 : ℝ) ≤ lo := w259957.trans w733617
  have w094699 : (0 : ℝ) ≤ hi := by linarith
  have w438916 : ∀ x : ℝ, x ≤ sc.T ^ ((1 : ℝ) / 100) → x ≤ sc.T := fun x hx => by
    have := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have w752295 : (k : ℝ) ≤ sc.T := w438916 _ w602379
  have hUX : w369767 fun o => w961946 (B' o) (Z o) := w369767.comp w182151 w876560
  have w296868 : sc.T ≤ (σ' : ℝ) * sc.G * sc.T := by
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G := by nlinarith
    nlinarith
  have w609081 : sc.T ^ (c₁ + 2) ≤ sc.ω.Λ := by
    refine le_trans ?_ hΛ
    calc sc.T ^ (c₁ + 2) ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
      _ ≤ ((σ' : ℝ) * sc.G * sc.T) ^ c := pow_le_pow_left₀ (by linarith) w296868 c
  have w967068 := w920300.v307400.w387713.w733579 sc.ω c₁ ν w544014 s w109850 hT w602379 w181343.w587268 w181343.w821431
    w198784 w944985 w609081
  have w361177 := hL c (by omega) w sc g w106278 hG e st m l L q₀ N Q H w181343 J ν w602379 w198784 s w944985 B' Z w182151
  refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω w361177 w967068) (two_mul _).symm.le ?_
  rintro P w572634 ⟨hl, hinj, w361782⟩
  refine ⟨hinj, w361782, fun z hz hzi => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  obtain ⟨-, -, w971392, w284484, -, -, -, w594193⟩ := id w106278.2
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w971392
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w106157 := sc.w694196 P w572634
  have w237531 : (100 : ℝ) ≤ sc.lo := by
    have h1 : sc.T ≤ g.β * sc.T := by nlinarith
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ w813904 (by omega)
    linarith
  have w134757 : 7 ≤ (P : ℕ) := by
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith [w106157.1]
    exact_mod_cast this
  have w597482 : 0 ≤ sc.Y := by linarith [w106157.2]
  have hδ₁ : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have w189869 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  obtain ⟨hp, w903077⟩ := w920300.v307400.w551421.w417136 (c := c) (n := sc.n) (k := k) (p := ((P : ℕ) : ℝ)) (by omega) hT w743664
    w259957 sc.w971371 w752295 w094699 w293437 w513081 w807206 hδ₁ hΛ sc.w470370 w597482 (w594193.trans (mul_le_mul_of_nonneg_left w106157.1 (by norm_num)))
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4 := by
    intro α
    have hQ := w181343.w311812 α
    have w009678 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ w813904 (by omega)
    have w515559 : 0 ≤ sc.Y ^ sc.n := pow_nonneg w597482 _
    have w332728 : (0 : ℝ) < Q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have hcard : (Fintype.card σ : ℝ) ≤ sc.T := w438916 _ w181343.card_le
    have hτ : g.β⁻¹ ≤ sc.τ := w106278.1.2
    have w814361 : (0 : ℝ) < g.β := by linarith
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ 2 := by
      rw [div_le_div_iff₀ w332728 (by positivity)]
      have : sc.Y ^ sc.n * (g.β * sc.T) ^ 2 ≤ Q α :=
        le_trans (mul_le_mul_of_nonneg_left w009678 w515559) hQ
      linarith
    have h2 : sc.T * (10 / (g.β * sc.T) ^ 2) ≤ g.β⁻¹ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, le_div_iff₀ w814361]
      have w560937 : 40 ≤ g.β * sc.T := by
        have : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) w195375
        linarith
      have key : sc.T * 10 * 4 * g.β ≤ (g.β * sc.T) ^ 2 := by
        calc sc.T * 10 * 4 * g.β = 40 * (g.β * sc.T) := by ring
          _ ≤ (g.β * sc.T) * (g.β * sc.T) := mul_le_mul_of_nonneg_right w560937 (by positivity)
          _ = (g.β * sc.T) ^ 2 := by ring
      linarith [key]
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.T * (10 / (g.β * sc.T) ^ 2) :=
          mul_le_mul hcard h1 (by positivity) (by linarith)
      _ ≤ g.β⁻¹ / 4 := h2
      _ ≤ sc.τ / 4 := by linarith
  have w477127 : ∀ α, v780494 (fun ω => w136914 (fun o => w961946 (B' o) (Z o) α) ω ≠
      ∑ β, (1 : Matrix σ σ ℤ) α β * w136914 (fun o => w961946 (B' o) (Z o) β) ω) ≤ sc.τ / 4 := by
    intro α
    have h0 : v780494 (fun ω => w136914 (fun o => w961946 (B' o) (Z o) α) ω ≠
        ∑ β, (1 : Matrix σ σ ℤ) α β * w136914 (fun o => w961946 (B' o) (Z o) β) ω) = 0 := by
      first
        | exact w357961.w080701.v724198.w206529 (fun ω h => h (by simp [Matrix.one_apply]))
        | simp [Matrix.one_apply, pr]
    rw [h0]
    exact div_nonneg sc.w282656.le (by norm_num)
  obtain ⟨E, w904687, w400209, -⟩ := w920300.v476208.w686663.w368512 (1 : Matrix σ σ ℤ) w572634
    (X := fun α o => w961946 (B' o) (Z o) α) (X' := fun α o => w961946 (B' o) (Z o) α) hUX w477127 hq
  have w644620 : w098394 sc.τ E (fun α => w136914 fun o => w961946 (B' o) (Z o) α) :=
    ⟨w904687, fun α => (w400209 α).trans (by linarith [sc.w282656])⟩
  obtain ⟨hxl, w412811, w352298⟩ := hl w134757 E w644620
  have w490493 : dist (D.z (Fin.last k)) (hi.toNNReal • (w851296 w.A.tow058570 (w201639 e Z) ⊞₂
      w851296 w.A.tow058570 (w201639 e B'))) ≤ η := by
    rw [w903466.w658576]
    exact w793388
  exact w149848 w sc e st (fun α => (J α).w321324) w181343.le_one w181343.w284285 lo hi hsupp
    (fun α j μ h => ((J α).supp j μ h).1) hhi hlh σ' hσ1 w733617 P w134757 E w904687 hk ν hinj s w361782
    (fun u => (w884070 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y (v908891 B' Z))
    (w851296 w.A.tow058570 (w201639 e Z) ⊞₂ w851296 w.A.tow058570 (w201639 e B'))
    ((w479061 e (fun α => (J α).tow223076.tow889322) s).Y (fun o => w961946 (B' o) (Z o))) w189869 hxl w412811 w352298 D w051239 hDz
    w490493 hp w903077 z hz hzi

end w920300.v307400.w037233
