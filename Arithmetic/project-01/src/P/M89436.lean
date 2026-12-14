import Mathlib
import P.M07519
set_option autoImplicit false

open MvPolynomial

namespace w810138.F

private lemma w458622 {κ : Type} {K : Subfield ℂ} {P Q : MvPolynomial κ ℂ}
    (hP : ∀ m, P.coeff m ∈ K) (hQ : ∀ m, Q.coeff m ∈ K) (m : κ →₀ ℕ) : (P * Q).coeff m ∈ K := by
  classical
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hP _) (hQ _)

private lemma w788659 {κ ι : Type} {K : Subfield ℂ} (s : Finset ι)
    (f : ι → MvPolynomial κ ℂ) (hf : ∀ i ∈ s, ∀ m, (f i).coeff m ∈ K) (m : κ →₀ ℕ) :
    (∏ i ∈ s, f i).coeff m ∈ K := by
  classical
  exact Finset.prod_induction f (fun P => ∀ m, P.coeff m ∈ K)
    (fun _ _ ha hb => w458622 ha hb)
    (fun n => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]) hf m

private lemma w475108 {κ : Type} (K : Subfield ℂ) (i : κ) (m : κ →₀ ℕ) :
    (X i : MvPolynomial κ ℂ).coeff m ∈ K := by
  classical
  rw [X, coeff_monomial]
  split_ifs
  exacts [one_mem _, zero_mem _]

private lemma w119904 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (a : ℂ) (y : κ → ℂ) :
    eval (fun i => a * y i) P = a ^ k * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : ∑ i ∈ d.support, d i = k := by
    rw [← hP (Finsupp.mem_support_iff.mp hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdk]
  ring

private lemma w194596 {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A}
    {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (hc₀ : θ τ c₀ ≠ 0) :
    eval (v343061 θ c₀ τ) P = 0 ↔ eval (θ τ) P = 0 := by
  have h : v343061 θ c₀ τ = fun c => (θ τ c₀)⁻¹ * θ τ c := by
    funext c
    simp [v343061, div_eq_inv_mul]
  rw [h, w119904 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc₀))]

private lemma w378327 {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A} (hc₀ : θ τ c₀ ≠ 0)
    (a b : κ) : v343061 θ c₀ τ b / v343061 θ c₀ τ a = θ τ b / θ τ a :=
  div_div_div_cancel_right₀ hc₀ _ _

private lemma w104121 {κ : Type} {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ}
    (h : ∀ a b, y b / y a = x b / x a) (hx : w047238 E d x) : w047238 E d y := by
  obtain ⟨L, hL, hd, hmem⟩ := hx
  exact ⟨L, hL, hd, fun a b => h a b ▸ hmem a b⟩

private lemma w393980 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {S : Set A} {p : A}
    (hS : v556251 X (w704162 θ w340002) S) (hp : p ∈ X) (hpS : p ∉ S) :
    ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧ (∀ n, F.coeff n ∈ w340002) ∧
      (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := hS
  have hf : ∃ f ∈ T, f p ≠ 0 := by
    by_contra h
    exact hpS ⟨hp, fun f hf => not_not.mp fun hfp => h ⟨f, hf, hfp⟩⟩
  obtain ⟨f, w860469, hfp⟩ := hf
  obtain ⟨m, F, w023467, hFc, rfl⟩ := hT w860469
  exact ⟨F, ⟨m, w023467⟩, hFc, fun τ hτ => hτ.2 _ w860469, hfp⟩

private lemma w878179 : IsAlgClosed w340002 :=
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)

end w810138.F

theorem w810138.F.w012007 : w810138.F.w061655 → w810138.F.v952115 → w810138.F.w513889 → w810138.F.w047994 → w810138.F.w260135 → w810138.F.w645496 → w810138.F.w239012 := by
  intro hS2 hK2 w053404 _ hP2 _ A κ _ X θ 𝒯 w060384 sp w632472 ζ hM hSp w660189 s
  obtain ⟨c, k, w960916⟩ := w660189
  obtain ⟨e, he⟩ := hS2 s
  refine ⟨c * e ^ k, k, fun d p hp w795580 => ?_⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hp (funext fun c => not_not.mp fun hc => h ⟨c, hc⟩)
  set 𝒮 : Set (Set A) := {S | w060384 S ∧ (∃ N ≤ c * (e * d) ^ k, w632472 S N) ∧ p ∉ S}
  have hfin : 𝒮.Finite := by
    refine ((Set.finite_le_nat (c * (e * d) ^ k)).biUnion fun N _ => hSp.fin N).subset ?_
    rintro S ⟨hS, ⟨N, hN, w619914⟩, -⟩
    exact Set.mem_iUnion₂.mpr ⟨N, hN, hS, w619914⟩
  have hF : ∀ S ∈ 𝒮, ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧
      (∀ n, F.coeff n ∈ w810138.F.w340002) ∧ (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
    rintro S ⟨hS, -, hpS⟩
    obtain ⟨hsub, w799057⟩ := hSp.sub S hS
    exact w810138.F.w393980 (((w053404 A κ X θ).1 S hsub.1).2.1 _ w799057) hp hpS
  choose! F w023467 hFc w164261 w608906 using hF
  obtain ⟨T, w761517, w337249⟩ := hM.w344779 p hp
  set G : MvPolynomial κ ℂ := (∏ i ∈ T, MvPolynomial.X i) * ∏ S ∈ hfin.toFinset, F S with hG
  have w568790 : ∀ n, G.coeff n ∈ w810138.F.w340002 :=
    w810138.F.w458622
      (w810138.F.w788659 _ _ fun i _ => w810138.F.w475108 _ i)
      (w810138.F.w788659 _ _ fun S hS => hFc S (hfin.mem_toFinset.mp hS))
  have w276661 : ∀ y : κ → ℂ,
      eval y G = (∏ i ∈ T, y i) * ∏ S ∈ hfin.toFinset, eval y (F S) := by
    intro y
    simp [hG, map_prod]
  set x := w810138.F.v343061 θ c₀ p
  have hx₀ : x c₀ = 1 := div_self hc₀
  have w982746 : w810138.F.w047238 (Subfield.closure (s : Set ℂ)) d x :=
    w810138.F.w104121 (fun a b => w810138.F.w378327 hc₀ a b) w795580
  have w860779 : eval x G ≠ 0 := by
    rw [w276661]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun S hS => ?_)
    · refine Finset.prod_ne_zero_iff.mpr fun i hi => div_ne_zero ?_ hc₀
      exact Finset.prod_ne_zero_iff.mp w337249 i hi
    · obtain ⟨m, hm⟩ := w023467 S (hfin.mem_toFinset.mp hS)
      exact fun h => w608906 S (hfin.mem_toFinset.mp hS) ((w810138.F.w194596 hm hc₀).1 h)
  obtain ⟨x', w447632, w848406, w237745⟩ := he κ x c₀ d G hx₀ w982746 w568790 w860779
  rw [w276661] at w848406
  have := w810138.F.w878179
  have w144435 : w810138.F.w174506 θ w810138.F.w340002 X := (hSp.sub X hSp.top).2
  have hle : w810138.F.w255389 θ c₀ X ≤ w810138.F.w071643 w810138.F.w340002 x :=
    le_trans (vanishingIdeal_anti_mono (Set.image_mono fun τ hτ => ⟨hτ.1.1, hτ.2⟩))
      (le_of_eq (((hP2 A κ X θ 𝒯 hM).2 w144435 w810138.F.w340002 inferInstance p hp).2 c₀ hc₀).1)
  obtain ⟨p', w620522, w600803, w379438⟩ :=
    (((hK2 A κ X θ 𝒯 hM).2 c₀).2 _ hle).1 x' w447632 ⟨T, w761517, left_ne_zero_of_mul w848406⟩
  have w469561 : p' ∈ X := w620522.1
  have w057719 : p' ∈ sp p := by
    obtain ⟨⟨w327963, w546837⟩, -⟩ := hSp.least p hp
    obtain ⟨hsub, w799057⟩ := hSp.sub _ w327963
    obtain ⟨T', hT', w808737⟩ := ((w053404 A κ X θ).1 _ hsub.1).2.1 _ w799057
    rw [w808737] at w546837 ⊢
    refine ⟨w469561, fun f hf => ?_⟩
    obtain ⟨m, P, w627885, hPc, rfl⟩ := hT' hf
    have hPx : eval x P = 0 := (w810138.F.w194596 w627885 hc₀).2 (w546837.2 _ hf)
    exact w620522.2 P (Ideal.subset_span ⟨hPc, hPx⟩) m w627885
  have w478024 : w810138.F.w047238 ⊥ (e * d) (θ p') :=
    w810138.F.w104121 (fun a b => by rw [← w379438, w810138.F.w378327 w600803]) w237745
  obtain ⟨N, hN, w666365⟩ := w960916 (e * d) p' w469561 w478024
  have w123432 : p ∈ sp p' := by
    by_contra hpn
    have hmem : sp p' ∈ 𝒮 := ⟨(hSp.least p' w469561).1.1, ⟨N, hN, w666365⟩, hpn⟩
    obtain ⟨m, hm⟩ := w023467 _ hmem
    have hz : eval x' (F (sp p')) = 0 := by
      rw [← w379438]
      exact (w810138.F.w194596 hm w600803).2 (w164261 _ hmem p' (hSp.least p' w469561).1.2)
    exact right_ne_zero_of_mul w848406 (Finset.prod_eq_zero (hfin.mem_toFinset.mpr hmem) hz)
  have w217862 : sp p' = sp p :=
    le_antisymm ((hSp.least p' w469561).2 ⟨(hSp.least p hp).1.1, w057719⟩)
      ((hSp.least p hp).2 ⟨(hSp.least p' w469561).1.1, w123432⟩)
  exact ⟨N, hN.trans_eq (by ring), w217862 ▸ w666365⟩
