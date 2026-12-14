import P.M66415
import P.M24223
import P.M50677
import P.M66745
import P.M32741

noncomputable section

open Filter Topology

namespace w439130.w705092.Core

open w178262.w631081 w178262.w099089 w178262.w424462
  w178262.v786339

private lemma w636073 {m : ℕ} (u : MvPolynomial (Fin m) ℂ) (ξ w545084 : Fin m → ℂ) :
    MvPolynomial.eval (ξ - w545084) (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (w545084 k)) u) =
      MvPolynomial.eval ξ u := by
  induction u using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p k hp => rw [map_mul, map_mul, hp, map_mul]; simp

private lemma w173616 (hL : v602443) (hT : v621234) (hF : w675827) (hP : w853353) (hI : w277128)
    {n c μ : ℕ} {X : Type} [TopologicalSpace X] (U : w166840 X (n + 1)) (hU : U.w169128) (hsep : U.w948751 c)
    {x : X} (hx : x ∈ U.Ω) (hfin : (U.v929462 c x μ).Finite) : U.w090445 c x μ := by
  have hS := hL.w793227 (n + 1) X U hU
  have hp : ContinuousWithinAt U.p U.Ω x := hS.1 x hx
  have hcont : ∀ f, U.w750543 f → ContinuousWithinAt f U.Ω x := fun f hf => hS.2.2.2.2.2.1 f hf x hx
  obtain ⟨-, r, g, hg, hbase⟩ := hF (n + 1) c μ X U hU hsep x hx
  have w123776 : U.w021741 ((c : ℝ) • U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (hL.w998366 (n + 1) X U hU).2.2.2.2.2.2.1)
  have w245098 : ∀ i, U.w418478 (g i) := fun i =>
    ((hL.w329465 (n + 1) X U hU).2 _ w123776).2.2.1 _ (Or.inr (hg i).1)
  obtain ⟨e, u, hu, hrel⟩ := hP (n + 1) r X U g hU w245098 (hbase ▸ hfin) x hx
  refine ⟨2 * ((n + 1) * e), fun l => ?_⟩
  rcases Nat.eq_zero_or_pos (l * μ) with hD | hD
  · refine ⟨fun _ _ => 0, fun _ => w756206 _, fun a _ => funext fun i => ?_⟩
    exact absurd i.2 (by simp [hD])
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  have w353612 : μ ≤ l * μ := Nat.le_mul_of_pos_left μ hl
  obtain ⟨w857782, w944431, -⟩ := hT (n + 1) (l * μ) X U hU x hx
  have w349392 := (hT (n + 1) μ X U hU x hx).2.1
  choose G hG using fun i => w857782 (g i) (hg i).1.1
  have w232560 : ∀ i, w776533 U x (l * μ) (g i) (G i) := hG
  have w739800 : ∀ i, G i ∈ Ideal.span (Set.range MvPolynomial.X) ^ μ := fun i => (w349392 (G i)).1
    (w772657 (fun z _ => sub_sub_cancel _ _) (w349730 (hg i).2 (w798363 hp w353612 (hG i))))
  have w477261 : Ideal.span (Set.range G) ^ l ≤ Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by
    calc Ideal.span (Set.range G) ^ l ≤ (Ideal.span (Set.range MvPolynomial.X) ^ μ) ^ l :=
          Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 w739800)) l
      _ = Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by rw [← pow_mul, mul_comm]
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) with w513829
  obtain ⟨u', hu'⟩ : ∃ u', u' = MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (U.p x k)) u :=
    ⟨_, rfl⟩
  have w343311 : MvPolynomial.constantCoeff u' ≠ 0 := by
    have h := w636073 u (U.p x) (U.p x)
    rw [sub_self, MvPolynomial.eval_zero, ← hu'] at h
    rw [h]
    exact hu
  obtain ⟨v, w573381⟩ := w999782 u' w343311 (l * μ)
  have hXe : ∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (Set.range G) ⊔ J := by
    intro k
    obtain ⟨a, ha, hk⟩ := hrel k
    choose A hA using fun i => w857782 (a i) (ha i)
    have hsum : w776533 U x (l * μ) (fun z => ∑ i, a i z * g i z) (∑ i, A i * G i) :=
      w546641 Finset.univ fun i _ => w010837 hp (hcont _ (hg i).1.1) (hA i) (w232560 i)
    obtain ⟨P, w799076⟩ : ∃ P, P = u' * MvPolynomial.X k ^ e - ∑ i, A i * G i := ⟨_, rfl⟩
    have hPJ : P ∈ J := (w944431 P).1 (by
      refine w772657 (fun z hz => ?_) hsum
      show (∑ i, a i z * g i z) - _ = _
      rw [← hk z hz, w799076, map_sub, map_mul, hu', w636073]
      simp)
    have heq : MvPolynomial.X k ^ e =
        v * ∑ i, A i * G i + (v * P - (u' * v - 1) * MvPolynomial.X k ^ e) := by
      rw [w799076]; ring
    rw [heq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Ideal.mul_mem_left _ _
        (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    · exact J.sub_mem (J.mul_mem_left _ hPJ) (J.mul_mem_right _ w573381)
  obtain ⟨ι, w337739, w742190⟩ := w385161 n (l * μ)
  have key := hI (n + 1) r e l ((n + 1) * e) G J w477261 hXe le_rfl
  choose q' hq' hdiff using fun j => key (MvPolynomial.monomial (ι j) 1)
  have w688553 : ∀ q ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin (n + 1)) ℂ),
      ∑ i, β i ≤ l ∧ s.totalDegree ≤ (n + 1) * e ∧ h = s * ∏ i, G i ^ β i},
      ∃ F ∈ U.v832321 (((l * c + 2 * ((n + 1) * e) : ℕ) : ℝ) • U.α), w776533 U x (l * μ) F q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨β, s, hβ, hs, rfl⟩ := hh
      refine ⟨_, w160305 ?_ (w168799 (fun i => (hg i).1) β s (U.p x) hs), ?_⟩
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right c hβ) _
      · exact w010837 hp (w513261 (fun i => hcont _ (hg i).1.1) β)
          (w559177 (fun z hz => (Set.indicator_of_mem hz _).symm) (w577113 s))
          (w792649 hp (fun i => hcont _ (hg i).1.1) w232560 β)
    | zero => exact ⟨_, w756206 _, w336340⟩
    | add q₁ q₂ _ _ h₁ h₂ =>
      obtain ⟨F₁, hF₁, hT₁⟩ := h₁
      obtain ⟨F₂, hF₂, hT₂⟩ := h₂
      exact ⟨_, w194119 hF₁ hF₂, w436555 hT₁ hT₂⟩
    | smul a q _ h =>
      obtain ⟨F, hF, w736504⟩ := h
      exact ⟨_, w272149 a hF, w524413 a w736504⟩
  choose F w172889 w601808 using fun j => w688553 (q' j) (hq' j)
  refine ⟨F, w172889, fun a ha => ?_⟩
  have w600187 : w776533 U x (l * μ) (fun z => ∑ j, a j * F j z) (∑ j, a j • q' j) :=
    w546641 Finset.univ fun j _ => w524413 (a j) (w601808 j)
  have w307406 : U.w593040 (fun z => ∑ j, a j * F j z) x (l * μ) :=
    w772657 (fun z _ => by simp [Finset.sum_apply]) ha
  have w176509 : ∑ j, a j • q' j ∈ J :=
    (w944431 _).1 (w772657 (fun z _ => sub_sub_cancel _ _) (w349730 w307406 w600187))
  refine w796066 ι w337739 w742190 a ?_
  have hsplit : ∑ j, MvPolynomial.monomial (ι j) (a j) =
      ∑ j, a j • q' j + ∑ j, a j • (MvPolynomial.monomial (ι j) 1 - q' j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, add_sub_cancel, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsplit]
  exact J.add_mem w176509 (J.sum_mem fun j _ => Submodule.smul_of_tower_mem _ (a j) (hdiff j))

theorem w708786 : w825266 := by
  intro hL hT hF hP hI n c μ X _ U hU hsep x hx hfin
  have w513829 := w173616 hL hT hF hP hI U hU hsep hx hfin
  exact ⟨w513829, w714209 hL.w793227 hU hx w513829⟩

end w439130.w705092.Core
