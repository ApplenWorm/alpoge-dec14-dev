module
public import P.M64412

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w209100
open w357961 w357961.w080701

variable {k : Type} [Field k]

namespace w167842

private def w008604 (d : ℕ) (v : OnePoint k) (j : ℕ) : k[X] × k[X] →ₗ[k] k :=
  v.elim (lcoeff k (d - j) ∘ₗ LinearMap.fst k k[X] k[X])
    fun a => lcoeff k j ∘ₗ taylor a ∘ₗ (LinearMap.snd k k[X] k[X] - a • LinearMap.fst k k[X] k[X])

private theorem w452740 (d j : ℕ) (F G : k[X]) : w008604 d OnePoint.infty j (F, G) = F.coeff (d - j) := rfl

private theorem w914805 (d j : ℕ) (a : k) (F G : k[X]) :
    w008604 d (a : OnePoint k) j (F, G) = (taylor a (G - C a * F)).coeff j := by
  simp [w008604, smul_eq_C_mul]

private theorem w149267 (N : Finset (OnePoint k)) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) :
    ∃ F G : k[X], ¬(F = 0 ∧ G = 0) ∧ F.natDegree ≤ d ∧ G.natDegree ≤ d ∧
      ∀ v ∈ N, ∀ j < e v, w008604 d v j (F, G) = 0 := by
  classical
  have : FiniteDimensional k (degreeLT k (d + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k (d + 1)).symm
  let Φ : (degreeLT k (d + 1) × degreeLT k (d + 1)) →ₗ[k] ((Σ v : N, Fin (e v)) → k) :=
    LinearMap.pi fun p => w008604 d p.1.1 p.2 ∘ₗ
      ((degreeLT k (d + 1)).subtype.prodMap (degreeLT k (d + 1)).subtype)
  have hW : Module.finrank k (degreeLT k (d + 1)) = d + 1 := by
    rw [(degreeLTEquiv k (d + 1)).finrank_eq, Module.finrank_fin_fun]
  have hdim : Module.finrank k ((Σ v : N, Fin (e v)) → k) <
      Module.finrank k (degreeLT k (d + 1) × degreeLT k (d + 1)) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Module.finrank_prod, hW]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort N e, hsum]
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (Φ.ker_ne_bot_of_finrank_lt hdim)
  have w795580 : ∀ y : degreeLT k (d + 1), (y : k[X]).natDegree ≤ d := fun y =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.1 y.2) (by exact_mod_cast hi))
  refine ⟨x.1, x.2, ?_, w795580 _, w795580 _, ?_⟩
  · rintro ⟨h1, h2⟩
    exact hx0 (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · intro v w573381 j hj
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨⟨v, w573381⟩, ⟨j, hj⟩⟩
    simpa [Φ] using this

private theorem w996897 {F G h f g : k[X]} {d e : ℕ} {v : OnePoint k} (hh : h ≠ 0) (hF : F = h * f)
    (hG : G = h * g) (w995398 : F.natDegree ≤ d) (hL : h.natDegree + w555703 f g ≤ d)
    (hc : ∀ j < e, w008604 d v j (F, G) = 0) (w573381 : w465446 v f g ≠ 0) :
    e - w698702 v (d - w555703 f g) h ≤ w698702 v (w555703 f g) (w465446 v f g) := by
  induction v with
  | infty =>
    simp only [w465446, w698702, OnePoint.elim_infty] at w573381 ⊢
    have hF0 : F ≠ 0 := by rw [hF]; exact mul_ne_zero hh w573381
    have w921596 : F.natDegree = h.natDegree + f.natDegree := by rw [hF, natDegree_mul hh w573381]
    have w524057 : f.natDegree ≤ w555703 f g := le_max_left _ _
    have hlead : ¬ (d < F.natDegree + e) := by
      intro hlt
      have := hc (d - F.natDegree) (by omega)
      rw [w452740, Nat.sub_sub_self w995398] at this
      exact hF0 (leadingCoeff_eq_zero.1 this)
    omega
  | coe a =>
    simp only [w465446, w698702, OnePoint.elim_some] at w573381 ⊢
    have w728137 : G - C a * F = h * (g - C a * f) := by rw [hF, hG]; ring
    have w713276 : h * (g - C a * f) ≠ 0 := mul_ne_zero hh w573381
    have hle : e ≤ rootMultiplicity a (G - C a * F) := by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      refine le_natTrailingDegree ?_ fun j hj => ?_
      · rw [Ne, taylor_eq_zero, w728137]; exact w713276
      · have := hc j hj
        rwa [w914805] at this
    rw [w728137, rootMultiplicity_mul w713276] at hle
    omega

private theorem w132256 (S : Finset k) (h : k[X]) :
    ∑ a ∈ S, rootMultiplicity a h ≤ h.natDegree := by
  classical
  calc ∑ a ∈ S, rootMultiplicity a h = ∑ a ∈ S, h.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ S ∪ h.roots.toFinset, h.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ h.roots.toFinset, h.roots.count a := by
        symm
        refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
        exact Multiset.count_eq_zero.2 fun hm => ha (Multiset.mem_toFinset.2 hm)
    _ = Multiset.card h.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ h.natDegree := card_roots' h

private theorem w423971 (N : Finset (OnePoint k)) {h : k[X]} {D : ℕ} (hD : h.natDegree ≤ D) :
    ∑ v ∈ N, w698702 v D h ≤ D := by
  classical
  have hsplit : ∀ v : OnePoint k, w698702 v D h ≤
      (if v = OnePoint.infty then D - h.natDegree else 0) + v.elim 0 (fun a => rootMultiplicity a h) := by
    intro v
    induction v with
    | infty => simp [w698702]
    | coe a => simp [w698702]
  have hinj : Set.InjOn ((↑) : k → OnePoint k) (((↑) : k → OnePoint k) ⁻¹' ↑N) :=
    fun _ _ _ _ hab => OnePoint.coe_injective hab
  have h1 : ∑ v ∈ N, v.elim 0 (fun a => rootMultiplicity a h) ≤ h.natDegree := by
    rw [← Finset.sum_preimage ((↑) : k → OnePoint k) N hinj
      (fun v : OnePoint k => v.elim 0 (fun a => rootMultiplicity a h)) ?_]
    · simpa using w132256 (N.preimage ((↑) : k → OnePoint k) hinj) h
    · intro v _ w573381
      induction v with
      | infty => rfl
      | coe a => exact absurd ⟨a, rfl⟩ w573381
  have h2 : ∑ v ∈ N, (if v = OnePoint.infty then D - h.natDegree else 0) ≤ D - h.natDegree := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ N) => hsplit v
  rw [Finset.sum_add_distrib] at h3
  omega

private theorem w354358 {f g : k[X]} {v : OnePoint k} (hfg : IsCoprime f g) (w573381 : w465446 v f g ≠ 0)
    (hpos : 0 < w698702 v (w555703 f g) (w465446 v f g)) : w689577 f g v = v := by
  induction v with
  | infty =>
    simp only [w465446, w698702, w689577, OnePoint.elim_infty] at w573381 hpos ⊢
    have hc : f.coeff (w555703 f g) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [v455516, if_pos hc]
  | coe a =>
    simp only [w465446, w698702, w689577, OnePoint.elim_some] at w573381 hpos ⊢
    have w432456 : (g - C a * f).IsRoot a := (rootMultiplicity_pos w573381).1 hpos
    have hga : g.eval a = a * f.eval a := by
      have := w432456.eq_zero
      simp only [eval_sub, eval_mul, eval_C] at this
      exact sub_eq_zero.1 this
    have w741467 : f.eval a ≠ 0 := by
      intro h0
      have h1 : X - C a ∣ f := dvd_iff_isRoot.2 h0
      have h2 : X - C a ∣ g := dvd_iff_isRoot.2 (by rw [IsRoot, hga, h0, mul_zero])
      exact not_isUnit_X_sub_C a (hfg.isUnit_of_dvd' h1 h2)
    rw [v455516, if_neg w741467, hga, mul_div_cancel_right₀ _ w741467]

private theorem w203416 {f g : k[X]} (hfg : IsCoprime f g) (hL : 1 ≤ w555703 f g) (v : OnePoint k) :
    w465446 v f g ≠ 0 := by
  induction v with
  | infty =>
    simp only [w465446, OnePoint.elim_infty]
    rintro rfl
    have hg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hfg)
    simp [w555703, hg] at hL
  | coe a =>
    simp only [w465446, OnePoint.elim_some]
    intro h0
    have hg : g = C a * f := sub_eq_zero.1 h0
    rw [hg] at hfg hL
    have hf : f.natDegree = 0 :=
      natDegree_eq_zero_of_isUnit (hfg.isUnit_of_dvd' dvd_rfl (dvd_mul_left f (C a)))
    have hCf : (C a * f).natDegree ≤ f.natDegree := natDegree_C_mul_le a f
    unfold w555703 at hL
    omega

private theorem w917921 {f g : k[X]} (hfg : IsCoprime f g) {v w : OnePoint k}
    (w573381 : w465446 v f g = 0) (hw : w465446 w f g = 0) : v = w := by
  have hnz : ¬(f = 0 ∧ g = 0) := by
    rintro ⟨rfl, rfl⟩
    exact not_isCoprime_zero_zero hfg
  induction v with
  | infty =>
    induction w with
    | infty => rfl
    | coe b =>
      simp only [w465446, OnePoint.elim_infty, OnePoint.elim_some] at w573381 hw
      rw [w573381, mul_zero, sub_zero] at hw
      exact absurd ⟨w573381, hw⟩ hnz
  | coe a =>
    induction w with
    | infty =>
      simp only [w465446, OnePoint.elim_infty, OnePoint.elim_some] at w573381 hw
      rw [hw, mul_zero, sub_zero] at w573381
      exact absurd ⟨hw, w573381⟩ hnz
    | coe b =>
      simp only [w465446, OnePoint.elim_some] at w573381 hw
      by_contra hab
      have hab' : a - b ≠ 0 := sub_ne_zero.2 fun h => hab (by rw [h])
      have h1 : C (a - b) * f = 0 := by rw [C_sub]; linear_combination hw - w573381
      have hf : f = 0 := (mul_eq_zero.1 h1).resolve_left (by rwa [C_eq_zero])
      rw [hf, mul_zero, sub_zero] at w573381
      exact hnz ⟨hf, w573381⟩

private theorem w673848 {f g : k[X]} (hL : w555703 f g = 0) (v : OnePoint k) :
    w698702 v 0 (w465446 v f g) = 0 := by
  induction v with
  | infty => simp [w698702, w465446]
  | coe a =>
    simp only [w698702, w465446, OnePoint.elim_some]
    have hf : f.natDegree = 0 := by unfold w555703 at hL; omega
    have hg : g.natDegree = 0 := by unfold w555703 at hL; omega
    rw [eq_C_of_natDegree_eq_zero hf, eq_C_of_natDegree_eq_zero hg, ← C_mul, ← C_sub]
    exact rootMultiplicity_C _ _

end w167842

theorem v074849 (N : Finset (OnePoint k)) (hN : N.card = 3) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) (w286148 : ∀ v ∈ N, ∀ w ∈ N, v ≠ w → d < e v + e w) :
    ∃ f g : k[X], IsCoprime f g ∧ 1 ≤ w555703 f g ∧ w555703 f g ≤ d ∧ ∃ c : OnePoint k → ℕ,
      ∑ v ∈ N, c v ≤ d - w555703 f g ∧ ∀ v ∈ N, w465446 v f g ≠ 0 ∧
        (c v < e v → w689577 f g v = v ∧ e v - c v ≤ w698702 v (w555703 f g) (w465446 v f g)) := by
  classical
  obtain ⟨F, G, hFG, w995398, w779249, hc⟩ := w167842.w149267 N e d hsum
  have hgcd : gcd F G ≠ 0 := fun h0 => hFG ((gcd_eq_zero_iff F G).1 h0)
  obtain ⟨h, f, g, hh, hF, hG, hfg⟩ :
      ∃ h f g : k[X], h ≠ 0 ∧ F = h * f ∧ G = h * g ∧ IsCoprime f g :=
    ⟨gcd F G, F / gcd F G, G / gcd F G, hgcd,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_left F G)).symm,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_right F G)).symm,
      isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hgcd⟩
  have w795580 : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → p ≠ 0 →
      h.natDegree + p.natDegree ≤ d := by
    intro P p hP w513159 hp
    rw [hP, natDegree_mul hh hp] at w513159
    exact w513159
  have w061861 : h.natDegree ≤ d := by
    by_cases w029106 : f = 0
    · have hg0 : g ≠ 0 := fun hg0 => hFG ⟨by rw [hF, w029106, mul_zero], by rw [hG, hg0, mul_zero]⟩
      have := w795580 hG w779249 hg0
      omega
    · have := w795580 hF w995398 w029106
      omega
  have w237745 : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → h.natDegree + p.natDegree ≤ d := by
    intro P p hP w513159
    by_cases hp : p = 0
    · rw [hp, natDegree_zero]
      omega
    · exact w795580 hP w513159 hp
  have w718289 : h.natDegree + w555703 f g ≤ d := by
    have := w237745 hF w995398
    have := w237745 hG w779249
    unfold w555703
    omega
  have w925635 : ∀ v ∈ N, w465446 v f g ≠ 0 →
      e v - w698702 v (d - w555703 f g) h ≤ w698702 v (w555703 f g) (w465446 v f g) :=
    fun v w573381 w713276 => w167842.w996897 hh hF hG w995398 w718289 (hc v w573381) w713276
  have w687996 : ∑ v ∈ N, w698702 v (d - w555703 f g) h ≤ d - w555703 f g :=
    w167842.w423971 N (by omega)
  have w831488 : 1 ≤ w555703 f g := by
    by_contra w262360
    have w262360 : w555703 f g = 0 := by omega
    have w512847 : (N.filter fun v => w465446 v f g = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun v w573381 w hw =>
        w167842.w917921 hfg (Finset.mem_filter.1 w573381).2 (Finset.mem_filter.1 hw).2
    have hcard := Finset.card_filter_add_card_filter_not (s := N)
      (fun v => w465446 v f g = 0)
    obtain ⟨v, w573381, w, hw, hvw⟩ := Finset.one_lt_card.1
      (show 1 < (N.filter fun v => ¬w465446 v f g = 0).card by omega)
    rw [Finset.mem_filter] at w573381 hw
    have w000881 := w925635 v w573381.1 w573381.2
    have w865760 := w925635 w hw.1 hw.2
    rw [w262360, w167842.w673848 w262360] at w000881 w865760
    have hsub : ({v, w} : Finset (OnePoint k)) ⊆ N :=
      Finset.insert_subset w573381.1 (Finset.singleton_subset_iff.2 hw.1)
    have hvw' := Finset.sum_le_sum_of_subset (f := fun u => w698702 u (d - 0) h) hsub
    beta_reduce at hvw'
    rw [Finset.sum_pair hvw] at hvw'
    rw [w262360] at w687996
    have := w286148 v w573381.1 w hw.1 hvw
    omega
  refine ⟨f, g, hfg, w831488, by omega, fun v => w698702 v (d - w555703 f g) h, w687996, fun v w573381 => ?_⟩
  have w713276 := w167842.w203416 hfg w831488 v
  refine ⟨w713276, fun hlt => ?_⟩
  have hlt' : w698702 v (d - w555703 f g) h < e v := hlt
  have hle := w925635 v w573381 w713276
  exact ⟨w167842.w354358 hfg w713276 (by omega), hle⟩

end w920300.w209100
