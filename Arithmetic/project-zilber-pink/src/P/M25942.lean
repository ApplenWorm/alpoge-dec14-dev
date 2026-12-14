module

public import P.M06566
import P.M50951
import P.M50206

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

private theorem w103737 {L : Type*} [w694147 L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (w512847 : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have w106164 : V ⊓ (Y ⊔ V') ≤ Y :=
    (inf_le_inf_left V (sup_le (hY.le.trans (sup_le_sup_left inf_le_right _))
      le_sup_right)).trans (by
      rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, inf_comm V', hV.inf_eq_bot, sup_bot_eq]
      exact inf_le_left)
  have e₁ := w919496.w391512 (E ⊓ (Y ⊔ V' ⊔ T)) (Y ⊔ V')
  rw [inf_assoc, inf_eq_right.2 (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)] at e₁
  linarith [w919496.w391512 (Y ⊔ V') T, w694147.w919790 ((Y ⊔ V') ⊓ T),
    w919496.w472769 (inf_le_inf_left E w512847),
    w919496.w472769 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans w106164) : E ⊓ (Y ⊔ V') ≤ E ⊓ Y),
    w919496.w472769 (sup_le inf_le_right le_sup_left : E ⊓ (Y ⊔ V' ⊔ T) ⊔ (Y ⊔ V') ≤ Y ⊔ V' ⊔ T)]
section w237707
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w416544 {g : M.tov747052.w775052} {f : Polynomial K} (hf : f.coeff 0 = 1)
    {n : ℕ} {A : M.Sub Unit} (hA : A ≤ Sub.w884235 (g ^ n) ⊥) :
    w553964 (A.v945542 (Polynomial.aeval g f) : M.Sub Unit) = w553964 A := by
  obtain ⟨Q, H, hp⟩ := ((Polynomial.irreducible_X (R := K)).coprime_iff_not_dvd.2
    (by rw [Polynomial.X_dvd_iff, hf]; exact one_ne_zero)).pow_left (m := n)
  have e := congrArg (Polynomial.aeval g) hp
  simp only [map_add, map_mul, map_one, Polynomial.aeval_X_pow] at e
  refine le_antisymm (w322504.w047163 _ _)
    ((w168669 ?_).trans (w322504.w047163 (Polynomial.aeval g H) _))
  rw [← Sub.w135733]
  nth_rw 1 [← Sub.w830938 A, ← e]
  refine (Sub.w588601 _ _ A).trans (sup_le ?_ le_rfl)
  rw [Sub.w135733]
  exact ((Sub.w316784 _ ((Sub.w702029 _).l_le hA)).trans (Sub.w257148 _).le).trans bot_le
private theorem w416304 {g : M.tov747052.w775052} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.w884235 (g ^ n) ⊥) (h : ∀ i ≤ n, A.v945542 (g ^ i) ≤ B) :
    A.v945542 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.w962122 fun i _ => (Sub.w245241 _ _ _).trans ?_
  rcases le_or_gt i n with hi | hi
  · exact h i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [add_comm, pow_add, Sub.w135733]
  exact (Sub.w316784 _ ((Sub.w702029 _).l_le hA)).trans ((Sub.w257148 _).trans_le bot_le)
end w237707

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace w342987
variable (S : w342987 dep)

private theorem w160482 : (S.w856897 : ℝ) < S.P.N + 1 := by
  exact Nat.ceil_lt_add_one S.w161285.le
private theorem w265841 : 8 ≤ S.P.N := by
  have := S.w360961
  rw [S.ok.w339360] at this
  nlinarith [S.ok.w421817, S.w161285,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep))]
private theorem w895583 (c : ℝ) :
    MeasurableSet (S.P.w682062 ∩ {ω | ∀ β' : w846893.v973332 dep, S.P.y ω β' ≤ c}) := by
  refine S.P.w041753.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le ((measurable_pi_apply β).comp S.P.w880542) measurable_const
private theorem w065543 {ω : v080436 (w846893.v973332 dep)} (h : ω ∈ S.P.w682062)
    (β : w846893.v973332 dep) : 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have := (h.1 β).2
  unfold w340883 at this
  exact ⟨(h.2 β).1, by unfold w478944.y; linarith⟩
private theorem w971354 (β : w846893.v973332 dep) :
    w553964 (S.X.C.cell (S.P.w682062 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.w856897 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.w856897)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep))) := by
  have hN := S.w265841
  have hn := S.w160482
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.w856897 - 2) _ S.P.s (S.w895583 _) S.ok.w356112
    fun ω h => ?_).trans ?_
  · obtain ⟨hR, hy⟩ := h
    have hx := S.w065543 hR β
    have hk : (1 : ℝ) ≤ w957165 dep β + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have e : (w957165 dep β * (ω β).1 + (ω β).2 : ℝ) / (w957165 dep β + 1) +
        (S.P.A + S.P.Δ) / (w957165 dep β + 1) = (ω β).1 + ((ω β).2 + S.P.y ω β) / (w957165 dep β + 1) := by
      unfold w478944.y
      field_simp
      ring
    have := div_le_self (a := (ω β).2 + S.P.y ω β) (by linarith) hk
    have w590547 : S.P.y ω β = S.P.A + S.P.Δ - (ω β).1 := rfl
    exact ⟨by linarith [hy β], by linarith [hy β, S.ok.w938749 β]⟩
  have hf := (abs_le.1 (S.ok.w543108 (Set.Icc 0 fun _ => 3 * S.P.N) measurableSet_Icc fun x hx β =>
    ⟨hx.1 β, (hx.2 β).trans (by linarith : 3 * S.P.N ≤ 4 * S.P.N)⟩)).2
  rw [measureReal_def (μ := volume), Real.volume_Icc_pi_toReal fun _ => by simp; linarith] at hf
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ] at hf
  rw [S.X.law]
  refine (mul_le_mul_of_nonneg_left
    (measureReal_mono (s₂ := S.P.w040854 (Set.Icc 0 fun _ => 3 * S.P.N)) fun ω h =>
      ⟨h.1.1, fun β => (S.w065543 h.1 β).1, fun β => show (ω β).2 ≤ 3 * S.P.N by
        linarith [(S.w065543 h.1 β).2, h.2 β]⟩) (Real.exp_pos _).le).trans ?_
  have hε : 10 * (Fintype.card (w846893.v973332 dep) : ℝ) * S.P.ε ≤ 1 := by
    nlinarith [S.ok.w421817, S.ok.ε_pos]
  nlinarith [mul_le_mul_of_nonneg_right hε (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _ :
    0 ≤ (3 * S.P.N) ^ Fintype.card (w846893.v973332 dep))), S.ok.r_pos, S.ok.small,
    Real.exp_pos (-S.P.s ^ 2 / (4 * S.κ))]
theorem w050165 (β : w846893.v973332 dep) :
    w553964 (S.m.lift (S.X.C.cell (S.P.w682062 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.w856897 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.w856897))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  have hE := S.w895583 (2 * S.w856897 + 2)
  have hT : MeasurableSet {ω : v080436 (w846893.v973332 dep) | ∃ β', S.P.R ≤ (ω β').2} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have hG : MeasurableSet
      (Set.univ.pi fun _ : w846893.v973332 dep => Set.Ico S.P.A (S.P.A + S.P.Δ)) :=
    .univ_pi fun _ => measurableSet_Ico
  have hV := w110173 hG
  have hD := (S.P.w352401 (B := w846893.v973332 dep)).diff S.P.w041753
  have w802460 : S.X.C.cell _ ≤ S.X.M S.P := S.X.C.w872841 hE S.P.w352401
    (HasSubset.Subset.eventuallyLE fun ω h β' => ⟨(h.1.1 β').1, (h.1.2 β').1⟩)
  have hK : S.X.v436134 S.P ≤ S.X.M S.P :=
    S.X.C.w872841 hD S.P.w352401 Set.sdiff_subset.eventuallyLE
  rw [← S.m.w895121 (S.X.C.cell _), inf_eq_left.2 w802460, ← S.m.w895121 (S.X.Y _ _ _ _),
    ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.w459166 _).trans ?_
  rw [inf_eq_left.2 (inf_le_left.trans (sup_le w802460 hK)),
    inf_eq_right.2 (le_inf le_sup_right le_sup_right), sup_comm (S.X.C.cell _),
    sup_inf_assoc_of_le _ le_sup_right, sub_add_eq_add_sub, sub_le_iff_le_add]
  refine (add_le_add ((w617414 _ _).trans (add_le_add le_rfl ((w103737
    (S.X.C.w966704 hV) (S.X.w402734 β _ _ hG)
    (S.X.C.w872841 hE hV (HasSubset.Subset.eventuallyLE fun ω h β' _ => h.1.1 β'))
    (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
      ((S.X.C.w872841 hD (hV.compl.union hT) (HasSubset.Subset.eventuallyLE fun ω ⟨hM, hg⟩ =>
        (em _).elim Or.inr fun hR => Or.inl fun w573381 => hg ⟨fun β' => w573381 β' (Set.mem_univ _),
          fun β' => ⟨(hM β').2, not_le.1 fun h => hR ⟨β', h⟩⟩⟩)).trans
      ((S.X.C.w816944 _ _ hV.compl hT).trans_le
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right))))).trans
    (add_le_add (S.w971354 β)
      ((S.X.C.w950659 _ hT).trans_le (S.X.law ▸ S.ok.tail)))))) le_rfl).trans ?_
  linarith [mul_nonneg (sq_nonneg S.P.ε) (mul_pos S.ok.r_pos
    (pow_pos (by linarith [S.w360961] : (0 : ℝ) < S.P.Δ) (Fintype.card (w846893.v973332 dep)))).le]

private theorem w543982 (β : w846893.v973332 dep) (i : ℕ)
    {H H' : Set (w846893.v973332 dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.w726233 d' β = S.w726233 d β + i → (∀ β' ≠ β, S.w726233 d' β' = S.w726233 d β') → d' ∈ H') :
    (S.m.a.G.v121055 H).v945542 (S.w219439 β ^ i) ≤ S.m.a.G.v121055 H' := by
  have hm := S.w066179 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [w342987.w219439, ← pow_mul, ← map_pow, MvPolynomial.X_pow_eq_monomial]
  refine (S.m.a.G.w651474
    (φ := fun d => d + S.p ^ S.w396367 • ⇑(Finsupp.single β (S.p ^ β.1.2 * i)))
    (fun d => by rw [mul_assoc, hm d, ← mul_assoc, S.m.a.G.idem]) H).trans (S.m.a.G.w020777 ?_)
  rintro _ ⟨d, hd, rfl⟩ -
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.w396367 + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  refine h d hd _ ?_ fun β' hb => ?_
  · simp only [w342987.w726233, w779380.w726233, w957165, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same]
    rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← mul_assoc, ← pow_add, mul_div_cancel_left₀ _ hp.ne']
  · simp [w342987.w726233, w779380.w726233, Finsupp.single_apply, Ne.symm hb]
private theorem w893205 : S.m.a.G.v121055 {d | ∀ β', S.w726233 d β' ≤ 2 * S.w856897} ≤
    S.m.lift (S.X.C.cell (S.P.w682062 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.w856897 + 2})) := by
  refine S.m.a.G.v796781 fun d hd => (S.m.w389415 d).trans (S.m.mono (S.X.C.w872841 ?_
    (S.w895583 _) (HasSubset.Subset.eventuallyLE fun ω ⟨h, hy⟩ =>
      ⟨h, fun β' => by linarith [(abs_le.1 (hy β')).2, hd β']⟩)))
  refine S.P.w041753.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp S.P.w880542).sub_const _).abs) measurable_const
private theorem w702320 (β : w846893.v973332 dep) {J : S.m.N.tov747052.w775052}
    (w513829 : J ∈ w846893.w189907 S.p (w646443 S.p) (dep := w846893.w088082 dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.w396367 + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.v121055 {d | S.w726233 d β ≤ S.w856897}).v945542
      (w165243 S.m.a.T (w846893.w664217 S.p (w646443 S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0
        (S.P.A + S.P.Δ - 5 - S.w856897)) := by
  have hc : w344779 {β} = (Pi.single β 1 : w846893.v973332 dep → ℝ≥0) := by
    ext β'
    by_cases h : β' = β <;> simp [w344779, Pi.single_apply, h]
  rw [Sub.w135733, ← hc]
  refine (Sub.w316784 _ (S.w523429 w513829 _)).trans (S.m.a.G.w712659 fun d hd => ?_)
  obtain ⟨d', hd', w, ⟨hw, -⟩, rfl⟩ := hd
  refine S.m.move _ {β} _ _ ?_
  simp only [Finset.sum_singleton, Set.mem_ofPred_eq, w342987.w726233, w779380.w726233, w957165, Pi.add_apply,
    Nat.cast_add, add_div] at hd' ⊢
  linarith [(div_le_iff₀ (pow_pos (Nat.cast_pos.2 S.hp.out.pos) (S.w396367 + β.1.2))).2
    (by exact_mod_cast hw : (w β : ℝ) ≤ 2 * _)]
theorem v846113 (β : w846893.v973332 dep) :
    w553964 (Sub.w884235 (S.w219439 β ^ S.w856897) ⊥ ⊓
      S.m.a.G.v121055 {d | S.w726233 d β ≤ S.w856897 ∧ ∀ β', S.w726233 d β' ≤ 2 * S.w856897}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  obtain ⟨J, w513829, f, hf, e⟩ := S.h.lift.top β
  rw [← w416544 hf inf_le_left]
  refine le_trans (w168669 (le_inf (w416304 f inf_le_left fun i hi =>
    ((Sub.w316784 _ inf_le_right).trans (S.w543982 β i
      (H' := {d | ∀ β', S.w726233 d β' ≤ 2 * S.w856897}) fun d hd d' e₁ e₂ β' => ?_)).trans S.w893205)
    ?_)) (S.w050165 β)
  · by_cases hb : β' = β
    · subst hb
      linarith [hd.1, (Nat.cast_le.2 hi : (i : ℝ) ≤ S.w856897)]
    · exact (e₂ β' hb).trans_le (hd.2 β')
  · erw [← e]
    exact (Sub.w316784 _ (inf_le_right.trans (S.m.a.G.w020777 fun d hd _ => hd.1))).trans
      (S.w702320 β w513829)
private theorem w118637 (T : Finset (w846893.v973332 dep)) :
    w553964 (Sub.w884235 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.w856897))) ⊥ ⊓
      S.m.a.G.v121055 {d | (∀ β ∈ T, S.w726233 d β ≤ S.w856897) ∧ ∀ β, S.w726233 d β ≤ 2 * S.w856897}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep))) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact (w168669 ((Sub.w830938 _).symm.trans_le ((Sub.w702029 1).l_le inf_le_left))).trans
      w629957.le
  | insert β T hβ ih =>
    rw [Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul, w193360 (S.w219439 β ^ S.w856897)]
    refine add_le_add (ih.trans' (w168669 (le_inf ((Sub.w702029 _).le_u ?_)
      ((Sub.w316784 _ inf_le_right).trans
        (S.w543982 β S.w856897 fun d hd d' e₁ e₂ => ⟨fun β' hb' => ?_, fun β' => ?_⟩)))))
      ((S.v846113 β).trans' (w168669 (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.w020777 fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))))))
    · rw [← Sub.w135733, w342987.w219439, ← pow_mul, ← map_pow, ← map_mul,
        ← mul_comm (MvPolynomial.X β ^ _),
        ← Finset.prod_insert (f := fun β' => MvPolynomial.X β' ^ (S.p ^ β'.1.2 * S.w856897)) hβ]
      exact (Sub.w702029 _).l_le inf_le_left
    · rw [e₂ β' (ne_of_mem_of_not_mem hb' hβ)]
      exact hd.1 β' (Finset.mem_insert_of_mem hb')
    · by_cases hb : β' = β
      · subst hb
        linarith [hd.1 β' (Finset.mem_insert_self _ _)]
      · exact (e₂ β' hb).trans_le (hd.2 β')
theorem kernel : w553964 (S.v569334 ⊓ S.m.a.G.v121055 {d | ∀ β, S.w726233 d β ≤ S.w856897}) ≤
    5 * Fintype.card (w846893.v973332 dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  refine le_trans ?_ ((S.w118637 Finset.univ).trans_eq (by rw [Finset.card_univ]; ring))
  exact w168669 (inf_le_inf_left _ (S.m.a.G.w020777 fun d hd _ =>
    ⟨fun β _ => hd β, fun β => by linarith [hd β, (Nat.cast_nonneg S.w856897 : (0 : ℝ) ≤ S.w856897)]⟩))
end w342987

end w357961.w560388.w779380
