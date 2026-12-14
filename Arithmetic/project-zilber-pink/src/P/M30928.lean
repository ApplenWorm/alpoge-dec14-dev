module

public import P.M19143

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w403251
open w322504 v747052

section w961244
variable {K : Type} [Field K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w382674 (t : Matrix κ ι M.tov747052.w775052) :
    GaloisConnection (Sub.w499642 t : M.Sub ι → M.Sub κ) (Sub.w747238 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem w555705 (f : M.tov747052.w775052) {A F : M.Sub ι} (h : F ≤ Sub.w884235 f ⊥) :
    w553964 (A.v945542 f : M.Sub ι) + w553964 F ≤ w553964 (A ⊔ F) := by
  have h₁ := w193360 f (A ⊔ F)
  have h₂ := w367611.monotone ((Sub.w702029 f).monotone_l (le_sup_left : A ≤ A ⊔ F))
  have h₃ := w367611.monotone (le_inf le_sup_right h : F ≤ (A ⊔ F) ⊓ Sub.w884235 f ⊥)
  linarith

theorem w268034 (t : Matrix κ ι M.tov747052.w775052) (A : M.Sub ι) (B : M.Sub κ) :
    w553964 (A.w499642 t ⊔ B : M.Sub κ) - w553964 B = w553964 A - w553964 (A ⊓ B.w747238 t) := by
  have h := congrArg ENNReal.toReal (w924590.w624539 _ t A B)
  rwa [w377411, w377411, w919496.rel, w919496.rel, inf_eq_right.2 le_sup_right] at h

theorem w662961 (t : Matrix Unit ι M.tov747052.w775052) (U : M.Sub Unit) (i : ι) :
    U.v945542 (t () i) ≤ (U.pow ι).w499642 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.v998217.2 fun j => ?_, funext fun u => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simp only [Pi.single_eq_of_ne hj]
      exact U.1.zero_mem
  · rw [w442151, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
end w961244

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : w342987 dep)
  (t : w846893.v973332 dep → ℕ)

theorem w520833 (f : S.m.N.tov747052.w775052) :
    (S.v382616 t).v945542 f = Sub.v945542 (f * S.m.a.G.v780494 (S.v015092 t)) ⊤ :=
  (Sub.w135733 f _ ⊤).symm

theorem w881717 {a : w846893.v174850 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.w856897) :
    w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334) ≤
      w553964 (((S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1))).v945542
        (S.m.a.G.v780494 (S.v015092 (t + a)))) := by
  rw [← Sub.w135733, w520833, S.w736188, ← w520833]
  have h₁ := w193360 (S.h.μ (MvPolynomial.monomial a 1)) (S.v382616 t)
  have h₂ := w367611.monotone (inf_le_inf_left (S.v382616 t) (S.w187603 h))
  linarith

theorem w482369 (𝒜 : Finset (w846893.v174850 dep))
    (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.w856897) :
    𝒜.card * (w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334)) ≤
      w553964 (𝒜.sup fun a => (S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (w846893.v818239 S.p) with
  | empty => simp [w629957]
  | x_2 => infer_instance
  | insert a 𝒜 ha w159613 ih =>
    simp only [Finset.sup_insert]
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add_one, add_one_mul]
    refine le_trans ?_ (w555705 (S.m.a.G.v780494 (S.v015092 (t + a))) (Finset.sup_le fun a' ha' =>
      (Sub.w702029 _ _ _).1 (by rw [← Sub.w135733, w520833,
        S.w602493 (by rintro rfl; exact ha ha') (w159613 a' ha') t, Sub.w661116])))
    linarith [w881717 S t (h a (by simp)), ih fun b hb => h b (by simp [hb])]

theorem w477298 (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : w846893.v174850 dep}
    (ha : w846893.w935783 S.p 1 a <
      S.P.N - 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ) :
    (S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.v121055 {d | ∑ β, S.w726233 d β < S.P.N - 2 * Fintype.card (w846893.v973332 dep)} := by
  refine (S.w483318 a t).trans (S.m.a.G.w020777 fun d ⟨s, hs, hd⟩ _ => ?_)
  have hsum : ∑ β, S.w726233 d β ≤ ∑ β, (3 * S.P.Δ + (s β : ℝ) / (S.p : ℝ) ^ β.1.2 + 1) :=
    Finset.sum_le_sum fun β _ => by
      have h₁ := ((S.w101330.1 hd) β).2
      have h₂ := (div_le_one (by linarith [v523752 S β])).2 (v523752 S β)
      rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
      linarith [ht β]
  simp only [Finset.sum_add_distrib, ← w748904, hs 1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hb : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep) := Nat.cast_nonneg _
  show _ < _
  nlinarith [mul_nonneg hb (sub_nonneg.2 S.w360961)]

theorem w992944 (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0
      (S.P.N - 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ)).ncard *
        (w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334)) + w553964 (S.m.lift (S.X.v129527 S.P)) ≤
      w553964 (((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift (S.X.v129527 S.P) : S.m.N.Sub Unit) := by
  classical
  set N' := S.P.N - 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ
  have hN : N' ≤ S.P.N := by
    nlinarith [S.w360961, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep))]
  have fin := w181864 (fun β => v523752 S β) 0 0 N'
  have low : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.w856897 := fun a ha β => by
    have h₁ : (a β : ℝ) / (S.p : ℝ) ^ β.1.2 ≤ _ := (w810282 _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    have h₂ : S.P.N ≤ (S.w856897 : ℝ) := Nat.le_ceil _
    have hp := v523752 S β
    rw [div_le_iff₀ (by linarith)] at h₁
    exact_mod_cast (show (a β : ℝ) ≤ (S.p : ℝ) ^ β.1.2 * S.w856897 by nlinarith)
  have deg := fun a (ha : a ∈ fin.toFinset) => w241452.1 (fin.mem_toFinset.1 ha)
  set F := fin.toFinset.sup fun a => (S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.v382616 t).pow _).w499642 S.v494687 := Finset.sup_le fun a ha =>
    w662961 S.v494687 _ ⟨a, (deg a ha).trans_le hN⟩
  have meet := le_bot_iff.1 ((inf_le_inf (Finset.sup_le fun a ha => w477298 S t ht (deg a ha))
    S.w590059).trans ((S.m.a.G.v838377 _ _).symm.le.trans ((S.m.a.G.w020777 fun d h _ => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      exact (h.2.not_gt h.1).elim).trans S.m.a.G.v538152.le)))
  have h₁ := w863387 F (S.m.lift (S.X.v129527 S.P))
  have h₂ := w367611.monotone (sup_le_sup_right inside (S.m.lift (S.X.v129527 S.P)))
  have h₃ := w482369 S t _ low
  rw [meet, w629957] at h₁
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end w357961.w560388.w779380.w403251
