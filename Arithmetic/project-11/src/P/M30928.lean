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
  rw [w193360 f (A ⊔ F)]
  exact add_le_add (w367611.monotone ((Sub.w702029 f).monotone_l le_sup_left))
    (w367611.monotone (le_inf le_sup_right h))

theorem w268034 (t : Matrix κ ι M.tov747052.w775052) (A : M.Sub ι) (B : M.Sub κ) :
    w553964 (A.w499642 t ⊔ B : M.Sub κ) - w553964 B = w553964 A - w553964 (A ⊓ B.w747238 t) := by
  have h := congrArg ENNReal.toReal (M.w624539 t A B)
  rw [w377411, w377411, w919496.rel, w919496.rel, inf_eq_right.2 le_sup_right] at h
  exact h

theorem w662961 (t : Matrix Unit ι M.tov747052.w775052) (U : M.Sub Unit) (i : ι) :
    U.v945542 (t () i) ≤ (U.pow ι).w499642 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.v998217.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [w442151, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end w961244

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : w342987 dep) (t : w846893.v973332 dep → ℕ)

theorem w520833 (f : S.m.N.tov747052.w775052) :
    (S.v382616 t).v945542 f = Sub.v945542 (f * S.m.a.G.v780494 (S.v015092 t)) ⊤ := (Sub.w135733 _ _ _).symm

theorem w881717 {a : w846893.v174850 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.w856897) :
    w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334) ≤
      w553964 (((S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1))).v945542 (S.m.a.G.v780494 (S.v015092 (t + a)))) := by
  rw [← Sub.w135733, w520833, S.w736188, ← w520833]
  have h₁ := w193360 (S.h.μ (MvPolynomial.monomial a 1)) (S.v382616 t)
  have h₂ := w367611.monotone (inf_le_inf_left (S.v382616 t) (S.w187603 h))
  linarith

theorem w482369 (𝒜 : Finset (w846893.v174850 dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.w856897) :
    𝒜.card * (w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334)) ≤
      w553964 (𝒜.sup fun a => (S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (w846893.v818239 (dep := dep) S.p) with
  | empty => simp [w629957]
  | insert a s w994966 w159613 ih =>
    have kill : (s.sup fun a' => (S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.w884235 (S.m.a.G.v780494 (S.v015092 (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.w702029 _ _ _).1 <| by
      rw [← Sub.w135733, w520833, S.w602493 (ne_of_mem_of_not_mem ha' w994966) (w159613 a' ha'), Sub.w661116]
    have h₁ := w555705 (A := (S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := w881717 S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem w994966, Nat.cast_succ]
    linarith

theorem w477298 (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : w846893.v174850 dep}
    (ha : w846893.w935783 S.p 1 a < S.P.N - 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ) :
    (S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.v121055 {d | ∑ β, S.w726233 d β < S.P.N - 2 * Fintype.card (w846893.v973332 dep)} := by
  refine (S.w483318 a t).trans (S.m.a.G.w020777 ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.w726233 d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.w101330.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (v523752 S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← w748904, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (w846893.v973332 dep) : ℝ) * 8 ≤ Fintype.card (w846893.v973332 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.w360961 (Nat.cast_nonneg _)
  have w055743 : (0 : ℝ) ≤ Fintype.card (w846893.v973332 dep) := Nat.cast_nonneg _
  show ∑ β, S.w726233 d β < _
  linarith

theorem w992944 (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ)).ncard *
        (w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334)) + w553964 (S.m.lift (S.X.v129527 S.P)) ≤
      w553964 (((S.v382616 t).pow _).w499642 S.v494687 ⊔ S.m.lift (S.X.v129527 S.P) : S.m.N.Sub Unit) := by
  have fin := w181864 (v523752 S) 0 0 (S.P.N - 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ)
  have w721853 : 0 ≤ 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ := by have := S.w360961; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.w856897 := fun a ha β => by
    have h₁ := (w810282 _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (v523752 S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ ≤ S.w856897 := (sub_le_self _ w721853).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (v523752 S β)))
  have lead := w482369 S t _ small
  set F := fin.toFinset.sup fun a => (S.v382616 t).v945542 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.v382616 t).pow _).w499642 S.v494687 := Finset.sup_le fun a ha =>
    w662961 S.v494687 _ ⟨a, (w241452.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have w305471 := Finset.sup_le fun a ha => w477298 S t ht (w241452.1 (fin.mem_toFinset.1 ha))
  have w560302 : F ⊓ S.m.lift (S.X.v129527 S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf w305471 S.w590059).trans ?_
    rw [← w420888.v838377, ← S.m.a.G.v538152]
    exact S.m.a.G.w020777 fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := w863387 F (S.m.lift (S.X.v129527 S.P))
  have mono := w367611.monotone (sup_le_sup_right inside (S.m.lift (S.X.v129527 S.P)))
  rw [w560302, w629957] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end w357961.w560388.w779380.w403251
