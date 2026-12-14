module
public import P.M16532
public import P.M82411
public import P.M82382

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k : Type} [Field k]

theorem w892094 {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    Irreducible (G.map (algebraMap k[X] (RatFunc k))) :=
  (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 h

theorem w196164 {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : w523590 k K) (ξ υ : K), w309741 ξ υ G := by
  set f := G.map (algebraMap k[X] (RatFunc k))
  have hf := w892094 hm h
  have : Fact (Irreducible f) := ⟨hf⟩
  set ξ : AdjoinRoot f := algebraMap (RatFunc k) (AdjoinRoot f) RatFunc.X
  set υ : AdjoinRoot f := AdjoinRoot.root f
  have hinj : Function.Injective (algebraMap (RatFunc k) (AdjoinRoot f)) :=
    RingHom.injective (algebraMap (RatFunc k) (AdjoinRoot f))
  have hT : Transcendental k ξ := (transcendental_algebraMap_iff hinj).2 RatFunc.transcendental_X
  have hX : ∀ p : k[X], aeval ξ p = algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) := by
    intro p
    rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have w000881 : ∀ u : k[X][Y], aevalAeval ξ υ u = aeval υ (u.map (algebraMap k[X] (RatFunc k))) := by
    intro u
    induction u using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C,
        aevalAeval_Y, hX]
  have h0 : aevalAeval ξ υ G = 0 := by rw [w000881, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have htop : adjoin k {ξ, υ} = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    have hξ : ξ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have w202142 : υ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have w920755 : ∀ p : k[X], algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) ∈
        adjoin k {ξ, υ} := by
      intro p
      rw [← hX]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hξ n)
    have w775088 : ∀ r : RatFunc k, algebraMap (RatFunc k) (AdjoinRoot f) r ∈ adjoin k {ξ, υ} := by
      intro r
      rw [← RatFunc.num_div_denom r, map_div₀]
      exact div_mem (w920755 _) (w920755 _)
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (w775088 a) (pow_mem w202142 n)
  have hP : w309741 ξ υ G := w570765 hT hm h0 htop hf
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, ⟨⟨ξ, hT, hP.v245173⟩⟩, ξ, υ, hP⟩

theorem v088177.Core.irreducible {σ : v088177} {x : σ.w420227 → k} (h : v088177.Core x) (hk : w368040 k σ.w095456)
    (c : σ.Γ) : Irreducible (v088177.w399135 x c) := by
  have hn := w234588 σ
  refine w570697 (w024196 x c) (w724366 x c) (by omega)
    (fun j => ((w614655 x c).w568967 j).trans (Nat.sub_le _ _)) hk ?_
  intro u hY w815779 hdvd
  obtain ⟨a, rfl⟩ := w351353 hY w815779
  rw [w841900] at hdvd
  rw [(h.irred c).w003902 (w024196 x c) hdvd]
  simp

theorem v088177.Core.w973904 {σ : v088177} {x : σ.w420227 → k} (h : v088177.Core x) (hk : w368040 k σ.w095456) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : w523590 k K) (ξ υ : K),
      w309741 ξ υ (v088177.w197318 x) :=
  w196164 (v088177.w024196 x _) (h.irreducible hk _)

end w439130.w250134
