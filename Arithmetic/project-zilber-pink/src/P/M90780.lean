module
public import P.M88450
public import P.M70105
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

theorem w845121 {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (w477261 : Submodule.span K (Set.range v) = ⊤) :
    ∃ γ : κ → L, ∀ u : κ → K, ∑ j, u j • v (γ j) = 0 → u = 0 := by
  classical
  obtain ⟨t, ht, w082701, hti⟩ := exists_linearIndependent K (Set.range v)
  let B := Module.Basis.mk hti (by rw [Subtype.range_coe, w082701, w477261])
  let _ := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card κ = Fintype.card t := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ t := Fintype.equivOfCardEq hcard
  choose γ hγ using fun j => ht (e j).2
  refine ⟨γ, fun u hu => funext fun j => Fintype.linearIndependent_iff.1 (hti.comp e e.injective) u ?_ j⟩
  simpa only [Function.comp_apply, ← hγ] using hu

theorem w773482 {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (w477261 : Submodule.span K (Set.range v) ≠ ⊤) :
    ∃ a : κ → K, a ≠ 0 ∧ ∀ l, ∑ i, a i * v l i = 0 := by
  classical
  obtain ⟨f, w029106, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 w477261) inferInstance
  let a : κ → K := fun i => f fun j => if i = j then 1 else 0
  have w741467 : ∀ u : κ → K, f u = ∑ i, a i * u i := fun u => by
    rw [LinearMap.pi_apply_eq_sum_univ f u]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨a, fun ha0 => w029106 (LinearMap.ext fun u => ?_), fun l => ?_⟩
  · rw [w741467 u, ha0]
    simp
  · rw [← w741467]
    have hm : f (v l) ∈ (Submodule.span K (Set.range v)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨l, rfl⟩)
    rwa [hf, Submodule.mem_bot] at hm

theorem w842309 {κ L : Type} [Fintype κ] (w : κ → L → w034115 g)
    (h : ∀ y : w144373 g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l, ∑ i, c i * (w i l).1 y = 0) :
    ∃ q : κ → w034115 g, q ≠ 0 ∧ ∀ l, ∑ i, q i * w i l = 0 := by
  classical
  have inj : Function.Injective (algebraMap (w034115 g) (FractionRing (w034115 g))) :=
    IsFractionRing.injective _ _
  by_cases w477261 : Submodule.span (FractionRing (w034115 g))
      (Set.range fun l i => algebraMap (w034115 g) (FractionRing (w034115 g)) (w i l)) = ⊤
  · exfalso
    obtain ⟨γ, hγ⟩ := w845121 _ w477261
    let A : Matrix κ κ (w034115 g) := Matrix.of fun i j => w i (γ j)
    have hA : A.det ≠ 0 := by
      intro h0
      obtain ⟨u, hu0, w020695⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hsum : ∑ j, algebraMap (w034115 g) (FractionRing (w034115 g)) (u j) •
          (fun i => algebraMap (w034115 g) (FractionRing (w034115 g)) (w i (γ j))) = 0 := by
        funext i
        have hi := congrArg (algebraMap (w034115 g) (FractionRing (w034115 g))) (congrFun w020695 i)
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, map_sum, map_mul,
          map_zero] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hi]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hu := hγ _ hsum
      refine hu0 (funext fun j => inj ?_)
      rw [Pi.zero_apply, map_zero]
      exact congrFun hu j
    obtain ⟨y, hy⟩ : ∃ y : w144373 g, A.det.1 y ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hA (Subtype.ext ?_)
      funext y
      rw [hno y]
      rfl
    obtain ⟨c, hc, w005232⟩ := h y
    have w557112 : (A.map fun f => f.1 y).det = 0 := by
      refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hc, funext fun j => ?_⟩
      simpa [Matrix.vecMul, dotProduct, A] using w005232 (γ j)
    have hy' : A.det.1 y = (A.map fun f => f.1 y).det := by
      have := AlgHom.map_det (w999892.v080867 y) A
      rw [AlgHom.mapMatrix_apply] at this
      exact this
    exact hy (hy'.trans w557112)
  · obtain ⟨a, ha, hrel⟩ := w773482 _ w477261
    have w881007 : ∀ l, ∑ i, a i * algebraMap (w034115 g) (FractionRing (w034115 g)) (w i l) = 0 := hrel
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (w034115 g)) Finset.univ a
    choose q hq using fun i => hb i (Finset.mem_univ i)
    have w055743 : algebraMap (w034115 g) (FractionRing (w034115 g)) (b : w034115 g) ≠ 0 :=
      (map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero b)
    refine ⟨q, fun w190203 => ha (funext fun i => ?_), fun l => inj ?_⟩
    · have w751579 := hq i
      rw [w190203, Pi.zero_apply, map_zero, Algebra.smul_def] at w751579
      exact (mul_eq_zero.1 w751579.symm).resolve_left w055743
    · rw [map_sum, map_zero]
      simp only [map_mul, hq, Algebra.smul_def, mul_assoc]
      rw [← Finset.mul_sum, w881007 l, mul_zero]

theorem w952239 {κ : Type} [Fintype κ] (l : List (Fin g)) (a : κ → w034115 g)
    (G : κ → w722280 g) :
    l.foldr (fun j G => w658798 j G) (∑ i, w874333 g (a i) * G i) =
      ∑ i, w874333 g (a i) * l.foldr (fun j G => w658798 j G) (G i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, ih, map_sum, Derivation.leibniz, w230128, mul_zero,
      add_zero, smul_eq_mul]

theorem w371735 {G : w722280 g} {y : w594081 g → ℂ}
    (hG : ∀ x : w162124 g, (fun s => x.1 (.inl s)) = y → G.1 x = 0) (j : Fin g) (x : w162124 g)
    (hx : (fun s => x.1 (.inl s)) = y) : (w658798 j G).1 x = 0 := by
  have hl : ∀ t : ℂ, (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : w314970 g → ℂ) (.inl s)) =
      fun s => x.1 (.inl s) := fun t => funext fun s => by simp
  have hmem : ∀ t : ℂ, x.1 + t • Pi.single (.inr (some j)) 1 ∈ w162124 g := fun t => by
    show (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : w314970 g → ℂ) (.inl s)) ∈ w144373 g
    rw [hl]
    exact x.2
  have hD : (w999892.w459871 (w162124 g) (Pi.single (.inr (some j)) 1) G).1 x = 0 := by
    refine w999892.w521372 _ G (F := w999892.v973109 G)
      (fun z => (w999892.w748008 G z).symm) x ?_
    have hc : (fun t : ℂ => w999892.v973109 G (x.1 + t • Pi.single (.inr (some j)) 1)) = fun _ => 0 := by
      funext t
      rw [show x.1 + t • Pi.single (.inr (some j)) 1 = (⟨_, hmem t⟩ : w162124 g).1 from rfl,
        w999892.w748008]
      refine hG _ ?_
      rw [← hx]
      exact hl t
    rw [hc]
    exact hasDerivAt_const _ _
  show (2 * Real.pi * I : ℂ)⁻¹ * (w999892.w459871 (w162124 g) (Pi.single (.inr (some j)) 1) G).1 x = 0
  rw [hD, mul_zero]

theorem w665513 {M m : ℕ} (β : Fin m → w935068 g M) (x : w162124 g) :
    w999892.v080867 x (∏ j, w456002 M (β j)) = x.1 (.inr none) ^ m *
      ∏ j, w970752 0 M (w144437 fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k)))
        (β j) := by
  have hθ : ∀ c : w935068 g M, w999892.v080867 x (w456002 M c) = x.1 (.inr none) *
      w970752 0 M (w144437 fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k))) c :=
    fun _ => rfl
  rw [map_prod]
  simp only [hθ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem w203642 {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {κ : Type} [Fintype κ]
    (hκ : (m * M ^ 2) ^ g < Fintype.card κ) (β : κ → Fin m → w935068 g M) :
    ∃ q : κ → w034115 g, q ≠ 0 ∧ ∑ i, w874333 g (q i) * ∏ j, w456002 M (β i j) = 0 := by
  classical
  have w579418 : ∀ (a : κ → w034115 g) (l : List (Fin g)),
      w317063 g (l.foldr (fun j G => w658798 j G)
        (∑ i, w874333 g (a i) * ∏ j, w456002 M (β i j))) =
        ∑ i, a i * w317063 g (l.foldr (fun j G => w658798 j G) (∏ j, w456002 M (β i j))) := by
    intro a l
    rw [w952239, map_sum]
    simp only [map_mul, w423192]
  have w167635 : ∀ y : w144373 g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l : List (Fin g), ∑ i, c i *
      (w317063 g (l.foldr (fun j G => w658798 j G) (∏ j, w456002 M (β i j)))).1 y = 0 := by
    intro y
    have hτ : w137641 (w144437 y.1) := y.2
    choose lc hlc using fun i => w348363 hM hm hτ (β i)
    have w578199 : ¬ LinearIndependent ℂ lc := by
      intro hli
      have h1 := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 w578199
    have hcu : ∀ u, ∑ i, c i * lc i u = 0 := fun u => by
      simpa [Finset.sum_apply] using congrFun hc u
    refine ⟨c, fun h => hi₀ (by simp [h]), fun l => ?_⟩
    have hH : ∀ x : w162124 g, (fun s => x.1 (.inl s)) = y.1 →
        (∑ i, w874333 g (algebraMap ℂ (w034115 g) (c i)) * ∏ j, w456002 M (β i j)).1 x = 0 := by
      intro x hx
      have w573381 : ∀ G : w722280 g, G.1 x = w999892.v080867 x G := fun _ => rfl
      have ha : ∀ i, w999892.v080867 x (w874333 g (algebraMap ℂ (w034115 g) (c i))) = c i := fun _ => rfl
      rw [w573381, map_sum]
      simp only [map_mul, ha, w665513]
      rw [hx]
      simp only [hlc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h2 := congrArg (fun s => x.1 (.inr none) ^ m * s *
        w844450 0 (m * M) ((m : ℂ)⁻¹ • w144437 y.1) (fun j => ((u j : ℕ) : ℝ) / M)
          ((1 : ℂ) • fun k => x.1 (.inr (some k)))) (hcu u)
      simp only [zero_mul, mul_zero, Finset.mul_sum, Finset.sum_mul] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hD : ∀ l : List (Fin g), ∀ x : w162124 g, (fun s => x.1 (.inl s)) = y.1 →
        (l.foldr (fun j G => w658798 j G)
          (∑ i, w874333 g (algebraMap ℂ (w034115 g) (c i)) * ∏ j, w456002 M (β i j))).1 x = 0 := by
      intro l
      induction l with
      | nil => exact hH
      | cons j l ih => exact w371735 ih j
    have h1 : (w317063 g (l.foldr (fun j G => w658798 j G)
        (∑ i, w874333 g (algebraMap ℂ (w034115 g) (c i)) * ∏ j, w456002 M (β i j)))).1 y = 0 :=
      hD l ⟨Sum.elim y.1 fun t => t.elim (y.1 none) fun _ => 0, y.2⟩ rfl
    have w573381 : ∀ G : w034115 g, G.1 y = w999892.v080867 y G := fun _ => rfl
    rw [w579418, w573381, map_sum] at h1
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  obtain ⟨q, w190203, hq⟩ := w842309 _ w167635
  refine ⟨q, w190203, w139729 (m := m) ?_ fun l => ?_⟩
  · intro x x' hxx'
    have hl : (fun s => x.1 (.inl s)) = fun s => x'.1 (.inl s) := funext fun s => hxx' _ (by simp)
    have hz : (fun k => x.1 (.inr (some k))) = fun k => x'.1 (.inr (some k)) :=
      funext fun k => hxx' _ (by simp)
    have w573381 : ∀ (z : w162124 g) (G : w722280 g), G.1 z = w999892.v080867 z G := fun _ _ => rfl
    have hb : ∀ (z : w162124 g) (G : w034115 g),
        w999892.v080867 z (w874333 g G) = w999892.v973109 G fun s => z.1 (.inl s) :=
      fun z G => (w999892.w748008 G ⟨_, z.2⟩).symm
    rw [w573381 x, w573381 x', map_sum, map_sum]
    simp only [map_mul, hb, w665513]
    rw [hl, hz, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [w579418]
    exact hq l

end w439130.w611278
