module

public import P.M19127
public import P.M86677
public import P.M93096
public import P.M22454
public import P.M29584
public import P.M85138
public import P.M47497
public import P.M73053

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916.w855045

open w357961

namespace w757656

section w738162
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w819590 {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    w904492.w327440.v347674 U e ≤ w904492.w327440.v347674 U' e := by
  rw [v747052.Sub.v186788]
  intro x hx
  simp only [w904492.w327440.v347674] at hx ⊢
  rw [w904492.w380618] at hx ⊢
  exact fun j => v747052.Sub.v186788.mp (hU j) (hx j)

theorem w222304 (g : Matrix (Fin 2) (Fin 2) K) {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    w904492.w327440.v272779 g U e ≤ w904492.w327440.v272779 g U' e :=
  v747052.Sub.v146988 _ (w819590 hU e)

theorem w031205 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    w904492.w327440.v272779 g (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
  have hf : w904492.w327440.v347674 (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
    apply top_unique
    rw [v747052.Sub.v186788]
    intro x _
    simp only [w904492.w327440.v347674]
    rw [w904492.w380618]
    intro j
    rw [v747052.Sub.v909321]
    exact Submodule.mem_top
  show (w904492.w327440.v347674 _ e).map (w904492.w741098 g e) = ⊤
  rw [hf, w904492.w942256.w098162 hg, v747052.Sub.v726718]

theorem w959527 {U : ℕ → M.Sub Unit} {q : ℕ} (hU : ∀ j < q, U j = ⊥) :
    w904492.w327440.v347674 U q = ⊥ := by
  apply le_bot_iff.mp
  rw [v747052.Sub.v186788]
  intro x hx
  simp only [w904492.w327440.v347674] at hx
  rw [w904492.w380618] at hx
  rw [v747052.Sub.v254729, Submodule.mem_bot]
  funext j
  have := hx j
  rw [hU j j.2, v747052.Sub.v254729, Submodule.mem_bot] at this
  exact congrFun this ()

theorem w925756 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit} {m e e' e'' : ℕ}
    (hU : ∀ j, U (j + m) = ⊤) (Q : K[X]) (hQ : Q.natDegree + e ≤ e') (he : e'' = e' + m) :
    (⊤ : M.Sub (Fin e)).map (w904492.w165934 (w904492.w881701 g 0 ^ m * Q) e e'') ≤ w904492.w327440.v272779 g U e'' := by
  rw [← w904492.w042289.w250377 (w904492.w881701 g 0 ^ m) hQ e'', ← v747052.Sub.v708928]
  refine (v747052.Sub.v146988 _ le_top).trans ?_
  rw [v747052.Sub.w122697, w883580.w606270 hg m U e' e'' he]
  have : (fun j => U (j + m)) = fun _ => ⊤ := funext hU
  rw [this, w031205 hg]

theorem w003612 {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j : Fin n, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (x : Fin n → M.W) (hx : v089970 M.W B x = 0) : x = 0 := by
  have w557112 : IsUnit B.det := by
    rw [Matrix.det_of_lowerTriangular B (by intro i j hij; exact hB i j (OrderDual.toDual_lt_toDual.mp hij))]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  calc x = v089970 M.W (B⁻¹ * B) x := by rw [Matrix.nonsing_inv_mul B w557112, v834731]
    _ = 0 := by rw [w963817, hx, map_zero]

theorem w885292 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (w560302 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q N : ℕ)
    (hN : N = 0 + ∑ _v : Fin k, q) (x : Fin N → M.W) (hx : ∀ v, v089970 M.W (w904492.w194193 (g v) q N) x = 0) :
    x = 0 := by
  subst hN
  obtain ⟨-, w441061⟩ := w904492.v175771 (M := M) g hg w560302 (fun _ => q) 0
  have w513829 : v089970 M.W (fun (i : Σ _v : Fin k, Fin q) (j : Fin (0 + ∑ _v : Fin k, q)) =>
      w904492.w194193 (g i.1) q (0 + ∑ _v : Fin k, q) i.2 j) x = 0 := by
    funext ⟨v, i⟩
    have := congrFun (hx v) i
    simp only [w830422, Pi.zero_apply] at this ⊢
    exact this
  have key : ∀ S T : M.Sub (Fin (0 + ∑ _v : Fin k, q)), S = T → x ∈ S.1 → x ∈ T.1 := fun S T e hS => e ▸ hS
  have hm := key _ _ w441061 (v747052.Sub.v205885.mpr (by rw [v747052.Sub.v254729, Submodule.mem_bot]; exact w513829))
  rw [v747052.Sub.v501117] at hm
  obtain ⟨y, -, rfl⟩ := hm
  funext j
  simp [w830422]

end w738162

end w757656

end w920300.v493898.w704916.w855045
