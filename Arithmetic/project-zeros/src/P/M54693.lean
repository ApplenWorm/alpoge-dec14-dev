module
public import P.M07097
public import P.M31930
public import P.M51964
import P.M85138
import P.M18360
import P.M77897

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
namespace w689281
open v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem w699197 {U U' w070701 : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ w070701 (i + j)) (e e' n : ℕ) :
    ((w264436 fun i : Fin e => U i).w668941 (w264436 fun j : Fin e' => U' j)).map (v490912 K e e' n) ≤
      w264436 fun r : Fin n => w070701 r := by
  refine v747052.Sub.v186788.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  have key : ∀ q : Fin e × Fin e', (fun _ : Unit => x q) ∈ (w070701 (q.1 + q.2)).1 := fun q =>
    v747052.Sub.v186788.1 (hU _ _) (Submodule.mem_inf.2
      ⟨(w380618 _ _).1 ((w851346.1 hx).1 q.2) q.1, (w380618 _ _).1 ((w851346.1 hx).2 q.1) q.2⟩)
  refine (w380618 _ _).2 fun r => ?_
  rw [show (fun _ : Unit => v089970 M.W (v490912 K e e' n) x r) =
      ∑ q, (if (r : ℕ) = q.1 + q.2 then (1 : K) else 0) • fun _ : Unit => x q from
    funext fun u => by simp only [w830422, v490912, Finset.sum_apply, Pi.smul_apply]]
  exact Submodule.sum_mem _ fun q _ => by split_ifs with hq <;> simp [hq, key q]

theorem w739496 {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, v747052.v968609 𝒰 Unit (A j)) :
    v747052.v968609 𝒰 J (w264436 A) := by
  rw [w264436, ← Finset.inf_univ_eq_iInf]
  exact v747052.v968609.v592613 _ fun j _ => v747052.v968609.comap _ (hA j)

theorem w676686 (D : v999155 M k) (n : ℕ) : D.w524508.natDegree + n < n + 2 * D.w492462 + 1 := by
  have : D.w524508.natDegree ≤ 2 * D.w492462 := by
    rw [v999155.w524508, v999155.w492462, Finset.mul_sum]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => w175413.w628479 _ _ _)
  omega

theorem w165312 (D : v999155 M k) {d n m N : ℕ} (hm : m = min d (2 * D.w492462)) (hN : N = n + 2 * D.w492462) :
    D.w977455 (d + 1) (n + 1) = (D.w643321 (m + 1) (N + 1)).v663963 (w165934 D.w524508 (n + 1) (N + 1)) := by
  subst hm hN
  simp only [v999155.w977455]
  rw [show min (d + 1) (2 * D.w492462 + 1) = min d (2 * D.w492462) + 1 by omega,
    show n + 1 + 2 * D.w492462 = n + 2 * D.w492462 + 1 by omega]

private theorem w580239 (D : v999155 M k) (v : Fin k) (e : ℕ) :
    D.w915440 e ≤ (w264436 fun j : Fin e => (D.z v).step (D.R v - j)).map (w741098 (D.g v) e) :=
  iInf_le (fun w => (w264436 fun j : Fin e => (D.z w).step (D.R w - j)).map (w741098 (D.g w) e)) v

private theorem w954740 (D : v999155 M k) {a : ℝ} {d : ℕ} (h : D.v498322 a = d + 1) : a ≤ D.w492462 - d := by
  have : ⌈a⌉ ≤ (D.w492462 : ℤ) - d := by simp only [v999155.v498322] at h; omega
  exact (Int.le_ceil a).trans (by exact_mod_cast this)

private theorem w963378 (S T : M.Sub Unit) : S ⊓ T ≤ (S.w668941 T).map (w996693 K fun _ : Unit => ((), ())) :=
  v747052.Sub.v186788.2 fun u hu => v747052.Sub.w708436.2
    ⟨fun _ => u (), w851346.2 ⟨fun _ => (Submodule.mem_inf.1 hu).1, fun _ => (Submodule.mem_inf.1 hu).2⟩, rfl⟩

structure w192698 (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : v999155 M k) : Prop where
  prod : w956745 𝒰 𝒰'
  word : ∀ v a, v747052.v968609 𝒰 Unit ((D.z v).step a)
  w419103 : ∀ v a, v747052.v968609 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace w192698
variable {D D' D'' : v999155 M k} (h : w192698 𝒰 𝒰' D D' D'')
include h

theorem w492462 : D''.w492462 = D.w492462 + D'.w492462 := by simp only [v999155.w492462, h.R, Finset.sum_add_distrib]

theorem w524508 : D''.w524508 = D.w524508 * D'.w524508 := by
  simp only [v999155.w524508, h.g', h.g'', h.R, mul_add, pow_add, Finset.prod_mul_distrib]

theorem w915440 (d d' : ℕ) : ((D.w915440 (d + 1)).w668941 (D'.w915440 (d' + 1))).map (v490912 K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.w915440 (d + d' + 1) := by
  refine le_iInf fun v => ?_
  have hU : ∀ i j : ℕ, (D.z v).step ((D.R v : ℝ) - i) ⊓ (D'.z v).step ((D'.R v : ℝ) - j) ≤
      (D''.z v).step ((D''.R v : ℝ) - ((i + j : ℕ) : ℝ)) := fun i j => by
    rw [h.z, h.R]
    exact (w560912.w570824 _ _ _ _).trans_eq (by congr 1; push_cast; ring)
  refine (v146988 _ (w957419 (w580239 D v _) (h.g' ▸ w580239 D' v _))).trans ?_
  rw [← h.prod.w155850 (w739496 fun j => h.word v _) (w739496 fun j => h.w419103 v _), v708928,
    w095053, ← v708928, h.g'']
  exact v146988 _ (w699197 (U := fun i => (D.z v).step ((D.R v : ℝ) - i))
    (U' := fun j => (D'.z v).step ((D'.R v : ℝ) - j)) (w070701 := fun r => (D''.z v).step ((D''.R v : ℝ) - r)) hU _ _ _)

variable [Infinite K]

theorem w643321 {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.w643321 (d + 1) (n + 1)).w668941 (D'.w643321 (d' + 1) (n' + 1))).map (v490912 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.w643321 (d + d' + 1) (n + n' + 1) := by
  have hW := (D.w686196 h.word 0 (d + 1)).2
  have hW' := (D'.w686196 h.w419103 0 (d' + 1)).2
  simp only [v999155.w643321]
  rw [w122697]
  refine h.prod.w456860 (fun i => v747052.v968609.map _ hW) (fun i => v747052.v968609.map _ hW') fun i i' => ?_
  rw [← w122697, ← h.prod.w155850 hW hW', v708928,
    w125478 (by simp; omega) (by simp; omega), ← v708928, ← pow_add]
  exact (v146988 _ (h.w915440 d d')).trans (le_iSup_of_le (⟨i + i', by omega⟩ : Fin _) le_rfl)

theorem w977455 (d d' n n' : ℕ) :
    ((D.w977455 (d + 1) (n + 1)).w668941 (D'.w977455 (d' + 1) (n' + 1))).map (v490912 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.w977455 (d + d' + 1) (n + n' + 1) := by
  have hR := h.w492462
  refine le_trans ?_ (D''.w869793
    (show min d (2 * D.w492462) + min d' (2 * D'.w492462) + 1 ≤ d + d' + 1 by omega) (n + n' + 1))
  rw [w165312 D rfl rfl, w165312 D' rfl rfl, w165312 D'' (d := min d (2 * D.w492462) + min d' (2 * D'.w492462))
    (n := n + n') (m := min d (2 * D.w492462) + min d' (2 * D'.w492462)) (N := n + 2 * D.w492462 + (n' + 2 * D'.w492462))
    (by omega) (by omega)]
  rw [← w122697, v708928, h.w524508, ← w125478 (w676686 D n) (w676686 D' n'), ← v708928]
  exact (v146988 _ ((w028139 _ _ _ _).trans (w957419 (w122697.2 le_rfl) (w122697.2 le_rfl)))).trans
    (h.w643321 (by omega) (by omega))

theorem v892529 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.w629235 (d + 1)).v892529 p ⊓ (D'.w629235 (d' + 1)).v892529 p ≤ (D''.w629235 (d + d' + 1)).v892529 p := by
  rw [D.w515711 _ hp, D'.w515711 _ hp, D''.w515711 _ hp]
  refine (w963378 _ _).trans ?_
  rw [← h.prod.w155850 (D.w686196 h.word _ _).1 (D'.w686196 h.w419103 _ _).1, v708928, ← w506128,
    ← v708928]
  exact v146988 _ (h.w977455 d d' d d')

theorem v791119 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.v565840.v892529 p).step a ⊓ (D'.v565840.v892529 p).step b ≤ (D''.v565840.v892529 p).step (a + b) := by
  rw [D.w567093, D'.w567093]
  rcases h1 : D.v498322 a with _ | d
  · simp [D.w515711 0 hp, D.w561718]
  rcases h2 : D'.v498322 b with _ | d'
  · simp [D'.w515711 0 hp, D'.w561718]
  have hc : D''.v498322 ((D''.w492462 : ℝ) - d - d') = d + d' + 1 := by
    rw [v999155.v498322, show ((D''.w492462 : ℝ) - d - d') = (((D''.w492462 : ℤ) - d - d' : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine (h.v892529 hp d d').trans ?_
  rw [← hc, ← D''.w567093]
  exact (D''.v565840.v892529 p).anti (by rw [h.w492462]; push_cast; linarith [w954740 D h1, w954740 D' h2])

theorem add {p : K × K} (hp : p ≠ 0) : D''.v565840.v892529 p = D.v565840.v892529 p ⊞₂ D'.v565840.v892529 p := by
  refine (w560912.w044329 (h.v791119 hp) (le_of_eq ?_)).symm
  rw [D''.w818702 hp, D.w818702 hp, D'.w818702 hp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [h.z, w560912.w115079]
end w192698

end w689281
end w904492
end w357961
