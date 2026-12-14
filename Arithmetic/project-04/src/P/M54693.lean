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
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := w851346.1 hx
  refine (w380618 _ _).2 fun r => ?_
  have sum : (fun _ : Unit => v089970 M.W (v490912 K e e' n) x r) = ∑ q, v490912 K e e' n r q • fun _ : Unit => x q := by
    funext u
    simp [w830422]
  rw [sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [v490912]
  split_ifs with hr
  · rw [one_smul, hr]
    exact hU _ _ ⟨(w380618 _ _).1 (col q.2) q.1, (w380618 _ _).1 (row q.1) q.2⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem w739496 {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, v747052.v968609 𝒰 Unit (A j)) :
    v747052.v968609 𝒰 J (w264436 A) := by
  rw [w264436, ← Finset.inf_univ_eq_iInf]
  exact v747052.v968609.v592613 _ fun j _ => (hA j).comap _

theorem w676686 (D : v999155 M k) (n : ℕ) : D.w524508.natDegree + n < n + 2 * D.w492462 + 1 := by
  have deg : D.w524508.natDegree ≤ ∑ v, 2 * D.R v :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => w175413.w628479 _ _ _)
  rw [← Finset.mul_sum, ← v999155.w492462] at deg
  omega

theorem w165312 (D : v999155 M k) {d n m N : ℕ} (hm : m = min d (2 * D.w492462)) (hN : N = n + 2 * D.w492462) :
    D.w977455 (d + 1) (n + 1) = (D.w643321 (m + 1) (N + 1)).v663963 (w165934 D.w524508 (n + 1) (N + 1)) := by
  rw [hm, hN, v999155.w977455, Nat.add_min_add_right, add_right_comm n 1]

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
  simp only [v999155.w524508, h.R, h.g', h.g'', mul_add, pow_add, Finset.prod_mul_distrib]

theorem w915440 (d d' : ℕ) : ((D.w915440 (d + 1)).w668941 (D'.w915440 (d' + 1))).map (v490912 K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.w915440 (d + d' + 1) := by
  refine le_iInf (α := M.Sub _) fun v => ?_
  refine (v146988 _ (w957419 (iInf_le (α := M.Sub _) _ v) (iInf_le (α := M.Sub _) _ v))).trans ?_
  rw [← h.prod.w155850 (w739496 fun _ => h.word v _) (w739496 fun _ => h.w419103 v _), v708928, h.g', h.g'',
    w095053, ← v708928]
  refine v146988 _ (w699197 (U := fun i => (D.z v).step (D.R v - i))
    (U' := fun j => (D'.z v).step (D'.R v - j)) (w070701 := fun r => (D''.z v).step (D''.R v - r)) (fun i j => ?_) ..)
  rw [h.z, h.R]
  exact (w560912.w570824 ..).trans_eq (congrArg _ (by push_cast; ring))

variable [Infinite K]

theorem w643321 {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.w643321 (d + 1) (n + 1)).w668941 (D'.w643321 (d' + 1) (n' + 1))).map (v490912 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.w643321 (d + d' + 1) (n + n' + 1) := by
  have word := (D.w686196 h.word 0 (d + 1)).2
  have w419103 := (D'.w686196 h.w419103 0 (d' + 1)).2
  refine w122697.2 (h.prod.w456860 (fun _ => word.map _) (fun _ => w419103.map _) fun i j => ?_)
  rw [← w122697, ← h.prod.w155850 word w419103, v708928,
    w125478 (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; omega), ← v708928, ← pow_add]
  exact (v146988 _ (h.w915440 d d')).trans (le_iSup_of_le (α := M.Sub _) ⟨i + j, by omega⟩ le_rfl)

theorem w977455 (d d' n n' : ℕ) :
    ((D.w977455 (d + 1) (n + 1)).w668941 (D'.w977455 (d' + 1) (n' + 1))).map (v490912 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.w977455 (d + d' + 1) (n + n' + 1) := by
  have w492462 := h.w492462
  have le : min d (2 * D.w492462) + min d' (2 * D'.w492462) + 1 ≤ d + d' + 1 := by omega
  refine le_trans ?_ (D''.w869793 le _)
  rw [w165312 D rfl rfl, w165312 D' rfl rfl,
    w165312 D'' (m := min d (2 * D.w492462) + min d' (2 * D'.w492462)) (N := n + 2 * D.w492462 + (n' + 2 * D'.w492462)) (by omega)
      (by omega), w122697, v915491, h.w524508, ← w125478 (w676686 D n) (w676686 D' n'), ← v915491]
  exact (w719902 ..).trans (v698166 _ (w122697.1 (h.w643321 (by omega) (by omega))))

theorem v892529 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.w629235 (d + 1)).v892529 p ⊓ (D'.w629235 (d' + 1)).v892529 p ≤ (D''.w629235 (d + d' + 1)).v892529 p := by
  rw [D.w515711 _ hp, D'.w515711 _ hp, D''.w515711 _ hp]
  refine le_trans ?_ (v146988 _ (h.w977455 d d' d d'))
  rw [v708928, w506128, ← v708928,
    h.prod.w155850 (D.w686196 h.word _ _).1 (D'.w686196 h.w419103 _ _).1]
  exact fun y hy => w708436.2 ⟨fun _ => y (), w851346.2 ⟨fun _ => hy.1, fun _ => hy.2⟩, rfl⟩

theorem v791119 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.v565840.v892529 p).step a ⊓ (D'.v565840.v892529 p).step b ≤ (D''.v565840.v892529 p).step (a + b) := by
  have bot : ∀ E : v999155 M k, (E.w629235 0).v892529 p = ⊥ := fun E => by rw [E.w515711 _ hp, E.w561718, v747052.Sub.v985778]
  simp only [v999155.w567093]
  rcases ha : D.v498322 a with _ | d
  · exact inf_le_left.trans ((bot D).trans_le bot_le)
  rcases hb : D'.v498322 b with _ | d'
  · exact inf_le_right.trans ((bot D').trans_le bot_le)
  refine (h.v892529 hp d d').trans (w657597.v422210 (D''.w869793 ?_) p)
  have ceil := Int.ceil_add_le a b
  have w492462 := h.w492462
  simp only [v999155.v498322] at ha hb ⊢
  omega

theorem add {p : K × K} (hp : p ≠ 0) : D''.v565840.v892529 p = D.v565840.v892529 p ⊞₂ D'.v565840.v892529 p :=
  (w560912.w044329 (h.v791119 hp) (by
    simp only [v999155.w818702 _ hp, h.z, w560912.w115079, Finset.sum_add_distrib, le_refl])).symm
end w192698

end w689281
end w904492
end w357961
