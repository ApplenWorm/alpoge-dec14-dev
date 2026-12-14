module

public import P.M49581
import P.M64247
public import P.M56262
import P.M18360

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
namespace w043232
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (D : v999155 M k)

theorem w533011 (j : ℕ) : D.v498322 (D.w492462 - j) = j + 1 := by
  rw [v999155.v498322, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega

theorem w793619 (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])

theorem w348712 (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    v522024.v821038 (1 + ∑ v, j v) (∏ v, w881701 (D.g v) 0 ^ j v) w ∈ (D.w915440 (1 + ∑ v, j v)).1 := by
  refine w322504.w487361.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine v522024.w629689 (D.det v) (fun r => (D.z v).step (D.R v - r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (v522024.w570408 ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase v) => v522024.w628479 (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega

variable [Infinite K]

theorem w687354 : ∃ p, D.w932892 p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => w151658.w207981 (w793619 D v)).exists
  exact ⟨v749107 s, w420380 s, hs⟩

theorem w155779 : D.w629235 0 = w657597.const ⊥ := w657597.ext (funext fun e => (D.w561718 e).trans (w657597.w068711 e).symm)
theorem w759288 {e : ℕ} (he : 2 * D.w492462 < e) : D.w629235 e = w657597.const ⊤ :=
  w657597.ext (funext fun e' => (D.w421981 he e').trans (w657597.w951173 e').symm)
theorem w229854 {e e' : ℕ} (h : e ≤ e') : D.w629235 e ≤ D.w629235 e' := D.w869793 h

theorem w362287 (𝔟 : w657597 M) (e : ℕ) : w322504.w553964 (M := M) (𝔟.b (e + 1) ⊓ D.w915440 (e + 1)) ≤
    w322504.w553964 (M := M) (𝔟.b e ⊓ D.w915440 e) + (𝔟.v467638 (D.w629235 (e + 1))).v857391 := by
  obtain ⟨s, hs⟩ := w687354 D
  have hs' : D.w932892 (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [v999155.v957874] at h ⊢
    linear_combination -h)⟩
  rw [w151658.w607057 hs.1, v747052.Sub.v584414, 𝔟.sat _ _ e (w151658.w197641 hs.1), D.w933833 hs', add_comm,
    ← w657597.w453610 _ hs.1]
  refine add_le_add le_rfl (w322504.w367611.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e + 1) (v747052.Sub.v146988 _ ?_)))
  exact inf_le_inf_left _ (D.w194391 le_rfl)

theorem w552310 (𝔟 : w657597 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : w322504.w553964 (M := M) (𝔟.b e ⊓ D.w915440 e) ≤
    ∑ j ∈ Finset.range e, w322504.w553964 (M := M) (𝔟.v892529 p ⊓ (D.w629235 (j + 1)).v892529 p) := by
  induction e with
  | zero => simp [w151658.w207618]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (w362287 D 𝔟 e).trans (add_le_add ih (w657597.w856078 _ _ hp))

theorem w735641 (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.w629235 (1 + ∑ v, j v)).v892529 p := by
  intro x hx
  have sat := w042289.w046221.v227210 (a := D.w977455 (1 + ∑ v, j v)) Finset.univ fun v =>
    (w042289.w046221.v957874 (D.w242365 _) (w793619 D v)).pow (j v)
  have mem : (fun _ => x ()) ∈ (D.w977455 (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, v747052.Sub.v205885]
    convert D.w194391 le_rfl (w348712 D j (w := x ()) (w322504.w487361.1 hx)) using 1
    funext r
    simp [w830422, w165934, v522024.v821038, w881701]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.w629235 (1 + ∑ v, j v)).b e).map (w781849 p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [w830422, w781849]

theorem w811483 (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.v565840.v892529 p).step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have w499190 : ∀ v, (D.R v - j v : ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le : ∑ v, a v ≤ D.w492462 - (∑ v, j v : ℕ) := by
      rw [v999155.w492462, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => w499190 v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.v565840.v892529 p).anti le)
    change _ ≤ (D.w629235 (D.v498322 _)).v892529 p
    rw [w533011, add_comm]
    exact (iInf_mono fun v => by rw [w499190, ← (D.int v).1]).trans (w735641 D j p)
  · obtain ⟨v, w573381⟩ := not_forall.1 h
    have le : (D.R v + 1 : ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 w573381)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le

end w043232
end w904492
end w357961
