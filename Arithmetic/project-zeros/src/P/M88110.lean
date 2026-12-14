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
  simp [v999155.v498322]

theorem w793619 (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h =>
  D.det v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

private theorem w878987 {α β : K} (h : (α, β) ≠ 0) (n : ℕ) :
    w151658.w250793 ((C α * X + C β) ^ n) n := by
  induction n with
  | zero => exact w151658.w250793.one
  | succ n ih => exact pow_succ' (C α * X + C β) n ▸ w151658.w250793.cons h ih

private theorem w623212 {a : w889322 M} (ha : a.v795985) {q : K[X]} {m : ℕ} (hq : w151658.w250793 q m)
    (n : ℕ) : (a (n + m)).v663963 (w165934 q n (n + m)) = a n := by
  induction hq with
  | one =>
    show (a n).v663963 (w165934 1 n n) = a n
    rw [v522024.w756317, LinearMap.mulLeft_one, v522024.w725033, v747052.Sub.w814341]
  | @cons α β h q m hq ih =>
    have hmul : w165934 ((C α * X + C β) * q) n (n + m + 1) = w271316 α β (n + m) * w165934 q n (n + m) := by
      rw [w132857, v522024.w756317, v522024.w756317, v522024.w756317,
        v522024.w117528 _ _ _ fun i hi => v522024.w069733 hq.v951357 (v522024.w400986 hi) le_rfl, LinearMap.mulLeft_mul]
    show (a (n + m + 1)).v663963 (w165934 ((C α * X + C β) * q) n (n + m + 1)) = a n
    rw [hmul, ← v747052.Sub.v915491, ha _ _ _ h, ih]

theorem w348712 (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    v522024.v821038 (1 + ∑ v, j v) (∏ v, w881701 (D.g v) 0 ^ j v) w ∈ (D.w915440 (1 + ∑ v, j v)).1 := by
  unfold v999155.w915440
  refine w322504.w487361.2 fun v => ?_
  have hS := Finset.add_sum_erase Finset.univ j (Finset.mem_univ v)
  rw [← Finset.mul_prod_erase Finset.univ (fun u => w881701 (D.g u) 0 ^ j u) (Finset.mem_univ v)]
  refine v522024.w629689 (D.det v) (fun i : ℕ => (D.z v).step (D.R v - i)) (fun r hr => ?_) (v522024.w570408 ?_)
  · exact v747052.Sub.v186788.1 ((D.z v).anti (by gcongr)) (hw v)
  · calc _ ≤ ∑ u ∈ Finset.univ.erase v, j u :=
          (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun u _ => v522024.w628479 _ _ _)
      _ < _ := by omega

variable [Infinite K]

theorem w687354 : ∃ p, D.w932892 p := by
  classical
  have w713276 : ∀ v, w881701 (D.g v) 0 ≠ 0 := fun v h => w793619 D v <| by
    simpa [w881701, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (∏ v, w881701 (D.g v) 0).roots.toFinset
  simp [w881701, eval_prod, Finset.prod_eq_zero_iff] at hs w713276
  exact ⟨(s, 1), by simp, fun v => by simpa [v999155.v957874] using hs w713276 v⟩

theorem w155779 : D.w629235 0 = w657597.const ⊥ :=
  w657597.ext <| funext fun e => (D.w561718 e).trans (w657597.w068711 e).symm

theorem w759288 {e : ℕ} (he : 2 * D.w492462 < e) : D.w629235 e = w657597.const ⊤ :=
  w657597.ext <| funext fun e' => (D.w421981 he e').trans (w657597.w951173 e').symm

theorem w229854 {e e' : ℕ} (h : e ≤ e') : D.w629235 e ≤ D.w629235 e' :=
  w657597.v186788.2 fun n => D.w869793 h n

theorem w362287 (𝔟 : w657597 M) (e : ℕ) : w322504.w553964 (M := M) (𝔟.b (e + 1) ⊓ D.w915440 (e + 1)) ≤
    w322504.w553964 (M := M) (𝔟.b e ⊓ D.w915440 e) + (𝔟.v467638 (D.w629235 (e + 1))).v857391 := by
  obtain ⟨p, hp⟩ := w687354 D
  have hq : ((-p.1, -p.2) : K × K) ≠ 0 := neg_ne_zero.2 hp.1
  have hoff : D.w932892 (-((-p.1, -p.2) : K × K).1, -((-p.1, -p.2) : K × K).2) := by simpa using hp
  have key := w151658.w607057 (M := M) hq (𝔟.b (e + 1) ⊓ D.w915440 (e + 1))
  rw [v747052.Sub.v584414, 𝔟.sat _ _ _ (w151658.w197641 hq), D.w933833 hoff] at key
  have w423081 : _ ≤ (𝔟.v467638 (D.w629235 (e + 1))).v892529 (-p.1, -p.2) :=
    (v747052.Sub.v146988 _ (inf_le_inf_left _ (D.w194391 le_rfl))).trans (le_iSup_of_le (e + 1) le_rfl)
  linarith [(w322504.w168669 w423081).trans_eq (w657597.w453610 _ hq)]

theorem w552310 (𝔟 : w657597 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : w322504.w553964 (M := M) (𝔟.b e ⊓ D.w915440 e) ≤
    ∑ j ∈ Finset.range e, w322504.w553964 (M := M) (𝔟.v892529 p ⊓ (D.w629235 (j + 1)).v892529 p) := by
  induction e with
  | zero => exact (w151658.w207618 _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [w362287 D 𝔟 n, w657597.w856078 𝔟 (D.w629235 (n + 1)) hp]

theorem w735641 (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.w629235 (1 + ∑ v, j v)).v892529 p := by
  have hF (s : Finset (Fin k)) :
      w151658.w250793 (∏ v ∈ s, w881701 (D.g v) 0 ^ j v) (∑ v ∈ s, j v) := by
    induction s using Finset.induction_on with
    | empty => simpa using w151658.w250793.one
    | insert v s w573381 ih =>
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381, add_comm]
      exact (w878987 (w793619 D v) (j v)).mul ih
  intro x hx
  have h1 : (fun _ : Fin 1 => x ()) ∈ ((D.w629235 (1 + ∑ v, j v)).b 1).1 := by
    rw [← w623212 (D.w629235 _).sat (hF Finset.univ) 1, v747052.Sub.v205885]
    convert v747052.Sub.v186788.1 (D.w194391 le_rfl)
      (w348712 D j (w := x ()) fun v => w322504.w487361.1 hx v) using 1
    · rfl
    funext r
    simp [w830422, w165934, v522024.v821038]
  refine v747052.Sub.v186788.1 (le_iSup (fun n => ((D.w629235 (1 + ∑ v, j v)).b n).map (w781849 p n)) 1) ⟨_, h1, ?_⟩
  funext u
  simp [w830422, w781849]

theorem w811483 (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.v565840.v892529 p).step (∑ v, a v) := by
  by_cases w619423 : ∃ v, (D.R v : ℤ) < ⌈a v⌉
  · obtain ⟨v, w573381⟩ := w619423
    refine (iInf_le _ v).trans ((le_of_le_of_eq ?_ (D.int v).2.2).trans bot_le)
    rw [(D.int v).1]
    exact (D.z v).anti (by exact_mod_cast w573381)
  push Not at w619423
  set j : Fin k → ℕ := fun v => ((D.R v : ℤ) - ⌈a v⌉).toNat
  have w261566 : ∀ v, ((j v : ℕ) : ℤ) = (D.R v : ℤ) - ⌈a v⌉ := fun v => Int.toNat_of_nonneg (sub_nonneg.2 (w619423 v))
  have w424931 : ∀ v, (D.z v).step (a v) = (D.z v).step (D.R v - j v) := fun v => by
    rw [(D.int v).1, show ⌈a v⌉ = (D.R v : ℤ) - j v by have := w261566 v; omega]
    norm_cast
  have hceil : ⌈∑ v, a v⌉ ≤ ∑ v, ⌈a v⌉ := Int.ceil_le.2 (by push_cast; gcongr; apply Int.le_ceil)
  have hsum : ((∑ v, j v : ℕ) : ℤ) = D.w492462 - ∑ v, ⌈a v⌉ := by simp [v999155.w492462, w261566, Finset.sum_sub_distrib]
  have hidx : 1 + ∑ v, j v ≤ D.v498322 (∑ v, a v) := by rw [v999155.v498322]; omega
  rw [iInf_congr w424931, w569116.v892529, w023178.w120855]
  exact (w735641 D j p).trans (w657597.v422210 (w229854 D hidx) p)

end w043232
end w904492
end w357961
