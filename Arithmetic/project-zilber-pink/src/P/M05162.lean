module
public import P.M42796
public import P.M52273
public import P.M25131
public import P.M52545
public import P.M31661
public import P.M87397

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w812758 {K : Type} [Field K] (W : w058570 K) {ι : Type} {Γ : ι → Type}
    {Z : ∀ j, w131897 → Γ j} {I : ι → Finset v642603} (w578199 : ∀ j, DependsOn (Z j) (I j : Set v642603))
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (l : List ι) (hl : l.Nodup) :
    w851296 W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) = List.foldr (· ⊞₂ ·) 0 (l.map fun j => w851296 W (Z j)) := by
  classical
  induction l with
  | nil =>
    rw [List.map_nil, List.foldr_nil, ← w246748 (W := W) ()]
    exact w715882 (fun _ _ _ => funext fun j => absurd j.2 (by simp)) fun _ _ _ => rfl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hdl : DependsOn (fun ω (j : {j // j ∈ l}) => Z j.1 ω) (l.toFinset.biUnion I : Set v642603) := by
      intro x y hxy
      funext j
      exact w578199 j.1 fun i hi => hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨j.1, List.mem_toFinset.2 j.2, Finset.mem_coe.1 hi⟩))
    have hdis : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd fun h => hl.1 (h ▸ List.mem_toFinset.1 hj)
    rw [List.map_cons, List.foldr_cons, ← ih hl.2, ← (w878789 (W := W) (w188743 (w578199 a) hdl hdis)).1]
    apply w715882
    · intro ω ω' e
      simp only [v908891, Prod.ext_iff] at e
      funext ⟨j, hj⟩
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact e.1
      · exact congrFun e.2 ⟨j, hj'⟩
    · intro ω ω' e
      exact Prod.ext (congrFun e ⟨a, by simp⟩) (funext fun j => congrFun e ⟨j.1, List.mem_cons_of_mem a j.2⟩)

private theorem w437542 {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, w131897 → Γ j}
    (hL : ∀ j, Loc (Z j)) : Loc fun ω j => Z j ω := by
  classical
  choose I hI using hL
  refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => hI j fun i hi => hxy i ?_⟩
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_coe.1 hi⟩)

private theorem w084421 (w : w178017 L) (p : v921748 L) {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032)
    (t : ℝ≥0) : dist ((w.v485645 p).v885041 (t • w.W.F x)) ((w.v485645 p).v885041 (t • w.W.F x')) =
      t * dist (w.W.F x) (w.W.F x') := by
  by_cases ht : t = 0
  · subst ht
    rw [((w.v485645 p).w453492 (w.W.F x) (w.W.F x)).2.2.2.1,
      ((w.v485645 p).w453492 (w.W.F x') (w.W.F x)).2.2.2.1]
    simp
  · have w217079 : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    obtain ⟨K, hK⟩ := hx
    obtain ⟨K', hK'⟩ := hx'
    have hxs : (x.v563462 t).v818032 := ⟨K, hK.v563462 w217079⟩
    have hxs' : (x'.v563462 t).v818032 := ⟨K', hK'.v563462 w217079⟩
    have hsx := w.W.scale t x ht ⟨K, hK⟩
    have w998828 := w.W.scale t x' ht ⟨K', hK'⟩
    rw [← hsx, ← w998828, w.tov166225.w153343 p hxs hxs', w738729 (w.W.w292090 hxs).1,
      w738729 (w.W.w292090 hxs').1, hsx, w998828, w903466.v039638]

private theorem w859613 (w : w178017 L) (p : v921748 L) {n : (w.v485645 p).T.tow738040.X}
    (hn : (w.v485645 p).w907786 n = 0) {N : ℕ} {Γ : Type} {Z : Fin N → w131897 → Γ} {I : Fin N → Finset v642603}
    (hd : Pairwise fun j k => Disjoint (I j) (I k)) (w578199 : ∀ j, DependsOn (Z j) (I j : Set v642603))
    (l : List (Fin N)) (hl : l.Nodup) :
    (l.map fun j => (w.v485645 p).b (w851296 w.W (Z j)) n).sum ≤
      (w.v485645 p).b ((l.map fun j => w851296 w.W (Z j)).foldr (· ⊞₂ ·) 0) n := by
  induction l with
  | nil => simp [w877358.w384365]
  | cons a l ih =>
    have hl' := List.nodup_cons.mp hl
    have ht : w851296 w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω) =
        (l.map fun j => w851296 w.W (Z j)).foldr (· ⊞₂ ·) 0 := w812758 w.W w578199 hd l hl'.2
    have w364312 : Loc (Z a) := ⟨I a, w578199 a⟩
    have w039229 : Loc (fun ω (j : {j // j ∈ l}) => Z j.1 ω) := by
      refine ⟨Finset.univ.biUnion I, fun x y hxy => funext fun j => w578199 j.1 fun i hi => hxy i ?_⟩
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j.1, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
    have hb := w957328 (w.v485645 p) (w.W.w292090 (w437213 w364312)).1 (w.W.w292090 (w437213 w039229)).1
      (w084421 w p (w437213 w364312) (w437213 w039229)) hn
    have hb' : (w.v485645 p).b (w851296 w.W (Z a)) n + (w.v485645 p).b (w851296 w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n ≤
        (w.v485645 p).b (w851296 w.W (Z a) ⊞₂ w851296 w.W (fun ω (j : {j // j ∈ l}) => Z j.1 ω)) n := hb
    have w680186 := ih hl'.2
    rw [← ht] at w680186
    rw [List.map_cons, List.sum_cons, List.map_cons, List.foldr_cons, ← ht]
    linarith

theorem w153340 (w : w178017 L) (p : v921748 L) (n : (w.v485645 p).T.tow738040.X) (hn : (w.v485645 p).w907786 n = 0)
    {N : ℕ} {Γ : Type} [Fintype Γ] (Y : Fin N → w131897 → Γ) (hY : w369767 fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (w316566 : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.v485645 p).b (w851296 w.W (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n v887503.o +
      10 ^ 6 * w.w809109 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨w141772, w418712⟩ := w834876.mp hY
  have w820612 : ∀ j, Loc (Y j) := fun j => (w141772 j).1
  have w788170 : Loc (fun ω j => Y j ω) := w437542 w820612
  have w757326 : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have w046396 : w381257 (Finset.univ : Finset (Fin N)) (fun j => w851296 w.W (Y j)) = w851296 w.W (fun ω j => Y j ω) := by
    rw [← w231015 w.W w418712 w820612]
    unfold w392675
    simp
  obtain ⟨g, I, hd, w578199⟩ := w418712.w731748
  set n' := (w.w167406 p).w640331 g n
  have hn' : (w.v485645 p).w907786 n' = 0 := by
    rw [← hn]
    exact (w.w167406 p).w907786 g n.pt.2
  have hlist := w859613 w p hn' hd w578199 (Finset.univ : Finset (Fin N)).toList (Finset.nodup_toList _)
  have e1 : ∀ j, (w.v485645 p).b (w851296 w.W (w205776 g (Y j))) n' = (w.v485645 p).b (w851296 w.W (Y j)) n := fun j => by
    rw [← w700113 g (w820612 j), w058570.v050755]
    exact w.tov166225.w115964 p g _ n
  have e2 : g • w381257 Finset.univ (fun j => w851296 w.W (Y j)) =
      ((Finset.univ : Finset (Fin N)).toList.map fun j => w851296 w.W (w205776 g (Y j))).foldr (· ⊞₂ ·) 0 := by
    rw [w093033]
    unfold w381257
    congr 1
    apply List.map_congr_left
    intro j _
    exact w700113 g (w820612 j)
  simp only [e1] at hlist
  rw [Finset.sum_map_toList, ← e2, w058570.v050755, w.tov166225.w115964 p g _ n, w046396] at hlist
  have h0 : (w851296 w.W (fun ω j => Y j ω)).v463997 = 0 := (w.W.w292090 (w437213 w788170)).1
  have hnb : w225675 (w851296 w.W (fun ω j => Y j ω)) ≤ √(N * T) := by
    have h2 := w761826 (W := w.W) hY.1
    rw [w757326] at h2
    rw [← Real.sqrt_sq (w603083 _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have hdn : 0 ≤ dist n v887503.o := dist_nonneg
  have hbv : (w.v485645 p).b (w851296 w.W (fun ω j => Y j ω)) n ≤ √(N * T) * dist n v887503.o := by
    calc (w.v485645 p).b (w851296 w.W (fun ω j => Y j ω)) n ≤ |(w.v485645 p).b (w851296 w.W (fun ω j => Y j ω)) n| :=
          le_abs_self _
      _ ≤ w225675 (w851296 w.W (fun ω j => Y j ω)).w219048 * dist n v887503.o := (w.v485645 p).w459121 _ n
      _ = w225675 (w851296 w.W (fun ω j => Y j ω)) * dist n v887503.o := by rw [w738729 h0]
      _ ≤ √(N * T) * dist n v887503.o := mul_le_mul_of_nonneg_right hnb hdn
  have hθs : N * θ ≤ ∑ j : Fin N, (w.v485645 p).b (w851296 w.W (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have w916902 : 0 ≤ w.w809109 := le_trans (by positivity) w.w284840
  have w818485 : 0 < ε ^ 2 := by positivity
  have w463900 : 0 ≤ Real.log (100 * N * (T + 1) / ε ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ w818485]
    nlinarith
  have w162762 : 0 ≤ 10 ^ 6 * w.w809109 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w916902) (by positivity))
      (by linarith)) hε.le) w463900
  have hε0 : 0 ≤ 10 * N * ε * dist n v887503.o := by positivity
  have w354342 : (√(N * T) + 10 * N * ε) * dist n v887503.o = √(N * T) * dist n v887503.o + 10 * N * ε * dist n v887503.o := by
    ring
  linarith

end w883580.Field.v690086
