module
public import P.M60457
import P.M87716
import P.M43079
import P.M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466 v996350
namespace v232698
variable {R : w913560} (S : v232698 R)

section w502244
variable (u : ℕ → ℕ)

private abbrev w652370 (i : ℕ) : w456370 S.A := w767405 S.A (u i)

variable {S u}

private def w067722 (q : ∀ i, w405180 S.A (u i)) (n : S.w703009) : Prop := ∀ i ℓ, (q i).v724479 ℓ = n i ℓ.1

private theorem w711554 {q q' : ∀ i, w405180 S.A (u i)} {n n' : S.w703009} (h : w067722 q n) (h' : w067722 q' n')
    (i : ℕ) : S.w506045 u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [w506045, mul_pow, sq_abs, w405180.w375710, ← Finset.sum_coe_sort, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, h' i ℓ, w021575]; ring

private theorem w678355 {q : ∀ i, w405180 S.A (u i)} {n : S.w703009} (h : w067722 q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ v928440 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      w405180.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [w405180.b, ← Finset.sum_coe_sort, div_mul_eq_div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, w021575]; ring

private theorem w143885 : w067722 (S := S) (u := u) (fun _ => .v929462) fun _ _ => v887503.o := fun _ _ => rfl

private theorem w117881 (q : ∀ i, w405180 S.A (u i)) :
    ∃ n : S.w703009, w067722 q n ∧ ∀ i ℓ, (S.A.pl ℓ).w907786 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ v928440 (u i) then (q i).v724479 ⟨ℓ, h⟩ else v887503.o,
    fun i ℓ => by simp [ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [w405180.w154326 (q i) ⟨ℓ, h⟩, (S.A.pl ℓ).w464316]

private theorem w818195 {q : v930451 S (S.w652370 u)} {n : S.w703009} (h : w067722 q.val n)
    (w907786 : ∀ i ℓ, (S.A.pl ℓ).w907786 (n i ℓ) = 0) : S.w768461 u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨w907786, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [w711554 h w143885]
  exact pow_le_pow_left₀ (by positivity) hi 2

private def w768461.pre {n : S.w703009} (h : S.w768461 u n) : v930451 S (S.w652370 u) where
  val i := w405180.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1
  bdd := by
    obtain ⟨C, hC⟩ := h.2
    refine ⟨√C, hC.mono fun i hi => ?_⟩
    rw [w711554 (q := fun i => w405180.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1) (fun _ _ => rfl)
      w143885] at hi
    exact (le_abs_self _).trans (Real.abs_le_sqrt hi)

open Classical in
private def w824848 (n : S.w703009) : w977758 S (S.w652370 u) :=
  if h : S.w768461 u n then w758492.mk h.pre else w758492.mk v930451.v929462

private theorem w888159 {q : v930451 S (S.w652370 u)} {n : S.w703009} (h : w067722 q.val n) (hn : S.w768461 u n) :
    w824848 n = w758492.mk q := by
  simp only [w824848, hn, ↓reduceDIte]
  exact w758492.v767143 (.of_forall fun i => w405180.ext fun ℓ => (h i ℓ).symm)

private theorem w308324 (H : ∀ᶠ i in (R.U : Filter ℕ), (S.w652370 u i).v602443) :
    w534041 u (w960630 H) w824848 where
  surj p := by
    obtain ⟨q, rfl⟩ := w758492.v011895 p
    obtain ⟨n, hq, w907786⟩ := w117881 q.val
    exact ⟨n, w818195 hq w907786, w888159 hq (w818195 hq w907786)⟩
  w832431 n n' hn hn' := by
    rw [w888159 (q := hn.pre) (fun _ _ => rfl) hn, w888159 (q := hn'.pre) (fun _ _ => rfl) hn']
    exact ((w758492.w844922 hn.pre hn'.pre).pow 2).congr fun i =>
      (w711554 (q := hn.pre.val) (q' := hn'.pre.val) (fun _ _ => rfl) (fun _ _ => rfl) i).symm
  w827110 g n hn := by
    have hc : w067722 (hn.pre.v481252 g).val fun i ℓ => g i • n i ℓ := fun _ _ => rfl
    have hg := w818195 hc fun i ℓ => (S.A.w713460 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hg, ?_⟩
    change g • w824848 n = w824848 _
    rw [w888159 (q := hn.pre) (fun _ _ => rfl) hn, w888159 hc hg]
    exact v691370 g _
  w284144 x y hy := by
    obtain ⟨-, hb, hx⟩ := hy
    have hc : w067722 (w894376 H ⟨y, hb⟩).val
        fun i ℓ => (S.A.pl ℓ).v885041 (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := w818195 hc fun i ℓ => ((S.A.pl ℓ).w453492 _ 0).2.1
    refine ⟨hn, ?_⟩
    change w716396 H x.1 = _
    rw [hx, w888159 hc hn]
    exact w196292 H _
  w949475 x y n hy hn := by
    obtain ⟨-, hb, hx⟩ := hy
    change Tendsto _ _ (𝓝 (w705387 x.1 (w824848 n)))
    rw [hx, w888159 (q := hn.pre) (fun _ _ => rfl) hn]
    exact (w558523 H ⟨y, hb⟩ hn.pre).congr fun i =>
      (w678355 (q := hn.pre.val) (fun _ _ => rfl) (y i) i).symm

end w502244

theorem w321175 (u : ℕ → ℕ) :
    ∃ v : S.w537143, ∃ pt : S.w703009 → v.B, (v921748.fin u).v364617 R → v.v602443 ∧ w534041 u v pt := by
  by_cases ok : (v921748.fin u).v364617 R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.w652370 u i).v602443 :=
      ok.1.mono fun i hi => w814765 S.A hi
    exact ⟨w960630 H, w824848, fun _ => ⟨w177604 H, w308324 H⟩⟩
  · exact ⟨w960630 (T := fun _ => w767405 S.A 2) (.of_forall fun _ => w814765 S.A le_rfl),
      fun _ => w758492.mk v930451.v929462, fun h => absurd h ok⟩
end v232698

end w357961.w075803
