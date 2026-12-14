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

private theorem w067722.w711554 {q q' : ∀ i, w405180 S.A (u i)} {n n' : S.w703009} (h : w067722 q n) (h' : w067722 q' n')
    (i : ℕ) : S.w506045 u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [w352097.w226807, div_pow, w405180.w375710, w506045, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', w021575]
  ring

private theorem w067722.w678355 {q : ∀ i, w405180 S.A (u i)} {n : S.w703009} (h : w067722 q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ v928440 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      w405180.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [w405180.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, w021575]
  ring

private theorem w143885 : w067722 (S := S) (u := u) (fun _ => .v929462) fun _ _ => v887503.o := fun _ _ => rfl

private theorem w067722.w795175 {q : v930451 S (S.w652370 u)} {n : S.w703009} (h : w067722 q.val n)
    (w907786 : ∀ i ℓ, (S.A.pl ℓ).w907786 (n i ℓ) = 0) : S.w768461 u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨w907786, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.w711554 w143885]
  exact pow_le_pow_left₀ (by positivity) hi 2

private theorem w768461.w367667 {n : S.w703009} (h : S.w768461 u n) : ∃ q : v930451 S (S.w652370 u), w067722 q.val n := by
  obtain ⟨w907786, C, hC⟩ := h
  have coords : w067722 (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => w907786 i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.w711554 w143885] at hi
  exact Real.le_sqrt_of_sq_le hi

open Classical in
private def w824848 (n : S.w703009) : w977758 S (S.w652370 u) :=
  if h : S.w768461 u n then w758492.mk h.w367667.choose else w758492.mk v930451.v929462

private theorem w067722.w888159 {q : v930451 S (S.w652370 u)} {n : S.w703009} (h : w067722 q.val n) (hn : S.w768461 u n) :
    w824848 n = w758492.mk q := by
  rw [w824848, dite_eq_left hn]
  exact w758492.v767143 (.of_forall fun i => w405180.ext fun ℓ => (hn.w367667.choose_spec i ℓ).trans (h i ℓ).symm)

private theorem w117881 (q : ∀ i, w405180 S.A (u i)) :
    ∃ n : S.w703009, w067722 q n ∧ ∀ i ℓ, (S.A.pl ℓ).w907786 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ v928440 (u i) then (q i).v724479 ⟨ℓ, h⟩ else v887503.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).w154326 ⟨ℓ, h⟩, (S.A.pl ℓ).w464316]

private theorem w308324 (H : ∀ᶠ i in (R.U : Filter ℕ), (S.w652370 u i).v602443) :
    w534041 u (w960630 H) w824848 where
  surj p := by
    obtain ⟨q, rfl⟩ := w758492.v011895 p
    obtain ⟨n, h, w907786⟩ := w117881 q.val
    exact ⟨n, h.w795175 w907786, h.w888159 (h.w795175 w907786)⟩
  w832431 n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.w367667
    obtain ⟨q', h'⟩ := hn'.w367667
    rw [h.w888159 hn, h'.w888159 hn']
    exact ((w758492.w844922 q q').pow 2).congr fun i => (h.w711554 h' i).symm
  w827110 g n hn := by
    obtain ⟨q, h⟩ := hn.w367667
    have h' : w067722 (q.v481252 g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.w795175 fun i ℓ => (S.A.w713460 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.w888159 hn, h'.w888159 hn']
    exact v691370 g q
  w284144 x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : w067722 (w894376 H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).v885041 (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.w795175 fun i ℓ => ((S.A.pl ℓ).w453492 _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.w888159 hn]
    exact (congrArg (w716396 H) e).trans (w196292 H ⟨y, b⟩)
  w949475 x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.w367667
    rw [h.w888159 hn]
    change Tendsto _ _ (𝓝 (w705387 x.1 (w758492.mk q)))
    rw [e]
    exact (w558523 H ⟨y, b⟩ q).congr fun i => (h.w678355 (y i) i).symm
end w502244

theorem w321175 (u : ℕ → ℕ) :
    ∃ v : S.w537143, ∃ pt : S.w703009 → v.B, (v921748.fin u).v364617 R → v.v602443 ∧ w534041 u v pt := by
  by_cases h : (v921748.fin u).v364617 R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.w652370 u i).v602443 := h.1.mono fun i hi => w814765 S.A hi
    exact ⟨w960630 H, w824848, fun _ => ⟨w177604 H, w308324 H⟩⟩
  · let : v767560 PUnit := { w323410 := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul w675311 PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, w427330 := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end v232698

end w357961.w075803
