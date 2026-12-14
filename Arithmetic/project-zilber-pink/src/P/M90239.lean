module
public import P.M59858
public import P.M10585
import P.M18668

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w693700
variable {R : w913560} {S : v232698 R}

def v259673 (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem w877747 (k : ℕ) : Function.Injective (v259673 k) := fun v w h => by
  simp only [v259673, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def den : v921748 → v998482
  | .fin _ => 1
  | .inf u => w220534 u
theorem w326862 (𝔭 : v921748) (X Y : w453644) : 𝔭.v489398 X Y = den 𝔭 • X + 𝔭.v490912 • Y := by
  cases 𝔭 <;> simp [v921748.v489398, v921748.v490912, den]
theorem w202302 {𝔭 : v921748} (h : 𝔭.v364617 R) : R.v860484 𝔭.v490912 ∧ R.v860484 (den 𝔭) := by
  cases 𝔭 with
  | fin u => exact ⟨h.2.1, w913560.w058786 1⟩
  | inf u => exact ⟨w913560.w058786 1, h.2.1⟩
theorem w421834 {𝔭 : v921748} (h : 𝔭.v364617 R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.v490912 i) (den 𝔭 i) ∧ ∀ v, 𝔭.v490912 i ≠ v259673 k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v w573381 => ?_⟩
    simp only [v921748.v490912, den, v259673, w220534, v921748.u, Pi.one_apply, mul_one] at w573381 hi
    omega
  | inf u =>
    refine ⟨?_, isCoprime_one_left, fun v w573381 => ?_⟩
    · simp only [den, w220534, v921748.u] at hi ⊢
      omega
    · simp only [v921748.v490912, den, v259673, w220534, v921748.u, Pi.one_apply] at w573381 hi
      nlinarith

theorem w019688 {𝔭 : v921748} (h : 𝔭.v364617 R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.w457222

theorem w812419 {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.v208099 y x.1) (hz : S.v208099 z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * w903466.w225675 (y i).w219048 ^ 2 -
      k * (L i * w903466.w225675 (z i).w219048 * w903466.w225675 (y i).w219048) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * w225675 x ^ 2 - k * (l * w225675 c * w225675 x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (v232698.v208099.w795797 hy).2.1
  have nz := (v232698.v208099.w795797 hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add (v232698.w668408.w809363 hy.1).1).sub
    ((v232698.w668408.w809363 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, w885716 S, w913560.w508728.eventually_gt_atTop 0] with i hi hl hj
  have hs : 0 < (S.lam i : ℝ) ^ 2 * R.J i := by positivity
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hi hs.le)
  field_simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.w556291 Z α γ w (k + 1) (v259673 k) a)

abbrev w370625 (S : v232698 R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

private theorem w225110 {A : v746865} (g : w354531) (y : A.M.F) :
    w903466.w225675 (A.tow058570.v481252 g y).w219048 = w903466.w225675 y.w219048 := by
  have e : ∀ z, w903466.w225675 (A.tow058570.v481252 g z) = w903466.w225675 z := fun z => by
    rw [w903466.w225675, w903466.w225675]
    conv_lhs => rw [← A.tow058570.w396783 g]
    exact (A.tow058570.w342734 g).dist_eq _ _
  simp only [w560912.w219048]
  rw [w058570.w882102, ← w058570.w136304, e]

theorem v753975 (i : ℕ) : v940746 S.d (F.E i) (w370625 S a i) (S.d.D (F.w882505 i)) (w903466.w225675 (F.w882505 i).w219048) where
  w858857 v := by simp [F.w858857, v259673]
  range := F.range i
  height v := by
    rw [F.z]
    exact S.d.w316874 _ (F.rep.1.fin i)
  norm v := by
    rw [F.z]
    exact w225110 _ _

theorem w023104 (i : ℕ) : (F.E i).z 0 = F.w882505 i := by
  rw [F.z, F.w425330 0 (by simp [v259673])]
  exact one_smul _ _

theorem w165876 : Tendsto (fun i => w023137 S.c₀ (k + 1) (w370625 S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.w634693]
  exact w141729 _ _ _ (v227764 S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem w566897 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) (hy : S.v208099 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).v892529 (v385319 (u i, 1))) :
    (v921748.fin u).depth R * w225675 x ^ 2 - k * ((v921748.fin u).depth R * w225675 (S.v311397 a (S.K Z w)) * w225675 x) + S.ht y -
      (k + 1) * S.ht F.w882505 ≤ (v921748.fin u).depth R * (S.v485645 _).w427330 x ((S.v485645 (.fin u)).ν (S.v311397 a (S.K Z w))) := by
  have key := w812419 hy F.rep (w019688 hu).1 (S.w495121 (v := u) hu.2.1 hy F.rep) (w165876 F) k (by
    filter_upwards [e, hu.1] with i w070244 hi
    simpa only [w070244, w023104, v921748.u] using (v753975 F i).fin S.hA.w720736 hi)
  have one : (v921748.fin fun _ => 1).depth R = 0 := w913560.v999886 (by simp [v921748.u])
  rwa [S.w140549 u (fun _ => 1) u 1 x _ (fun i => by simp) hu one (by exact w913560.w058786 1)
    (.of_forall fun _ => one_ne_zero), Nat.cast_one, one_smul] at key

theorem w783795 {u : ℕ → ℕ} (hu : (v921748.inf u).v364617 R) (hy : S.v208099 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).v892529 (v385319 (1, u i)) ∧ w904492.w327685 (y i) (F.E i).w492462) :
    (v921748.inf u).depth R * w225675 x ^ 2 - k * ((v921748.inf u).depth R * w225675 (S.v311397 a (S.K Z w)) * w225675 x) + S.ht y -
      (k + 1) * S.ht F.w882505 ≤ (v921748.inf u).depth R * (S.v485645 _).w427330 x ((S.v485645 (.inf u)).ν (S.v311397 a (S.K Z w))) := by
  have hac : ∀ i, 0 < (fun _ => 1 : ℕ → ℕ) i ∧ (fun _ => 1 : ℕ → ℕ) i ≤ max (u i) 1 :=
    fun i => ⟨one_pos, le_max_right _ _⟩
  have hc : R.v860484 (w220534 fun i => max (u i) 1) := by
    refine hu.2.1.elim fun C hC => ⟨C, ?_⟩
    filter_upwards [hC, hu.1] with i hi h2
    simpa [w220534, v921748.u, max_eq_left (show 1 ≤ u i by simp only [v921748.u] at h2; omega)] using hi
  have w118672 : ∀ᶠ i in (R.U : Filter ℕ), max (u i) 1 = u i :=
    hu.1.mono fun i hi => max_eq_left (by simp only [v921748.u] at hi; omega)
  have size := v227764 S (2 * a)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) ((k + 1) * w370625 S a i) ∧ w904492.w327685 (F.w882505 i) (w370625 S a i) ∧
      (((k + 1) * w370625 S a i : ℕ) : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i ∧
      (w370625 S a i : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i := by
    filter_upwards [e, size] with i w070244 hi
    have hR : (F.E i).w492462 = (k + 1) * w370625 S a i := by
      simp only [w904492.v999155.w492462, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hz := (F.E i).int 0
    rw [w023104, F.range] at hz
    refine ⟨hR ▸ w070244.2, hz, ?_, ?_⟩
    · push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    · exact hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left (Nat.cast_nonneg k))) (Nat.cast_nonneg _))
  have key := w812419 hy F.rep (w019688 hu).1 (S.w608618 hac hc hy F.rep hρ) (w165876 F) k (by
    filter_upwards [e, hu.1, w118672] with i w070244 hi hs
    simpa only [w070244.1, hs, Nat.cast_one, div_one, w023104, v921748.u] using (v753975 F i).v467638 S.hA.w720736 hi)
  have hξ : R.v115716 (fun i => Real.log ((max (u i) 1 : ℕ) / ((fun _ => 1 : ℕ → ℕ) i : ℕ))) =
      1 * (v921748.inf u).depth R := by
    rw [one_mul]
    refine w913560.v999886 ((w019688 hu).1.congr' (w118672.mono fun i hi => ?_))
    simp [hi, v921748.u]
  rwa [S.w786942 hac hc u 1 x _ hu hξ, one_smul] at key

theorem w464335 {𝔭 : v921748} (h : 𝔭.v364617 R) (hy : S.v208099 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).v892529 (v385319 (𝔭.v490912 i, den 𝔭 i)) ∧ w904492.w327685 (y i) (F.E i).w492462) :
    𝔭.depth R * w225675 x ^ 2 - k * (𝔭.depth R * w225675 (S.K Z w) * w225675 x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.v485645 𝔭).w427330 x ((S.v485645 𝔭).ν (S.v311397 a (S.K Z w))) := by
  have base : 𝔭.depth R * w225675 x ^ 2 - k * (𝔭.depth R * w225675 (S.v311397 a (S.K Z w)) * w225675 x) + S.ht y -
      (k + 1) * S.ht F.w882505 ≤ 𝔭.depth R * (S.v485645 𝔭).w427330 x ((S.v485645 𝔭).ν (S.v311397 a (S.K Z w))) := by
    cases 𝔭 with
    | fin u => exact w566897 F h hy (e.mono fun i hi => by simpa [v921748.v490912, den] using hi.1)
    | inf u => exact w783795 F h hy (e.mono fun i hi => by simpa [v921748.v490912, den] using hi)
  have d0 := (w019688 h).2
  have n0 : 0 ≤ w225675 x := dist_nonneg
  have hc : k * (𝔭.depth R * w225675 (S.v311397 a (S.K Z w)) * w225675 x) ≤ k * (𝔭.depth R * w225675 (S.K Z w) * w225675 x) := by
    gcongr
    exact S.w445673 a _
  have hz : (k + 1) * S.ht F.w882505 ≤ (k + 1) * S.D (S.K Z w) := by
    gcongr
    exact F.ht
  linarith [S.w579976 hy]

end w357961.w075803.w693700
