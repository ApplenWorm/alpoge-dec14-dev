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
  simp only [v259673] at h
  exact Fin.ext (by omega)

def den : v921748 → v998482
  | .fin _ => 1
  | .inf u => w220534 u
theorem w326862 (𝔭 : v921748) (X Y : w453644) : 𝔭.v489398 X Y = den 𝔭 • X + 𝔭.v490912 • Y := by
  cases 𝔭 <;> simp [v921748.v489398, den, v921748.v490912]
theorem w202302 {𝔭 : v921748} (h : 𝔭.v364617 R) : R.v860484 𝔭.v490912 ∧ R.v860484 (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, w913560.w058786 1⟩, ⟨w913560.w058786 1, h.2.1⟩]
theorem w421834 {𝔭 : v921748} (h : 𝔭.v364617 R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.v490912 i) (den 𝔭 i) ∧ ∀ v, 𝔭.v490912 i ≠ v259673 k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]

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
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (v232698.w668408.w809363 hy.1).1).sub ((v232698.w668408.w809363 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, w913560.w508728.eventually_gt_atTop 0] with i hi w513829
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.w556291 Z α γ w (k + 1) (v259673 k) a)

abbrev w370625 (S : v232698 R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

theorem v753975 (i : ℕ) : v940746 S.d (F.E i) (w370625 S a i) (S.d.D (F.w882505 i)) (w903466.w225675 (F.w882505 i).w219048) where
  w858857 v := by rw [F.w858857, v259673, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.w316874 _ (F.rep.1.fin i)
  norm v := by
    have w219048 : (F.g v i • F.w882505 i).w219048 = F.g v i • (F.w882505 i).w219048 := by
      rw [w058570.v050755, w560912.w219048, w058570.w882102]; rfl
    rw [F.z, w219048, w903466.w225675, w903466.w225675, ← dist_smul (F.g v i) (F.w882505 i).w219048 0, w058570.v050755 _ _ 0,
      w058570.w396783]

theorem w023104 (i : ℕ) : (F.E i).z 0 = F.w882505 i := by
  rw [F.z, F.w425330 0 rfl, Pi.one_apply, one_smul]

theorem w165876 : Tendsto (fun i => w023137 S.c₀ (k + 1) (w370625 S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.w634693]
  exact w141729 _ _ _ (v227764 S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem w566897 {u : ℕ → ℕ} (hu : (v921748.fin u).v364617 R) (hy : S.v208099 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).v892529 (v385319 (u i, 1))) :
    (v921748.fin u).depth R * w225675 x ^ 2 - k * ((v921748.fin u).depth R * w225675 (S.v311397 a (S.K Z w)) * w225675 x) + S.ht y -
      (k + 1) * S.ht F.w882505 ≤ (v921748.fin u).depth R * (S.v485645 _).w427330 x ((S.v485645 (.fin u)).ν (S.v311397 a (S.K Z w))) := by
  have zero : (v921748.fin 1).depth R = 0 := by
    simpa [v921748.depth, v921748.u, w913560.v115716] using w913560.v999886 (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have w464261 := S.w140549 u 1 u 1 x (S.v311397 a (S.K Z w)) (by simp) hu zero (w913560.w058786 1) (by simp)
  rw [Nat.cast_one, one_smul] at w464261
  rw [← w464261]
  refine w812419 hy F.rep (w019688 hu).1 (S.w495121 hu.2.1 hy F.rep) (w165876 F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [w023104, v921748.u] using (v753975 F i).fin S.hA.w720736 hi

theorem w783795 {u : ℕ → ℕ} (hu : (v921748.inf u).v364617 R) (hy : S.v208099 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).v892529 (v385319 (1, u i)) ∧ w904492.w327685 (y i) (F.E i).w492462) :
    (v921748.inf u).depth R * w225675 x ^ 2 - k * ((v921748.inf u).depth R * w225675 (S.v311397 a (S.K Z w)) * w225675 x) + S.ht y -
      (k + 1) * S.ht F.w882505 ≤ (v921748.inf u).depth R * (S.v485645 _).w427330 x ((S.v485645 (.inf u)).ν (S.v311397 a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) ((k + 1) * w370625 S a i) ∧ w904492.w327685 (F.w882505 i) (w370625 S a i) ∧
      (((k + 1) * w370625 S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (w370625 S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, v227764 S (2 * a)] with i e hi hr
    have w641148 : (((k + 1) * w370625 S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, w641148, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) w641148, ?_⟩
    · simpa [w904492.v999155.w492462, F.range, w370625] using e.2
    · simpa only [w023104, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (w019688 hu).1.mul
    ((S.w894015 hu).w731718 x (S.v311397 a (S.K Z w)) y F.w882505 _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine w812419 hy F.rep (w019688 hu).1
    (G := fun i => S.d.w731718 (y i) (F.w882505 i) ((k + 1) * w370625 S a i) (w370625 S a i) (u i)) (lim.congr' ?_)
    (w165876 F) k ?_
  · filter_upwards [log] with i hi
    simp only [v921748.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [w023104, v921748.u] using (v753975 F i).v467638 S.hA.w720736 hi

theorem w464335 {𝔭 : v921748} (h : 𝔭.v364617 R) (hy : S.v208099 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).v892529 (v385319 (𝔭.v490912 i, den 𝔭 i)) ∧ w904492.w327685 (y i) (F.E i).w492462) :
    𝔭.depth R * w225675 x ^ 2 - k * (𝔭.depth R * w225675 (S.K Z w) * w225675 x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.v485645 𝔭).w427330 x ((S.v485645 𝔭).ν (S.v311397 a (S.K Z w))) := by
  have main : 𝔭.depth R * w225675 x ^ 2 - k * (𝔭.depth R * w225675 (S.v311397 a (S.K Z w)) * w225675 x) + S.ht y -
      (k + 1) * S.ht F.w882505 ≤ 𝔭.depth R * (S.v485645 𝔭).w427330 x ((S.v485645 𝔭).ν (S.v311397 a (S.K Z w))) := by
    cases 𝔭
    exacts [w566897 F h hy (e.mono fun _ => And.left), w783795 F h hy e]
  have depth := (w019688 h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.w445673 a _, S.w579976 hy, F.ht]

end w357961.w075803.w693700
