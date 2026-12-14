module

public import P.M45997
import P.M63356
import P.M11882
import P.M05683
import P.M87443

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466 w353126
namespace v232698
variable {R : w913560} (S : v232698 R)
structure w556291 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w453644) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → w675311
  w425330 : ∀ v, N v = 0 → g v = 1
  w481904 : ∀ v δ, R.w327375 (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : v998482) • Z γ) δ)
  w882505 : ℕ → S.A.M.F
  rep : S.v208099 w882505 (S.v311397 a (S.K Z w)).1
  ht : S.ht w882505 ≤ S.D (S.K Z w)
  E : ℕ → v746865.w494126 S.A k
  w858857 : ∀ i v, (E i).w858857 v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • w882505 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  w634693 : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem w083346 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : w675311, (u = 0 → g = 1) ∧
      ∀ δ, R.w327375 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : v998482) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have w118672 : Z α + (fun _ => u : v998482) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [w118672, Function.update_eq_self, one_smul]
    exact .v419109 _
  · have small : R.w098372 (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (w512847.w905906 γ).v746011.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, w913560.w508728.eventually_gt_atTop 0] with i hi w513829
      refine measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ w513829, ← Real.exp_log w513829, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨w024166, law⟩ := w913560.w189246 w512847 α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ w713276.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := w913560.w334142 w512847.1 w024166.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩

theorem w466472 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.w556291 Z α γ w k N a) := by
  choose g w425330 w481904 using fun v => w083346 w512847 w713276 hz (N v)
  obtain ⟨y, rep, least⟩ := S.w279149 (S.K Z w)
  obtain ⟨w882505, w177215, height, -, w501155⟩ := rep.v311397 a
  let D : ℕ → w904492.v999155 S.A.M k := fun i =>
    { g := fun v => w837720 ℚ (v272779 (N v))
      det := fun v => by simp [w837720, Matrix.det_fin_two]
      w560302 := fun v v' h => by simpa [w837720] using hN.ne h.symm
      z := fun v => g v i • w882505 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => w352097.w028290 (w501155 i) (g v i) }
  let E : ℕ → v746865.w494126 S.A k := fun i =>
    { D i with
      w858857 := fun v => v272779 (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (w177215.1.fin i).v481252 (g v i)
      H := Finset.univ.sup fun v => v232916 (v272779 (N v))
      bound := fun v => Finset.le_sup (f := fun v => v232916 (v272779 (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, w425330, w481904, w882505, w177215, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩

namespace w556291
variable {S} (F : S.w556291 Z α γ w k N a)

private theorem w097416 (v : Fin k) : S.v208099 (fun i => (F.E i).z v) (F.g v • S.v311397 a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.v481252 (F.g v)).1

private theorem w351979 : w199009 S F.E N F.H (k * (2 * a + 1)) where
  w858857 := F.w858857
  adm v := (F.w097416 v).1
  range := (v227764 S (2 * a)).mono fun i hi => by
    simp only [w904492.v999155.w492462, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  w634693 := F.w634693

private theorem w364765 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) {E} (hE : R.w648824 Z E) (v : Fin k) :
    S.v035323 (F.g v • S.K Z w) (w520973 S E α γ w (N v)) := by
  rw [S.w802798 Z _ w fun δ => ⟨_, w512847.w905906 δ⟩]
  exact S.w884959 (fun δ => ⟨_, (w512847.smul (F.g v)).w905906 δ⟩)
    ((w303219 hE w713276 (N v)).w930962 fun δ => (F.w481904 v δ).symm) w

private theorem w268954 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) {E} (hE : R.w648824 Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.w420401 p.2 ((F.E p.1).z v)) (w520973 S E α γ w (N v) p)) / S.lam p.1) R.w113581
      (𝓝 (k * dist (S.K Z w) (S.v311397 a (S.K Z w)))) := by
  have w038678 : ∀ v, Tendsto (fun p => dist (S.A.w420401 p.2 ((F.E p.1).z v)) (w520973 S E α γ w (N v) p) / S.lam p.1)
      R.w113581 (𝓝 (dist (S.K Z w) (S.v311397 a (S.K Z w)))) := fun v =>
    ((S.v319415.w926535 (F.g v) _ _).trans (dist_comm _ _)) ▸
      (w667377 (F.w097416 v)).w844922 (F.w364765 w512847 w713276 hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => w038678 v

private theorem w220673 : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, w903466.w225675 (S.A.w420401 p.2 ((F.E p.1).z v))) / S.lam p.1) R.w113581 (𝓝 (k * w225675 (S.v311397 a (S.K Z w)))) := by
  have w038678 : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => w903466.w225675 (S.A.w420401 p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.w113581 (𝓝 (w225675 (S.v311397 a (S.K Z w)))) := fun v => by
    rw [w225675, ← S.v319415.w926535 (F.g v), S.v319415.w834850]
    exact (w667377 (F.w097416 v)).w795797
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => w038678 v
end w556291

theorem w467366 (hn : 0 < R.n) (F : S.w556291 Z α γ w k N a)
    (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : v998482) (h₁ : R.v860484 s₁) (h₂ : R.v860484 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ w982633, R.v322820 (s₂ • Z α + s₁ • Z γ) w982633) :
    let z₀ := S.K Z w
    let w344057 := dist z₀ (S.v311397 a z₀)
    let m := v296260 R.n S.κ (fun j => w (α, j)) - v296260 R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.v208099 y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).v892529 (v385319 (s₁ i, s₂ i)) ∧ w904492.w327685 (y i) (F.E i).w492462) ∧
      k * w225675 z₀ ^ 2 - m - k * w344057 * w225675 z₀ ≤ w225675 x * w225675 z₀ ∧ w225675 x ≤ k * w225675 z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ w344057 + √(2 * m / k) := by
  intro z₀ w344057 m
  have unit := hs.mono fun _ hi => hi.1
  have w002935 := w678855.w889322.w845256 w512847
  obtain ⟨E, hE⟩ := w913560.w104564 w512847.1 w002935.2
  obtain ⟨x, y, rep, fibre⟩ := F.w351979.w841282 h₁ h₂ hs
  have hx := F.w351979.v040221 hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.v035323 _ (w039296 S E α γ w s₁ s₂) := S.w884959 (w002935.w381272 w713276 h₂ unit hL).1 (hE.w381272 w713276 h₂ unit) w
  have norm : w225675 (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = w225675 z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w593988.w803044, w593988.w803044]
    exact (S.v319415.w152492 (w002935.w381272 w713276 h₂ unit hL) w w).trans (S.v319415.w152492 w002935 w w).symm
  have w994276 := w522100 S hN (fun v p => S.A.w420401 p.2 ((F.E p.1).z v)) (fun v => w520973 S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, w305471⟩ := v006164 hk hx hz (w994276.mono fun _ hp => hp.1) (F.w268954 w512847 w713276 hE)
    (by simpa only [← sub_div] using (w702817 S fun j => w (α, j)).sub (w702817 S fun j => w (γ, j)))
    (w709763 S w hE w713276 hN h₂ unit) (w067518 S w hn hE w713276 hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, w305471⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (w593988.w248048 _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.w795797 F.w220673 (w994276.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.w445673 a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end v232698

end w357961.w075803
