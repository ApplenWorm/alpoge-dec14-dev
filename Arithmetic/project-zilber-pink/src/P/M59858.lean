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
structure w556291 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w453644) (α γ : σ)
    (w : σ × Fin R.n → ℝ≥0) (k : ℕ) (N : Fin k → ℤ) (a : ℝ≥0) where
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

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w453644} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem w083346 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) :
    ∃ g : w675311, (u = 0 → g = 1) ∧
      ∀ δ, R.w327375 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : v998482) • Z γ) δ) := by
  have hb : ∃ C : ℝ, R.w098372 (fun i ω => u * Z γ i ω) fun i => C * Real.exp (z α i) / R.J i := by
    refine ⟨|(u : ℝ)|, w913560.w045432.mono' (w512847.w905906 γ).v746011
      (.of_forall fun _ => measureReal_nonneg) ?_⟩
    filter_upwards [hz, R.hU (R.w513829.eventually_gt_atTop 0)] with i hi w513829
    refine measureReal_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, Int.cast_mul, abs_mul] at hω
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hω) (abs_nonneg (u : ℝ))
    rw [le_div_iff₀ w513829, mul_assoc]
    gcongr
    rwa [← Real.exp_log w513829, ← Real.exp_add, Real.exp_le_exp]
  obtain ⟨w024166, w118672⟩ := w913560.w189246 w512847 α (fun _ x => u * x γ)
    (fun _ x y h => congrArg (u * ·) (h γ w713276.symm)) hb
  obtain ⟨g, hg⟩ := w913560.w334142 w512847.1 w024166.1 w118672
  refine ⟨if u = 0 then 1 else g, fun h => if_pos h, fun δ => ?_⟩
  split_ifs with h
  · subst h
    convert w913560.w327375.v419109 (Z δ) using 2 <;> funext i ω <;> by_cases hδ : δ = α <;> simp [hδ]
  · exact hg δ
theorem w466472 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w)
    (hN : Function.Injective N) (a) : Nonempty (S.w556291 Z α γ w k N a) := by
  choose g w425330 w481904 using fun v => w083346 w512847 w713276 hz (N v)
  let H := Finset.univ.sup fun v => v232916 (v272779 (N v))
  obtain ⟨y, rep, least⟩ := S.w279149 (S.K Z w)
  obtain ⟨w882505, w177215, le, -, w501155⟩ := rep.v311397 a
  exact ⟨{ g, w425330, w481904, w882505, rep := w177215, ht := le.trans_eq least
           E := fun i =>
             { g := fun v => w837720 ℚ (v272779 (N v))
               det := fun v => by simp [w837720, Matrix.det_fin_two]
               w560302 := fun v v' w573381 e => w573381 (hN (by simp [w837720] at e; exact_mod_cast e.symm))
               z := fun v => g v i • w882505 i
               R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
               int := fun v => w352097.w028290 (w501155 i) _
               w858857 := fun v => v272779 (N v)
               cast := fun _ => rfl
               one := fun _ => by simp [Matrix.det_fin_two]
               fin := fun v => (w177215.1.fin i).v481252 _
               H
               bound := fun v => Finset.le_sup (f := fun v => v232916 (v272779 (N v)))
                 (Finset.mem_univ v) }
           w858857 := fun _ _ => rfl, z := fun _ _ => rfl, range := fun _ _ => rfl
           H, w634693 := fun _ => rfl }⟩
namespace w556291
variable {S} (F : S.w556291 Z α γ w k N a)

private theorem w097416 (v : Fin k) :
    S.v208099 (fun i => (F.E i).z v) (F.g v • S.v311397 a (S.K Z w)).1 := by
  have e : (fun i => (F.E i).z v) = fun i => F.g v i • F.w882505 i := funext fun i => F.z i v
  rw [e]
  exact (F.rep.v481252 (F.g v)).1
private theorem w351979 : w199009 S F.E N F.H (k * (2 * a + 1)) where
  w858857 := F.w858857
  adm v := (F.w097416 v).1
  range := by
    filter_upwards [w353126.v227764 S (2 * a)] with i hi
    simp only [w904492.v999155.w492462, F.range, Fin.sum_const, smul_eq_mul]
    push_cast at hi ⊢
    nlinarith [hi, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  w634693 := F.w634693
private theorem w364765 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) {E} (hE : R.w648824 Z E) (v : Fin k) :
    S.v035323 (F.g v • S.K Z w) (w520973 S E α γ w (N v)) := by
  rw [S.w802798 Z (F.g v) w fun δ => ⟨_, w512847.w905906 δ⟩]
  exact S.w884959 (fun δ => ⟨_, (w512847.smul (F.g v)).w905906 δ⟩)
    ((w303219 hE w713276 (N v)).w930962 fun δ => (F.w481904 v δ).symm) w
private theorem w239831 {f : Fin k → ℕ × Nat.Primes → ℝ} {c : ℝ}
    (h : ∀ v, Tendsto (fun p => f v p / S.lam p.1) R.w113581 (𝓝 c)) :
    Tendsto (fun p => (∑ v, f v p) / S.lam p.1) R.w113581 (𝓝 (k * c)) := by
  simpa only [Finset.sum_div, Fin.sum_const, nsmul_eq_mul] using
    tendsto_finset_sum Finset.univ fun v _ => h v
private theorem w268954 (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) {E} (hE : R.w648824 Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.w420401 p.2 ((F.E p.1).z v)) (w520973 S E α γ w (N v) p)) /
      S.lam p.1) R.w113581 (𝓝 (k * dist (S.K Z w) (S.v311397 a (S.K Z w)))) := by
  refine w239831 fun v => ?_
  rw [dist_comm, ← w678855.w926535 S.v319415 (F.g v)]
  exact (S.w667377 (F.w097416 v)).w844922 (F.w364765 w512847 w713276 hE v)
private theorem w220673 : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, w903466.w225675 (S.A.w420401 p.2 ((F.E p.1).z v))) / S.lam p.1) R.w113581
      (𝓝 (k * w225675 (S.v311397 a (S.K Z w)))) := by
  refine w239831 fun v => ?_
  have e := w678855.w926535 S.v319415 (F.g v) (S.v311397 a (S.K Z w)) 0
  rw [w678855.w834850] at e
  simpa only [e] using (S.w667377 (F.w097416 v)).w795797
end w556291

theorem w467366 (hn : 0 < R.n) (F : S.w556291 Z α γ w k N a)
    (w512847 : R.v490046 Z z) (w713276 : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : v998482) (h₁ : R.v860484 s₁)
    (h₂ : R.v860484 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ w982633, R.v322820 (s₂ • Z α + s₁ • Z γ) w982633) :
    let z₀ := S.K Z w
    let w344057 := dist z₀ (S.v311397 a z₀)
    let m := v296260 R.n S.κ (fun j => w (α, j)) - v296260 R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.v208099 y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).v892529 (v385319 (s₁ i, s₂ i)) ∧
        w904492.w327685 (y i) (F.E i).w492462) ∧
      k * w225675 z₀ ^ 2 - m - k * w344057 * w225675 z₀ ≤ w225675 x * w225675 z₀ ∧ w225675 x ≤ k * w225675 z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤
        w344057 + √(2 * m / k) := by
  intro z₀ w344057 m
  have unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 := hs.mono fun _ hi => hi.1
  obtain ⟨E, hE⟩ := w913560.w104564 w512847.1 w512847.w519313
  have w745764 := hE.w381272 w713276 (χ := s₁) h₂ unit
  have sizes : ∀ δ, ∃ w468623, R.v322820 (Function.update Z α (s₂ • Z α + s₁ • Z γ) δ) w468623 :=
    fun δ => by by_cases hδ : δ = α <;> simp [hδ, hL, Exists.intro _ (w512847.w905906 δ)]
  have hzs := S.w884959 sizes w745764 w
  have w362796 : w225675 (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = w225675 z₀ := by
    refine tendsto_nhds_unique hzs.w795797
      ((S.w884959 (fun δ => ⟨_, w512847.w905906 δ⟩) hE w).w795797.congr' ?_)
    filter_upwards [S.w870895, hE.1, w745764.1] with p zeta w405995 point
    rw [w248558 zeta w405995 point w]
  obtain ⟨x, y, rep, w118672⟩ := F.w351979.w841282 h₁ h₂ hs
  have red := F.w351979.v040221 hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep
    (w118672.mono fun _ hi => hi.1)
  have w483221 := w353126.v006164 hk red hzs ((w522100 S hN _ _ s₁ s₂).mono fun _ hp => hp.1)
    (F.w268954 w512847 w713276 hE)
    (((w702817 S _).sub (w702817 S _)).congr fun p => (sub_div _ _ _).symm)
    (w709763 S w hE w713276 hN h₂ unit) (w067518 S w hn hE w713276 hN hw h₂ unit)
  rw [w362796] at w483221
  refine ⟨x, y, rep, w118672, w483221.1.trans ((le_abs_self _).trans
    ((w593988.w248048 x _).trans_eq (by rw [w362796]))), ?_, w483221.2⟩
  refine (le_of_tendsto_of_tendsto red.w795797 F.w220673
    ((w522100 S hN _ 0 s₁ s₂).mono fun p hp =>
      div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (S.w445673 a _) (Nat.cast_nonneg k))
end v232698

end w357961.w075803
