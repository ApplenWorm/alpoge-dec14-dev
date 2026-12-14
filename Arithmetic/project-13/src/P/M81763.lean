module

public import P.M26283
public import P.M19805
import P.M13140

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w261963
open w255221
variable {R : w913560} {σ : Type} [Fintype σ]

def v818318 (R : w913560) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem w108209 (z : σ → ℕ → ℝ) (α : σ) : w678855.v298554 R (v818318 R z) (z α) := fun k => ⟨(α, k), rfl⟩

def v240138 (W : w678855 R) (Z : σ → w453644) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → w453644), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.w247121 i) → W.w767388 (v818318 R z) P →
    R.v490046 Z₂ z → (∀ α, R.v341837 (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem w951764 {Z : σ → w453644} {z} (h : R.v490046 Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.v115716 (z α)) :
    ∃ H : Fin m → Set w675311, w913560.w686907 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.v341837 (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have w919816 := fun α => w529017 Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at w919816
  refine w413590 h.1 (fun b α i => u b i ^ k α) ?_
    (h.v482476 (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => w589682 (w919816 α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => w038148 hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _),
      fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((w913560.v999886 (w919816 α)).trans_lt (ht α))

theorem v950857 (W : w678855 R) {Z : σ → w453644} {z} (h : R.v490046 Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
    {e : ℝ} (st : v240138 W Z z k a e) {Ps : ℕ → Finset ℕ} (w054873 : ∀ i, Ps i ⊆ R.w247121 i)
    (w926297 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.w767388 (v818318 R z) P)
    (ok : (v921748.fin fun i => ∏ P ∈ Ps i, P).v364617 R) (G : Subgroup w675311)
    (hG : ∀ g ∈ G, ∀ α, R.v341837 (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧ dist p (W.ν _ (W.K Z a)) ≤ e := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : w675311)⟩
  obtain ⟨p, fix, w305471⟩ := v767560.w928693 (G := G) (W.ν (.fin fun i => ∏ P ∈ Ps i, P) (W.K Z a)) e
    fun g => by
      rw [Subgroup.smul_def, ← W.w628312 _ _ _ ok, W.w802798 _ _ _ fun α => ⟨_, h.w905906 α⟩, dist_comm]
      refine W.w093220 Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (w054873 i hP)).2) ok fun P hP => ?_
      refine st P _ (hP.mono fun i hi => w054873 i hi) (w926297 P hP) (h.smul g) fun α => ?_
      exact w184001 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, w305471⟩

theorem w455671 {a' b c : ℕ → ℕ} (W : w370565 R a' b c) {Z : σ → w453644} {z} (h : R.v490046 Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : v240138 W.tow678855 Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.v115716 (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (v921748.fin (u β)).v364617 R ∧ (v921748.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set w675311, w913560.w686907 H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, w054873, w892596, w926297⟩ := W.good (v818318 R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, w670458⟩ :=
    R.w107259 𝒢 w054873 w892596 1 (w913560.w058786 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (w054873 i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, w963259⟩ := w951764 h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw w670458 hcop hk ht
  have point := fun β => (hH.v019644 β).elim fun G hG => (v950857 W.tow678855 h st
    (fun i => (hPs β i).trans (w054873 i)) (fun P hP => w926297 P (hP.mono fun i hi => hPs β i hi))
    (w865311 hw (w670458 β)) G fun g hg α => w963259 β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix w305471 using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨w865311 hw (w670458 β), w913560.v999886 (w670458 β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, w305471⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)

end w357961.w075803.w261963
