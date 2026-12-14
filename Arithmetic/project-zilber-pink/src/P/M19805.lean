module
public import P.M06444

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w255221
variable {R : w913560} {a b c : ℕ → ℕ}

noncomputable def v407895 (W : w370565 R a b c) (d : w370565.w194980 R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.w683382 α = k} => d.Z α) fun p => top R.n 1 p.2

def v818318 (d : w370565.w194980 R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem w455671 (W : w370565 R a b c) (d : w370565.w194980 R) {N : ℕ → ℕ} (hN : R.v860484 (w220534 N))
    (w595136 : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (v921748.fin (u β)).v364617 R ∧ (v921748.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set w675311, w913560.w686907 H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • v407895 W d (l β))) ≤ w507849 R.n r * r * √W.tow678855.w020316 := by
  classical
  obtain ⟨𝒢, h𝒢, w892596, w926297⟩ := W.good (v818318 d) (Set.countable_range _)
  obtain ⟨Ps, hsub, hdisj, hN', w670458⟩ := R.w107259 𝒢 h𝒢 w892596 N hN w595136 m hw
  have w054873 : ∀ β i, Ps β i ⊆ R.w247121 i := fun β i => (hsub β i).trans (h𝒢 i)
  have hprime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (w054873 β i hP)).2
  set u : Fin m → ℕ → ℕ := fun β i => ∏ P ∈ Ps β i, P
  have w695145 : ∀ β i, 0 < u β i := fun β i => Finset.prod_pos fun P hP => (hprime β i P hP).pos
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i) := fun i β β' w713276 =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun Q hQ =>
      (Nat.coprime_primes (hprime β i P hP) (hprime β' i Q hQ)).2 fun hPQ =>
        Finset.disjoint_left.1 (hdisj i w713276) hP (hPQ ▸ hQ)
  obtain ⟨H, hH, w028350⟩ := w951764 d l w695145 hw w670458 hcop hr ht
  have w167635 : ∀ β, ∃ p : W.B (.fin (u β)), (∀ g ∈ H β, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • v407895 W d (l β))) ≤ w507849 R.n r * r * √W.tow678855.w020316 := by
    intro β
    obtain ⟨K, hK⟩ := hH.v019644 β
    have w562863 : ∀ g, g ∈ K ↔ g ∈ H β := fun g => by rw [← SetLike.mem_coe, hK]
    obtain ⟨p, fix, w305471⟩ := v950857 W.tow678855 (Ps := Ps β) (w054873 β)
      (fun P hP => w926297 P (hP.mono fun i hi => hsub β i hi)) (w865311 hw (w670458 β))
      (σ := {α // d.w683382 α = l β}) (by rw [Fintype.card_subtype]; exact d.card _)
      (fun α => ⟨fun k => ⟨(α.1, k), rfl⟩, d.w849682 α⟩) (d.w024166 (l β)) hr K
      fun g hg α => w028350 β g ((w562863 g).1 hg) α α.2
    exact ⟨p, fun g hg => fix g ((w562863 g).2 hg), w305471⟩
  choose pt hfix w752278 using w167635
  refine ⟨u, pt, fun β => ⟨w865311 hw (w670458 β), w913560.v999886 (w670458 β)⟩, hcop, fun β i => ?_,
    fun β i => Nat.Coprime.prod_left fun P hP =>
      (Nat.Prime.coprime_iff_not_dvd (hprime β i P hP)).2 (hN' β i P hP),
    ⟨H, hH, hfix⟩, w752278⟩
  exact Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP Q hQ w713276 =>
    Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hprime β i P hP) (hprime β i Q hQ)).2 w713276))
    fun P hP => (hprime β i P hP).squarefree

theorem w916868 (W : w678855 R) {𝔭 : v921748} (h : 𝔭.v364617 R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (w305471 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * w530770 x ω - w225675 x * e ≤ W.w427330 𝔭 x p := by
  have hb := W.w908617 𝔭 x (r • ω) h
  have hl := W.w091637 h x (W.ν 𝔭 (r • ω)) p
  rw [w593988.w760490] at hb
  rw [dist_comm] at hl
  nlinarith [mul_le_mul_of_nonneg_left w305471 (show 0 ≤ w225675 x from dist_nonneg)]

theorem w514248 (W : w678855 R) {𝔭 : v921748} (h : 𝔭.v364617 R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (w305471 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * w225675 ω + e := by
  have ht := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.w791263 𝔭 (r • ω) h, w593988.w889675] at ht
  linarith

theorem w766384 (W : w370565 R a b c) (d : w370565.w194980 R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.w156585 d x - v * (∑ k, w225675 (v407895 W d k)) * w225675 x ≤ ∑ k, s k * w530770 x (v407895 W d k) := by
  have key : ∀ k, d.t k * w530770 x (v407895 W d k) - v * w225675 (v407895 W d k) * w225675 x ≤ s k * w530770 x (v407895 W d k) := fun k => by
    have h1 := (le_abs_self ((d.t k - s k) * w530770 x (v407895 W d k))).trans_eq (abs_mul _ _)
    have h2 := mul_le_mul (hs k) ((w593988.w248048 x (v407895 W d k)).trans_eq (mul_comm _ _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hs k))
    nlinarith
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
  rw [Finset.sum_sub_distrib] at this
  simpa [w370565.w156585, v407895, Finset.sum_mul, Finset.mul_sum, mul_assoc] using this

theorem w755088 (W : w370565 R a b c) (d : w370565.w194980 R) {N : ℕ → ℕ} (hN : R.v860484 (w220534 N))
    (w595136 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (w573381 : 0 < v) :
    ∃ τ : W.tow678855.v001272, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, w225675 (v407895 W d k) + w507849 R.n r * √W.tow678855.w020316) ∧
      ∀ x, W.w156585 d x - (v * ∑ k, w225675 (v407895 W d k) + (∑ k, d.t k) * (w507849 R.n r * √W.tow678855.w020316)) * w225675 x ≤
        τ.w464261 x := by
  classical
  choose B hB using fun k => w241017 (d.w162176 k) w573381
  obtain ⟨m, l, hl⟩ := w759759 B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set e := w507849 R.n r * √W.tow678855.w020316 with w878028
  have he : 0 ≤ e := by rw [w878028, w507849]; positivity
  have ht : ∀ k, ∑ β with l β = k, (r : ℝ) * (v / r) < d.t k := fun k => by
    have := hl fun k' => if k' = k then (r : ℝ) * (v / r) else 0
    rw [Finset.sum_filter, this, mul_div_cancel₀ _ hr'.ne']
    simpa using (hB k).1
  obtain ⟨u, pt, w112801, hcop, w615162, hN', hfix, w752278⟩ := w455671 W d hN w595136 l (div_pos w573381 hr') hr ht
  have hm : (m : ℝ) * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this]
    exact Finset.sum_le_sum fun k _ => (hB k).1.le
  have hω : ∀ β, w225675 (v407895 W d (l β)) ≤ ∑ k, w225675 (v407895 W d k) := fun β =>
    Finset.single_le_sum (f := fun k => w225675 (v407895 W d k)) (fun k _ => dist_nonneg) (Finset.mem_univ _)
  refine ⟨⟨m, u, pt, fun β => (w112801 β).1, fun β β' w713276 => Eventually.of_forall fun i => hcop i w713276, w615162, hfix,
      v * (∑ k, w225675 (v407895 W d k) + e), fun β => ?_⟩, hN', hm, rfl, fun x => ?_⟩
  ·
    have h1 := w514248 W.tow678855 (w112801 β).1 (v407895 W d (l β)) (r : ℝ≥0) (w752278 β)
    push_cast at h1
    rw [(w112801 β).2, div_mul_eq_mul_div, div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_left h1 w573381.le, mul_le_mul_of_nonneg_left (hω β) (mul_nonneg w573381.le hr'.le)]
  ·
    have hx : 0 ≤ w225675 x := dist_nonneg
    have w220495 : ∀ β, v * w530770 x (v407895 W d (l β)) - v * e * w225675 x ≤ (v921748.fin (u β)).depth R * W.w427330 _ x (pt β) := by
      intro β
      have h := w916868 W.tow678855 (w112801 β).1 x (v407895 W d (l β)) (r : ℝ≥0) (w752278 β)
      push_cast at h
      rw [(w112801 β).2, div_mul_eq_mul_div, le_div_iff₀ hr', w878028]
      nlinarith [mul_le_mul_of_nonneg_left h w573381.le]
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => w220495 β
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have w423081 : ∑ β, v * w530770 x (v407895 W d (l β)) = ∑ k, (B k * v) * w530770 x (v407895 W d k) := by
      rw [hl fun k => v * w530770 x (v407895 W d k)]
      exact Finset.sum_congr rfl fun k _ => by ring
    have w605702 := w766384 W d (s := fun k => B k * v) (v := v)
      (fun k => abs_le.2 ⟨by linarith [(hB k).1], by linarith [(hB k).2]⟩) x
    have hmul := mul_le_mul_of_nonneg_right hm (mul_nonneg he hx)
    change _ ≤ ∑ β, (v921748.fin (u β)).depth R * W.w427330 _ x (pt β)
    nlinarith [hsum, w423081, w605702, hmul]

end w357961.w075803.w255221
