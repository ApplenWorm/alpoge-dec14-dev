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
  obtain ⟨𝒢, w054873, w892596, w926297⟩ := W.good (v818318 d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, w670458⟩ := R.w107259 𝒢 w054873 w892596 N hN w595136 m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (w054873 i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, w963259⟩ := w951764 d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw w670458 hcop hr ht
  have point := fun β => (hH.v019644 β).elim fun G hG => (v950857 W.tow678855 (𝔖 := v818318 d)
    (fun i => (hPs β i).trans (w054873 i)) (fun P hP => w926297 P (hP.mono fun i hi => hPs β i hi))
    (w865311 hw (w670458 β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.w849682 α⟩) (d.w024166 (l β)) hr G
    fun g hg α => w963259 β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix w305471 using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨w865311 hw (w670458 β), w913560.v999886 (w670458 β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, w305471⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)

theorem w916868 (W : w678855 R) {𝔭 : v921748} (h : 𝔭.v364617 R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (w305471 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * w530770 x ω - w225675 x * e ≤ W.w427330 𝔭 x p := by
  have h₁ := W.w908617 𝔭 x (r • ω) h
  have h₂ := W.w091637 h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left w305471 (dist_nonneg : 0 ≤ w225675 x)
  rw [w593988.w760490] at h₁
  rw [dist_comm] at h₂
  linarith

theorem w514248 (W : w678855 R) {𝔭 : v921748} (h : 𝔭.v364617 R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (w305471 : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * w225675 ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.w791263 𝔭 _ h, w593988.w889675] at h₁
  linarith

theorem w766384 (W : w370565 R a b c) (d : w370565.w194980 R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.w156585 d x - v * (∑ k, w225675 (v407895 W d k)) * w225675 x ≤ ∑ k, s k * w530770 x (v407895 W d k) := by
  rw [w370565.w156585, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (w593988.w248048 x (v407895 W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold v407895 at this ⊢
  linarith

theorem w755088 (W : w370565 R a b c) (d : w370565.w194980 R) {N : ℕ → ℕ} (hN : R.v860484 (w220534 N))
    (w595136 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (w573381 : 0 < v) :
    ∃ τ : W.tow678855.v001272, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, w225675 (v407895 W d k) + w507849 R.n r * √W.tow678855.w020316) ∧
      ∀ x, W.w156585 d x - (v * ∑ k, w225675 (v407895 W d k) + (∑ k, d.t k) * (w507849 R.n r * √W.tow678855.w020316)) * w225675 x ≤
        τ.w464261 x := by
  choose B hB hB' using fun k => w241017 (d.w162176 k) w573381
  obtain ⟨m, l, hl⟩ := w759759 B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, w073250, w495215, off, fixed, w305471⟩ := w455671 W d hN w595136 l (div_pos w573381 hr') hr fibre
  set e := w507849 R.n r * √W.tow678855.w020316 with he
  have he0 : 0 ≤ e := by
    rw [he, w507849]
    positivity
  have w040689 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • v407895 W d (l β))) ≤ r * e := fun β =>
    (w305471 β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have w197232 : ∀ β, (v921748.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, w225675 (v407895 W d k) + e) := fun β => by
    have h₁ := w514248 W.tow678855 (ok β).1 _ _ (w040689 β)
    have h₂ : w225675 (v407895 W d (l β)) ≤ ∑ k, w225675 (v407895 W d k) :=
      Finset.single_le_sum (f := fun k => w225675 (v407895 W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) w573381.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => w073250 i h, w495215, fixed, _, w197232⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * w530770 x (v407895 W d (l β)) - v * (e * w225675 x) ≤ (v921748.fin (u β)).depth R * W.w427330 _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (w916868 W.tow678855 (ok β).1 x _ _ (w040689 β)) (div_pos w573381 hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * w530770 x (v407895 W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := w766384 W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ w225675 x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith

end w357961.w075803.w255221
