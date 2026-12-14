import P.M86068

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857

namespace w949530
open Complex
open scoped Real

theorem w062932 (Λ : Type) [Finite Λ] [AddAction ℤ Λ] : ∃ (k : ℕ) (y : Fin k → Λ) (e : Fin k → ℕ),
    (∀ i, 0 < e i ∧ ∀ m : ℤ, m +ᵥ y i = y i ↔ (e i : ℤ) ∣ m) ∧ ∀ x, ∃! i, ∃ m : ℤ, m +ᵥ y i = x := by
  obtain ⟨k, ⟨ε⟩⟩ := Finite.exists_equiv_fin (AddAction.orbitRel.Quotient ℤ Λ)
  have hp : ∀ (y : Λ) (m : ℤ), m +ᵥ y = y ↔ (AddAction.period (1 : ℤ) y : ℤ) ∣ m := fun y m => by
    rw [← AddAction.zsmul_vadd_eq_iff_period_dvd, zsmul_eq_mul, mul_one, Int.cast_id]
  refine ⟨k, fun i => (ε.symm i).out, fun i => AddAction.period (1 : ℤ) (ε.symm i).out, fun i => ⟨?_, hp _⟩,
    fun x => ⟨ε (Quotient.mk _ x), ?_, ?_⟩⟩
  · obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℤ => m +ᵥ (ε.symm i).out
    have h' : (-b + a) +ᵥ (ε.symm i).out = (ε.symm i).out := by rw [add_vadd, h, neg_vadd_vadd]
    refine Nat.pos_of_ne_zero fun h0 => hab ?_
    dsimp only at h0
    rw [hp, h0, Nat.cast_zero, zero_dvd_iff] at h'
    omega
  · simp only [Equiv.symm_apply_apply]
    exact AddAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk _ x)).symm)
  · rintro i ⟨m, hm⟩
    rw [← ε.symm_apply_eq, ← Quotient.out_eq (ε.symm i)]
    exact (Quotient.sound (AddAction.orbitRel_apply.2 ⟨m, hm⟩)).symm

variable {Y : Type} [TopologicalSpace Y] {q : Y → ℂ} {r : ℝ} {y₀ : Y} {G : ℂ → Y}

def w773758 (r : ℝ) : Set ℂ := {w | w.re < Real.log r}

theorem w596861 (hr : 0 < r) {w : ℂ} : exp w ∈ ball (0 : ℂ) r \ {0} ↔ w ∈ w773758 r := by
  simp [w773758, norm_exp, Real.lt_log_iff_exp_lt hr, exp_ne_zero]

theorem w026608 (w : ℂ) (m : ℤ) : w + m * (2 * π * I) ∈ w773758 r ↔ w ∈ w773758 r := by
  simp [w773758]

def w076961 (q : Y → ℂ) (r : ℝ) (y₀ : Y) (G : ℂ → Y) : Prop :=
  ContinuousOn G (w773758 r) ∧ (∀ w ∈ w773758 r, q (G w) = exp w) ∧ ∀ w ∉ w773758 r, G w = y₀

theorem w555359 (hr : 0 < r) (hq : IsCoveringMapOn q (ball 0 r \ {0})) (y₀ : Y) {w : ℂ}
    (hw : w ∈ w773758 r) {x : Y} (hx : q x = exp w) : ∃! G, w076961 q r y₀ G ∧ G w = x := by
  classical
  have hc : Convex ℝ (w773758 r) := convex_halfSpace_re_lt _
  have := hc.contractibleSpace ⟨w, hw⟩
  have := hc.locallyPathConnectedSpace
  obtain ⟨F, ⟨h0, hF⟩, hu⟩ := hq.existsUnique_continuousMap_lifts (A := w773758 r)
    ⟨fun a => exp a, by fun_prop⟩ (a₀ := ⟨w, hw⟩) hx fun a => (w596861 hr).2 a.2
  refine ⟨fun v => if h : v ∈ w773758 r then F ⟨v, h⟩ else y₀, ⟨⟨?_, fun v w573381 => ?_, fun v w573381 => ?_⟩, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun a => by simp [a.2]
  · simpa [w573381] using congrFun hF ⟨v, w573381⟩
  · simp [w573381]
  · simp [hw, h0]
  · rintro G ⟨⟨h1, h2, h3⟩, h4⟩
    have hG := hu ⟨(w773758 r).domRestrict G, h1.domRestrict⟩ ⟨h4, funext fun a => h2 a a.2⟩
    funext v
    by_cases w573381 : v ∈ w773758 r
    · simp [w573381, ← hG]
    · simp [w573381, h3 v w573381]

theorem w076961.shift (hG : w076961 q r y₀ G) (m : ℤ) : w076961 q r y₀ fun w => G (w + m * (2 * π * I)) :=
  ⟨hG.1.comp (by fun_prop) fun w hw => (w026608 w m).2 hw,
    fun w hw => by rw [hG.2.1 _ ((w026608 w m).2 hw), exp_add, exp_int_mul_two_pi_mul_I, mul_one],
    fun w hw => hG.2.2 _ fun h => hw ((w026608 w m).1 h)⟩

instance w266668 : AddAction ℤ {G // w076961 q r y₀ G} where
  vadd m G := ⟨fun w => G.1 (w + m * (2 * π * I)), G.2.shift m⟩
  zero_vadd G := Subtype.ext (funext fun w => congrArg G.1 (by simp))
  add_vadd m n G := Subtype.ext (funext fun w => congrArg G.1 (by push_cast; ring))

theorem v252452 (m : ℤ) (G : {G // w076961 q r y₀ G}) (w : ℂ) : (m +ᵥ G).1 w = G.1 (w + m * (2 * π * I)) := rfl

theorem w543933 (hr : 0 < r) (hq : IsCoveringMapOn q (ball 0 r \ {0}))
    (hf : ∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) (y₀ : Y) : Finite {G // w076961 q r y₀ G} := by
  have hw : ((Real.log r - 1 : ℝ) : ℂ) ∈ w773758 r := by
    rw [w773758, mem_ofPred_eq, ofReal_re]
    exact sub_one_lt _
  have := (hf _ ((w596861 hr).2 hw)).to_subtype
  refine Finite.of_injective (fun G => (⟨G.1 _, G.2.2.1 _ hw⟩ : q ⁻¹' {exp ((Real.log r - 1 : ℝ) : ℂ)}))
    fun G G' h => Subtype.ext ?_
  exact (w555359 hr hq y₀ hw (G.2.2.1 _ hw)).unique ⟨G.2, rfl⟩ ⟨G'.2, (congrArg Subtype.val h).symm⟩

theorem w333938 (e : ℕ) {s : ℂ} (hs : s ≠ 0) : exp (e * log s) = s ^ e := by rw [exp_nat_mul, exp_log hs]

theorem w324470 (hr : 0 < r) {e : ℕ} {s : ℂ} (hs : s ∈ w940834 e r) : e * log s ∈ w773758 r := by
  rw [← w596861 hr, w333938 e hs.1]
  exact ⟨by simpa using hs.2, pow_ne_zero _ hs.1⟩

omit [TopologicalSpace Y] in
theorem w394418 {e : ℕ} (hp : ∀ (n : ℤ) (w : ℂ), G (w + (e * n : ℤ) * (2 * π * I)) = G w) (w : ℂ) :
    G (e * log (exp w)) = G (e * w) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero w))
  rw [hn, ← hp n (e * w)]
  congr 1
  push_cast
  ring

theorem w554446 (hr : 0 < r) (hG : ContinuousOn G (w773758 r)) {e : ℕ}
    (hp : ∀ (n : ℤ) (w : ℂ), G (w + (e * n : ℤ) * (2 * π * I)) = G w) :
    ContinuousOn (fun s => G (e * log s)) (w940834 e r) := by
  intro s hs
  have ho : IsOpen (w773758 r) := isOpen_lt continuous_re continuous_const
  have h1 : ContinuousAt (fun w => G (e * w)) (log s) :=
    ContinuousAt.comp (g := G) (hG.continuousAt (ho.mem_nhds (w324470 hr hs))) (by fun_prop)
  refine ContinuousAt.continuousWithinAt ?_
  have h2 : map exp (𝓝 (log s)) = 𝓝 s := by
    rw [isOpenMap_exp.map_nhds_eq continuous_exp.continuousAt, exp_log hs.1]
  rw [ContinuousAt, ← h2, tendsto_map'_iff]
  exact Tendsto.congr (fun w => (w394418 hp w).symm) h1

end w949530

open w949530 Complex in
theorem w398607 : w315042 := by
  intro Y _ q r hr hq hf
  cases isEmpty_or_nonempty Y with
  | inl h => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun x => h.elim x⟩
  | inr h =>
  obtain ⟨y₀⟩ := h
  have := w543933 hr hq hf y₀
  obtain ⟨k, y, e, he, hy⟩ := w062932 {G // w076961 q r y₀ G}
  have hp : ∀ i (n : ℤ) (w : ℂ), (y i).1 (w + (e i * n : ℤ) * (2 * Real.pi * I)) = (y i).1 w := fun i n w => by
    rw [← v252452, ((he i).2 _).2 (dvd_mul_right _ _)]
  have hq' : ∀ i, ∀ s ∈ w940834 (e i) r, q ((y i).1 (e i * log s)) = s ^ e i := fun i s hs => by
    rw [(y i).2.2.1 _ (w324470 hr hs), w333938 _ hs.1]
  refine ⟨k, e, fun i s => (y i).1 (e i * log s), fun i => ⟨(he i).1, w554446 hr (y i).2.1 (hp i),
    hq' i⟩, fun x hx => existsUnique_of_exists_of_unique ?_ ?_⟩
  · have hx0 : exp (log (q x)) = q x := exp_log hx.2
    obtain ⟨G, ⟨hG, w860779⟩, -⟩ := w555359 hr hq y₀ ((w596861 hr).1 (hx0.symm ▸ hx)) hx0.symm
    obtain ⟨i, ⟨m, hm⟩, -⟩ := hy ⟨G, hG⟩
    have he0 : (e i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (he i).1.ne'
    refine ⟨(i, exp ((log (q x) + m * (2 * Real.pi * I)) / e i)), ⟨exp_ne_zero _, ?_⟩, ?_⟩
    · rw [← norm_pow, ← exp_nat_mul, mul_div_cancel₀ _ he0, exp_add, exp_int_mul_two_pi_mul_I, mul_one, hx0]
      simpa using hx.1
    · dsimp only
      rw [w394418 (hp i), mul_div_cancel₀ _ he0, ← v252452, hm]
      exact w860779
  · rintro ⟨i, s⟩ ⟨j, t⟩ ⟨hs, hsx⟩ ⟨ht, htx⟩
    dsimp only at hs hsx ht htx
    have hst : exp (e j * log t) = exp (e i * log s) := by
      rw [w333938 _ hs.1, w333938 _ ht.1, ← hq' i s hs, ← hq' j t ht, hsx, htx]
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 hst
    have hw := w324470 hr hs
    have hij : m +ᵥ y j = y i := Subtype.ext <|
      (w555359 hr hq y₀ hw ((y i).2.2.1 _ hw)).unique
        ⟨(m +ᵥ y j).2, by rw [v252452, ← hm, htx, hsx]⟩ ⟨(y i).2, rfl⟩
    obtain rfl : j = i := (hy (y i)).unique ⟨m, hij⟩ ⟨0, zero_vadd _ _⟩
    obtain ⟨n, rfl⟩ := ((he j).2 m).1 hij
    have he0 : (e j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (he j).1.ne'
    have hl : log t = log s + n * (2 * Real.pi * I) := mul_left_cancel₀ he0 (by rw [hm]; push_cast; ring)
    rw [← exp_log hs.1, ← exp_log ht.1, hl, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

end w439130.w705092.v776857
