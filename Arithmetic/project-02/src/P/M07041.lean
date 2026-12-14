import P.M35039

namespace w439130.v240138
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
namespace w192637
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m k : ℕ} {Q : Fin m → v921748 K L} {d : Derivation K L L}
  {Δ : w194980 K L m} {W : ValuationSubring K}

theorem w727324 {R : Subring K} (g : Δ.w767388 R Q d k) (b : Bool) : Δ.ring R b ≤ w163803 R (Δ.φ b) :=
  w199476.2 ⟨fun _ => w264471, by rintro _ ⟨i, rfl⟩; exact g.integral b i⟩

theorem w575270 {R : Subring K} (g : Δ.w767388 R Q d k) {b : Bool} {c : w289150 K L m} (hc : c ∈ Δ.w961102 b) :
    c.val c.h ∈ Δ.ring R b := by
  obtain ⟨e, cg, hz, -⟩ := g.w667821 b c hc
  exact w510790 (fun _ => w394308) (e ▸ (g.mem b).2) hz fun i j => (cg.coeff i j).2

theorem w196662 (g : Δ.w767388 W.toSubring Q d k) {U : ValuationSubring L} (hU : w652623 W U) {b : Bool}
    (hb : Δ.φ b ∈ U) : ∃ c ∈ Δ.w961102 b, ∀ x ∈ c.ring W.toSubring, x ∈ U := by
  have le : ∀ x ∈ Δ.ring W.toSubring b, x ∈ U := fun x hx => w528226 hU hb (w727324 g b hx)
  obtain ⟨β, hβ, e⟩ := g.cover b
  have : ∃ c ∈ Δ.w961102 b, 1 ≤ U.valuation (c.val c.h) := by
    by_contra! c
    have := U.valuation.map_sum_lt one_ne_zero (s := Δ.w961102 b) (f := fun c => β c * c.val c.h) fun i hi => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (le _ (hβ i)))).trans_lt (c i hi)
    simp [e] at this
  obtain ⟨c, hc, h⟩ := this
  obtain ⟨e, -, hz, -⟩ := g.w667821 b c hc
  refine ⟨c, hc, fun x hx => (w199476 (C := U.toSubring)).2 ⟨fun a ha => (hU a).2 ha, ?_⟩ hx⟩
  rintro _ (rfl | rfl | rfl)
  · exact e ▸ hb
  · exact le _ hz
  · exact (U.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)

theorem w471595 {c : w289150 K L m} (g : c.w767388 W.toSubring Q) (h0 : c.val (derivative c.G) ≠ 0)
    {U : ValuationSubring L} (le : ∀ x ∈ c.ring W.toSubring, x ∈ U) {t : L} (ht : ∀ v, d v / v / t ∈ U) :
    c.v222264 Q d / t ∈ U := by
  have hφ : c.φ ∈ c.ring W.toSubring := w551681 (by simp)
  have hz : c.z ∈ c.ring W.toSubring := w551681 (by simp)
  have key : ∀ v, d v / t = d v / v / t * v := fun v => by
    rcases eq_or_ne v 0 with rfl | h
    · simp
    · field_simp
  have ht' : ∀ v ∈ U, d v / t ∈ U := fun v w573381 => key v ▸ mul_mem (ht v) w573381
  rcases hm : c.w538610 with _ | j
  · have e : c.v222264 Q d = d c.φ / c.val (derivative c.G) := by simp [w289150.v222264, w289150.v294300, hm]
    have r := v113546 d c.φ c.z c.G
    change d (c.val _) = c.val _ * _ + c.val _ * _ at r
    rw [g.root, map_zero] at r
    have G := fun i j => (g.coeff i j).1
    have v : ∀ p : K[X][Y], (∀ i j, (p.coeff i).coeff j ∈ W.toSubring) → c.val p ∈ U := fun p hp =>
      le _ (w510790 (fun _ => w394308) hφ hz hp)
    rw [e]
    obtain ⟨p, rfl | rfl | rfl, p0, -, hp⟩ := g.nodal
    · have : d c.φ / c.val (derivative c.G) = -(c.val (v608009 c.G))⁻¹ * d c.z := by
        field_simp
        linear_combination -r
      rw [this, mul_div_assoc]
      exact mul_mem (neg_mem (le _ hp)) (ht' _ (le _ hz))
    · rw [div_right_comm, div_eq_mul_inv]
      exact mul_mem (ht' _ (le _ hφ)) (le _ hp)
    · have H : c.val (w494919 c.G) = c.val (v608009 (v608009 c.G)) * c.val (derivative (derivative c.G)) -
          c.val (v608009 (derivative c.G)) ^ 2 := by simp only [w289150.val, w494919, map_sub, map_mul, map_pow]
      have r1 := v113546 d c.φ c.z (v608009 c.G)
      have r2 := v113546 d c.φ c.z (derivative c.G)
      rw [w678513] at r1
      change d (c.val _) = c.val _ * _ + c.val _ * _ at r1 r2
      have w833574 : d c.z = -(c.val (v608009 c.G) * d c.φ) / c.val (derivative c.G) := by
        field_simp
        linear_combination -r
      refine w758081 U (A := c.val (v608009 c.G)) (v _ (w039688 (w039688 G))) (v _ (w039688 (w928994 G)))
        (v _ (w928994 (w928994 G))) (ht (c.val (v608009 c.G))) (ht (c.val (derivative c.G))) (H ▸ p0) (H ▸ le _ hp) h0 ?_ ?_
      · rw [← key, r1, w833574, div_eq_mul_inv _ t, div_eq_mul_inv _ t]; generalize t⁻¹ = s; field_simp; ring
      · rw [← key, r2, w833574, div_eq_mul_inv _ t, div_eq_mul_inv _ t]; generalize t⁻¹ = s; field_simp; ring
  · have e : d (c.v294300 Q) = d c.φ := by simp [w289150.v294300, hm]
    have : c.v222264 Q d / t = (c.val (derivative c.G))⁻¹ * (d (c.v294300 Q) / c.v294300 Q / t) := by
      rw [w289150.v222264, e]; ring
    exact this ▸ mul_mem (le _ (g.point     j hm).1.2.2) (ht _)

theorem w399424 {R : Subring K} {c : w289150 K L m} (g : c.w767388 R Q) : c.v294300 Q ∈ c.ring R := by
  rcases hm : c.w538610 with _ | j
  · simp [w289150.v294300, hm]
  · simp only [w289150.v294300, hm, Option.elim]
    exact sub_mem (w551681 (by simp)) (w394308 ((g.point j hm).2.1 _ (by simp)).2)

theorem w368181 {R : Subring K} (g : Δ.w767388 R Q d k) (b : Bool) : Transcendental K (Δ.φ b) := by
  cases b
  · exact g.tr
  · exact fun c => g.tr (IsAlgebraic.inv_iff.1 c)

variable [IsAlgClosed K] [CharZero K] [w523590 K L]

theorem w290733 (h : w324517) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hφ : Transcendental K φ) {D p : K[X]} {i : ℕ}
    (hi : w883243 W.toSubring (D.coeff i)) (hp : ∀ n, (D * p).coeff n ∈ W) (n : ℕ) : p.coeff n ∈ W := by
  obtain ⟨V, hV⟩ := (h.closure K L W hW φ hφ).2.1
  obtain ⟨-, h1, -, h2⟩ := (h.basic K L W hW).2.2.1 V
  have h3 := (h2 φ hV).2
  obtain ⟨a, ha⟩ := h1 (aeval φ D)
  have w109557 : aeval φ D ≠ 0 := fun e => hi.1 (by
    rw [transcendental_iff_injective.1 hφ (e.trans (map_zero _).symm), coeff_zero])
  have a0 : algebraMap K L a ≠ 0 := fun e => w109557 (by simpa [e] using ha)
  have v0 := (map_ne_zero V.V.valuation).2 a0
  have h4 := (h3 (C a⁻¹ * D)).1 (by
    rw [map_mul, aeval_C, ← V.V.valuation_le_one_iff, map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀ v0]) i
  have h5 : a⁻¹ ∈ W := by
    have := mul_mem h4 (show _ ∈ W from hi.2.2)
    rwa [coeff_C_mul, mul_inv_cancel_right₀ hi.1] at this
  have w911673 : (aeval φ D)⁻¹ ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_inv₀, ha, ← map_inv₀, ← map_inv₀, V.V.valuation_le_one_iff]
    exact (V.above _).2 h5
  have := mul_mem w911673 ((h3 _).2 hp)
  rw [map_mul, inv_mul_cancel_left₀ w109557] at this
  exact (h3 _).1 this n

theorem w497753 (h : w324517) (hW : ∀ q : ℚ, (q : K) ∈ W) (g : Δ.w767388 W.toSubring Q d k) (b : Bool) :
    Δ.ring W.toSubring b = w163803 W.toSubring (Δ.φ b) := by
  have le := w727324 g b
  refine le_antisymm le fun y hy => ?_
  have tr := w368181 g b
  have := w275895 tr
  have T := (h.closure K L W hW _ tr).2.2.2.2.2.1
  have T' : ∀ x ∈ w163803 W.toSubring (Δ.φ b), (Algebra.trace K⟮Δ.φ b⟯ L x : L) ∈ Δ.ring W.toSubring b := fun x hx => by
    obtain ⟨p, hp, hp'⟩ := T x hx
    rw [hp]
    exact w713358 (R := W.toSubring) (fun _ => w394308) (g.mem b).2 hp'
  obtain ⟨β, p, i, hβ, hp, hi⟩ := g.discr b
  have hD := w375386 tr _ β p hβ hp (fun e => hi.1 (by rw [e, coeff_zero]))
    (fun a a' => by rw [← hp a a']; exact T' _ (le (mul_mem (hβ a) (hβ a')))) y fun a => T' _ (mul_mem hy (le (hβ a)))
  obtain ⟨a, -, a0, ha⟩ := w953023 W (g.normal b (w116410 le_top hy))
  obtain ⟨γ, hγ, e⟩ := g.cover b
  refine w404061 _ _ γ (fun c => c.val c.h) hγ (fun c => w575270 g) e fun c hc => ?_
  obtain ⟨w607904, cg, hz, he, -⟩ := g.w667821 b c hc
  obtain ⟨f1, -, f2, w207706, -⟩ := h.w005433 K L m Q _ c cg
  have le' : Δ.ring W.toSubring b ≤ c.ring W.toSubring :=
    w199476.2 ⟨fun _ => w394308, by rintro _ ⟨i, rfl⟩; exact he i⟩
  have hh : c.val c.h ∈ gen W.toSubring {c.φ, c.z} :=
    w510790 (fun _ => w394308) (w551681 (by simp)) (w551681 (by simp)) fun i j => (cg.coeff i j).2
  obtain ⟨n, hn⟩ := (w207706 _).1 (le' hD)
  obtain ⟨n', hn'⟩ := (w207706 _).1 (le' ha)
  obtain ⟨q, dq, hq, eq⟩ := (f2 _).1 (mul_mem (pow_mem hh n') hn)
  obtain ⟨q', w410674, -, eq'⟩ := (f2 _).1 (mul_mem (pow_mem hh n) hn')
  have w308026 := (_root_.map_ne_zero (algebraMap K L)).2 a0
  have e1 : c.val (C (C a⁻¹) * q') = c.val c.h ^ (n + n') * y := by
    rw [w289150.val, map_mul, aevalAeval_C, aeval_C, ← w289150.val, eq', map_inv₀]
    field_simp
    ring
  have e2 : C p.det * (C (C a⁻¹) * q') - q = 0 := by
    refine eq_zero_of_dvd_of_degree_lt ((f1 _).1 ?_) ((degree_sub_le _ _).trans_lt (max_lt ?_ dq))
    · rw [w289150.val, map_sub, map_mul, aevalAeval_C, ← w289150.val, ← w289150.val, e1, eq, w607904]; ring
    · rw [← mul_assoc, ← C_mul, ← smul_eq_C_mul]
      exact (degree_smul_le _ _).trans_lt w410674
  refine ⟨n + n', e1 ▸ w510790 (R := W.toSubring) (fun _ => w394308) (w607904 ▸ (g.mem b).2) hz fun j => ?_⟩
  refine w290733 h hW tr hi fun l => ?_
  rw [← coeff_C_mul, sub_eq_zero.1 e2]
  exact hq j l

theorem w001952 (h : w324517) (hW : ∀ q : ℚ, (q : K) ∈ W) (hd : d ≠ 0) (g : Δ.w767388 W.toSubring Q d k)
    (V : v005280 L W) {x : L} (hx : w492574 K V.V x) (i : Fin Δ.n) : Δ.e i / d x ^ k ∈ V.V := by
  obtain ⟨b, hb⟩ : ∃ b, Δ.φ b ∈ V.V := (V.V.mem_or_inv_mem Δ.f).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨c, hc, le⟩ := w196662 g V.above hb
  obtain ⟨-, cg, -, he, u0, hu, -⟩ := g.w667821 b c hc
  have := w471595 cg (h.w005433 K L m Q _ c cg).2.1 le (h.derive K L W hW d hd V x hx).2.1
  have := mul_mem (mul_mem (le _ (he i)) (le _ hu)) (pow_mem this k)
  obtain ⟨u1, w780697⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ w780697] at this

theorem w186505 (h : w324517) (hW : ∀ q : ℚ, (q : K) ∈ W) (hd : d ≠ 0) (g : Δ.w767388 W.toSubring Q d k)
    (a : Fin Δ.n → K) (ha : ∀ V ∈ w037300 W Δ.f, (∑ i, a i • Δ.e i) / d Δ.f ^ k ∈ V.V) (i : Fin Δ.n) : a i ∈ W := by
  obtain ⟨-, -, -, -, c1, T, -⟩ := h.closure K L W hW _ g.tr
  have e : (∑ i, a i • Δ.e i) / Δ.η = ∑ i, algebraMap K L (a i) * (Δ.e i / Δ.η) := by
    simp only [Finset.sum_div, Algebra.smul_def, mul_div_assoc]
  have hy : (∑ i, a i • Δ.e i) / Δ.η ∈ w163803 W.toSubring Δ.f := by
    refine (c1 _).2 ⟨e ▸ sum_mem fun i _ => mul_mem (w264471 trivial) (w116410 le_top (g.integral false i)),
      fun V hV => ?_⟩
    obtain ⟨c, hc, le⟩ := w196662 g V.above (b := false) hV.1
    obtain ⟨w607904, cg, -, -, u0, -, hu⟩ := g.w667821 _ c hc
    have d0 := (h.derive K L W hW d hd V _ hV).1
    have : d Δ.f / c.v222264 Q d ∈ V.V := by
      rw [w289150.v222264, show c.φ = Δ.f from w607904, div_div_cancel₀ d0]
      exact le _ (mul_mem (w510790 (fun _ => w394308) (w551681 (by simp)) (w551681 (by simp))
        (w928994 fun i j => (cg.coeff i j).1)) (w399424 cg))
    have := mul_mem (mul_mem (ha V hV) (pow_mem this k)) (le _ hu)
    rwa [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero k d0), div_mul_div_cancel₀ (div_ne_zero_iff.1 u0).2] at this
  obtain ⟨γ, p, j, hγ, hp, u0, -, hu⟩ := g.dual
  have hγ' := fun a => w727324 g false (hγ a)
  have T' : ∀ x ∈ w163803 W.toSubring Δ.f, ∀ p, w388255 Δ.f x p → ∀ n, p.coeff n ∈ W := fun x hx p hp => by
    obtain ⟨q, hq, hq'⟩ := T x hx
    exact w802055 g.tr hq hp ▸ hq'
  have := w739073 W.toSubring (Matrix.of fun a a' => (p a a').coeff (j a')).transpose a
    (fun l l' => T' _ (mul_mem (g.integral false l') (hγ' l)) _ (hp l' l) _) (fun l => by
      have := T' _ (mul_mem hy (hγ' l)) (∑ i, a i • p i l) (by
        rw [w388255, e, Finset.sum_mul, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower, map_smul, ← hp i l]
        rfl) (j l)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this) i
  rw [Matrix.det_transpose] at this
  have := mul_mem hu (by convert this : (Matrix.of fun a a' => (p a a').coeff (j a')).det * a i ∈ W.toSubring)
  rwa [inv_mul_cancel_left₀ u0] at this

end w192637
open w192637

theorem w197651 (h : w324517) : v240081 := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ hd g
  refine ⟨w497753 h hW g, fun y => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun V x hx => ?_⟩
    rw [Finset.sum_div]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem ((V.above _).2 (ha i)) (w001952 h hW hd g V hx i)
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    exact ⟨a, w186505 h hW hd g a fun V hV => h2 V _ hV, rfl⟩

end w439130.v240138
