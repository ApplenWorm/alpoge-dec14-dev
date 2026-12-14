import P.M31453

namespace w439130.v240138.w150982
open w563048.V IsLocalRing Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem v927822 {ι : Type} (S : Submonoid L) (T : Finset ι) (O : ι → Subring L) (y : ι → L)
    (hS : ∀ i ∈ T, ∀ s ∈ S, s ∈ O i) (h : ∀ i ∈ T, ∃ s ∈ S, s * y i ∈ O i) : ∃ s ∈ S, ∀ i ∈ T, s * y i ∈ O i := by
  classical
  choose! t w014643 ht using h
  refine ⟨∏ i ∈ T, t i, S.prod_mem w014643, fun i hi => ?_⟩
  rw [← Finset.prod_erase_mul T t hi, mul_assoc]
  exact mul_mem (hS i hi _ (S.prod_mem fun j hj => w014643 j (Finset.mem_of_mem_erase hj))) (ht i hi)

theorem w599433 (S : Submonoid L) {C D : Subring L} (hS : ∀ s ∈ S, s ∈ C) (h : ∀ d ∈ D, ∃ s ∈ S, s * d ∈ C)
    (hx : IsIntegral D x) : ∃ s ∈ S, IsIntegral C (s * x) := by
  obtain ⟨p, pm, w322294⟩ := hx
  set q := p.map (algebraMap D L) with hq
  have w693447 : q.Monic := pm.map _
  obtain ⟨s, w763186, hs⟩ := v927822 S (Finset.range q.natDegree) (fun _ => C) q.coeff (fun _ _ => hS)
    fun i _ => h _ (by rw [hq, coeff_map]; exact (p.coeff i).2)
  have hc : (↑(q.scaleRoots s).coeffs : Set L) ⊆ C := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_scaleRoots]
    rcases (le_natDegree_of_mem_supp n (support_scaleRoots_le q s hn)).lt_or_eq with l | e
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.sub_ne_zero_of_lt l)
      rw [hk, pow_succ, mul_comm, mul_assoc]
      exact mul_mem (pow_mem (hS s w763186) _) (hs n (Finset.mem_range.2 l))
    · rw [e, w693447.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]; exact C.one_mem
  refine ⟨s, w763186, (q.scaleRoots s).toSubring C hc, (monic_toSubring _ _ _).2 ((monic_scaleRoots_iff s).2 w693447), ?_⟩
  rw [← eval_map, show algebraMap C L = C.subtype from rfl, map_toSubring, scaleRoots_eval_mul, hq, eval_map, w322294,
    mul_zero]

theorem v631924 {C D : Subring L} (h : D ≤ C) (hx : IsIntegral D x) : IsIntegral C x :=
  hx.map_of_comp_eq (Subring.inclusion h) (RingHom.id L) rfl

theorem w422261 {R : Subring K} : gen R {φ} ≤ w163803 R φ := fun y h =>
  w832222.2 (isIntegral_algebraMap (x := (⟨y, h⟩ : gen R {φ})))

theorem w433468 {R : Subring K} : φ ∈ w163803 R φ := w422261 (w551681 rfl)

theorem w264471 {R : Subring K} {a : K} (h : a ∈ R) : algebraMap K L a ∈ w163803 R φ :=
  w422261 (w394308 h)

theorem w818948 {R : Subring K} (h : IsIntegral (w163803 R φ) x) : x ∈ w163803 R φ :=
  w832222.2 (isIntegral_trans (A := integralClosure (gen R {φ}) L) x h)

theorem w586302 (h : IsIntegral U.toSubring x) : x ∈ U :=
  LocalSubring.mem_of_isMax_of_isIntegral U.isMax_toLocalSubring h

theorem w528226 (hU : w652623 W U) (h : φ ∈ U) : w163803 W.toSubring φ ≤ U.toSubring := fun _ hy =>
  w586302 (v631924 (w199476.2 ⟨fun a ha => (hU a).2 ha, Set.singleton_subset_iff.2 h⟩) (w832222.1 hy))

variable (W φ U) in
def den : Submonoid L where
  carrier := {s | s ∈ w163803 W.toSubring φ ∧ U.valuation s = 1}
  one_mem' := ⟨one_mem _, map_one _⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [map_mul, h.2, h'.2, mul_one]⟩

def w348245 (S : Submonoid L) (C : Subring L) (h : ∀ s ∈ S, s ∈ C) : Subring L where
  carrier := {x | ∃ s ∈ S, s * x ∈ C}
  one_mem' := ⟨1, one_mem _, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by rw [mul_mul_mul_comm]; exact mul_mem b d⟩
  add_mem' := fun {x y} ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by
    rw [show s * t * (x + y) = t * (s * x) + s * (t * y) by ring]
    exact add_mem (mul_mem (h t c) b) (mul_mem (h s a) d)⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s, a, by rw [mul_neg]; exact neg_mem b⟩

theorem v511997 (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  rw [← U.valuation_le_one_iff] at h h'
  rw [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using h0)] at h'
  exact le_antisymm h h'

theorem swap (h : φ ∈ U) (h' : φ⁻¹ ∈ U) (hx : x ∈ w163803 W.toSubring φ⁻¹) :
    ∃ s ∈ den W U φ, s * x ∈ w163803 W.toSubring φ := by
  rcases eq_or_ne φ 0 with rfl | h0
  · exact ⟨1, one_mem _, by simpa using hx⟩
  have : gen W.toSubring {φ⁻¹} ≤ w348245 (den W U φ) _ fun _ a => a.1 :=
    w199476.2 ⟨fun a ha => ⟨1, one_mem _, by simpa using w264471 ha⟩, Set.singleton_subset_iff.2
      ⟨φ, ⟨w433468, v511997 h0 h h'⟩, by simp [h0]⟩⟩
  exact (w599433 (den W U φ) (fun _ a => a.1) (fun d hd => this hd) (w832222.1 hx)).imp
    fun s a => ⟨a.1, w818948 a.2⟩

theorem w825748 : v807956 W f⁻¹ U = v807956 W f U := by rw [v807956, v807956, inv_inv, Set.pair_comm]

theorem w918562 (h : φ ∈ U) : x ∈ v807956 W φ U ↔ ∃ s ∈ den W U φ, s * x ∈ w163803 W.toSubring φ := by
  refine ⟨fun hx => (Subring.closure_le (t := w348245 (den W U φ) _ fun _ a => a.1)).2 ?_ hx,
    fun ⟨s, a, b⟩ => Subring.subset_closure ⟨φ, .inl rfl, h, s, a.1, a.2, b⟩⟩
  rintro y ⟨ψ, rfl | rfl, h', s, a, b, c⟩
  · exact ⟨s, ⟨a, b⟩, c⟩
  obtain ⟨t, w014643, ht⟩ := swap h h' a
  obtain ⟨r, w810203, hr⟩ := swap h h' c
  refine ⟨r * (t * s), mul_mem w810203 ⟨ht, by rw [map_mul, w014643.2, b, mul_one]⟩, ?_⟩
  rw [show r * (t * s) * y = t * (r * (s * y)) by ring]
  exact mul_mem w014643.1 hr

theorem w236589 (h : φ ∈ U) : w163803 W.toSubring φ ≤ v807956 W φ U := fun _ hx =>
  (w918562 h).2 ⟨1, one_mem _, by simpa using hx⟩

variable (W f U) in
theorem v918387 : ∃ φ ∈ U, φ ∈ ({f, f⁻¹} : Set L) ∧ ∀ T, v807956 W f T = v807956 W φ T :=
  (U.mem_or_inv_mem f).elim (fun h => ⟨f, h, .inl rfl, fun _ => rfl⟩) fun h =>
    ⟨f⁻¹, h, .inr rfl, fun _ => w825748.symm⟩

theorem w428249 {a : K} (h : a ∈ W) : algebraMap K L a ∈ v807956 W f U := by
  obtain ⟨φ, hφ, -, e⟩ := v918387 W U f
  exact e U ▸ w236589 hφ (w264471 h)

theorem w033326 (hU : w652623 W U) : v807956 W f U ≤ U.toSubring := fun x hx => by
  obtain ⟨φ, hφ, -, e⟩ := v918387 W U f
  obtain ⟨s, a, b⟩ := (w918562 hφ).1 (e U ▸ hx)
  have := (U.valuation_le_one_iff _).2 (w528226 hU hφ b)
  rwa [map_mul, a.2, one_mul, U.valuation_le_one_iff] at this

theorem w866426 (hx : x ∈ v807956 W f U) (h : U.valuation x = 1) : x⁻¹ ∈ v807956 W f U := by
  obtain ⟨φ, hφ, -, e⟩ := v918387 W U f
  obtain ⟨s, a, b⟩ := (w918562 hφ).1 (e U ▸ hx)
  have x0 : x ≠ 0 := fun z => by simp [z] at h
  exact e U ▸ (w918562 hφ).2 ⟨s * x, ⟨b, by rw [map_mul, a.2, h, mul_one]⟩, by simpa [x0] using a.1⟩

theorem w434812 (hx : IsIntegral (v807956 W f U) x) : x ∈ v807956 W f U := by
  obtain ⟨φ, hφ, -, e⟩ := v918387 W U f
  rw [e U] at hx ⊢
  exact (w918562 hφ).2 ((w599433 (den W U φ) (fun _ a => a.1) (fun d hd => (w918562 hφ).1 hd) hx).imp
    fun s a => ⟨a.1, w818948 a.2⟩)

theorem v459122 (hU : w652623 W U) (h : ∀ y ∈ v807956 W f U, y ∈ U') (hx : x ∈ v807956 W f U) (h' : U'.valuation x < 1) :
    U.valuation x < 1 := lt_of_le_of_ne ((U.valuation_le_one_iff _).2 (w033326 hU hx)) fun e =>
  h'.ne (v511997 (fun z => by simp [z] at e) (h _ hx) (h _ (w866426 hx e)))

theorem w830456 (hU : w652623 W U) (hU' : w652623 W U') : v807956 W f U = v807956 W f U' ↔
    ∀ x ∈ v807956 W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1) := by
  refine ⟨fun e x hx => ⟨w033326 hU' (e.le hx), v459122 hU' (fun y hy => w033326 hU (e.ge hy)) (e.le hx)⟩,
    fun h => ?_⟩
  obtain ⟨φ, hφ, -, e⟩ := v918387 W U f
  rw [e] at h
  have hφ' := (h φ (w236589 hφ w433468)).1
  have : den W U φ = den W U' φ := Submonoid.ext fun s => and_congr_right fun hs => by
    rw [← ((U.valuation_le_one_iff _).2 (w528226 hU hφ hs)).not_lt_iff_eq,
      ← ((U'.valuation_le_one_iff _).2 (w528226 hU' hφ' hs)).not_lt_iff_eq]
    exact not_congr ⟨(h s (w236589 hφ hs)).2, v459122 hU (fun y hy => (h y hy).1) (w236589 hφ hs)⟩
  ext y
  rw [e, e, w918562 hφ, w918562 hφ', this]

theorem w621602 (hU : w652623 W U) (h : φ ∈ v807956 W f U) : v807956 W φ U ≤ v807956 W f U := fun y hy => by
  have : w163803 W.toSubring φ ≤ v807956 W f U := fun z hz => w434812 (v631924
    (w199476.2 ⟨fun _ => w428249, Set.singleton_subset_iff.2 h⟩) (w832222.1 hz))
  obtain ⟨s, a, b⟩ := (w918562 (w033326 hU h)).1 hy
  have s0 : s ≠ 0 := fun z => by simpa [z] using a.2
  simpa [s0] using mul_mem (w866426 (this a.1) a.2) (this b)

theorem w409602 (hU : w652623 W U) (hx : x ∈ U) (h : ¬ w492574 K U x) :
    ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨a, ha⟩ := not_forall.1 fun c => h ⟨hx, c⟩
  refine ⟨a, (hU a).1 ?_, not_le.1 ha⟩
  simpa using U.sub_mem hx ((U.valuation_le_one_iff _).1 (not_le.1 ha).le)

theorem w735181 {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F] {t : F}
    (h : Transcendental k t) : ∃ P : v921748 k F, ¬ P.1 t ≤ 1 := by
  obtain ⟨P, hP⟩ := w141057 (k := k) (t := t⁻¹) (fun c => h (by simpa using c.inv)) 0
  have t0 : t ≠ 0 := fun e => h (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff] using t0)] at hP
  exact ⟨P, hP.not_ge⟩

end w439130.v240138.w150982
