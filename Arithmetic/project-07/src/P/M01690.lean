module
public import P.M28137
public import P.M57832

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

abbrev w158898 (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def w296434 (v : Fin 3) (e : ℕ) : w300491 p (Fin 2) (v129527 K (w158898 3 (m + 1))) :=
  ![sig v e (w317477 p (w158898 3 (m + 1)) K) 0, sig v e (w317477 p (w158898 3 (m + 1)) K) 1]

def v514491 : v973332 (w158898 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def w755000 (s : ℝ) : Submodule K (v129527 K (w158898 3 (m + 1))) := restrictSupport K {a | s ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m}

def w530030 (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (v129527 K (w158898 2 (m + 1))) :=
  ⨅ I : v174850 (w158898 2 (m + 1)), (w755000 p K m (g - (e + m + 1) * v957260 p 1 I)).comap
    ((ev K _ (w296434 p K m v e)).toLinearMap ∘ₗ D p K I)

def w516496 (r : ℕ) (l T s : ℝ) : Submodule K (v129527 K (w158898 2 (m + 1))) :=
  (⨅ i : Fin 2, w271546 p _ K (w502878 {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), w530030 p K m v e (T * ((e - 1) * l - s * e))

def w693388 (r : ℕ) (l T s δ : ℝ) : Submodule K (v129527 K (w158898 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ w516496 p K m r l T s, ∃ A ∈ w271546 p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : v129527 K (w158898 2 (m + 1))}

theorem w201001 {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ w530030 p K m v e g ↔
    ∀ I, ev K _ (w296434 p K m v e) (D p K I P) ∈ w755000 p K m (g - (e + m + 1) * v957260 p 1 I) := by
  simp [w530030, Submodule.mem_iInf]

theorem w299747 : P ∈ w516496 p K m r l T s ↔ (∀ i : Fin 2, P ∈ w271546 p _ K (w502878 {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ w530030 p K m v e (T * ((e - 1) * l - s * e)) := by
  simp [w516496, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem w046215 {Q : v129527 K (w158898 3 (m + 1))} :
    Q ∈ w755000 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem w124525 {Q : v129527 K (w158898 3 (m + 1))} (h : Q ∈ w755000 p K m s) (hs : s' ≤ s) :
    Q ∈ w755000 p K m s' :=
  w046215.2 fun a ha => hs.trans (w046215.1 h a ha)

omit [Fact p.Prime] in
private theorem w383714 (Q : v129527 K (w158898 3 (m + 1))) (hs : s ≤ 0) : Q ∈ w755000 p K m s :=
  w046215.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem w019744 {Q R : v129527 K (w158898 3 (m + 1))} (h : Q ∈ w755000 p K m s) (h' : R ∈ w755000 p K m s') :
    Q * R ∈ w755000 p K m (s + s') := by
  refine w046215.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (w046215.1 h b hb) (w046215.1 h' c hc)

private theorem w579604 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : v129527 K dep}
    (h : Q ∈ w271546 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hγ

private theorem w860551 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (p := p) (ω := ω) (γ := 0) (Q := (0 : v129527 K dep)) (zero_mem _) 0

private theorem w166256 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) : 0 ≤ v957260 p 1 a :=
  w073840 (fun _ => zero_le_one) a

private theorem w730097 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ w530030 p K m v e g) (hg : g' ≤ g) :
    P ∈ w530030 p K m v e g' :=
  w201001.2 fun I => w124525 (w201001.1 h I) (by linarith)

private theorem w480872 (v : Fin 3) (e : ℕ) (P : v129527 K (w158898 2 (m + 1))) : P ∈ w530030 p K m v e 0 := by
  refine w201001.2 fun I => w383714 _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * v957260 p 1 I := mul_nonneg (by positivity) (w166256 I)
  linarith

theorem w327275 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ w530030 p K m v e g) (h' : P' ∈ w530030 p K m v e g') :
    P * P' ∈ w530030 p K m v e (g + g') := by
  refine w201001.2 fun I => ?_
  rw [w079083, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : v957260 p 1 I = v957260 p 1 q.1 + v957260 p 1 q.2 := by
    rw [← w763942, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine w124525 (w019744 (w201001.1 h q.1) (w201001.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring

theorem w584588 {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ w530030 p K m v e g) (I : v174850 (w158898 2 (m + 1))) :
    D p K I P ∈ w530030 p K m v e (g - (e + m + 1) * v957260 p 1 I) := by
  refine w201001.2 fun J => ?_
  rw [← Module.End.mul_apply, w934202, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (w124525 (w201001.1 h L) (le_of_eq ?_))
  have w895881 : w731930 p L = w731930 p J + w731930 p I := by simpa using hL
  have w795580 : v957260 p 1 L = v957260 p 1 J + v957260 p 1 I := by
    simp only [w723958, w895881, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [w795580]; ring

theorem w410274 : (1 : v129527 K (w158898 2 (m + 1))) ∈ w516496 p K m r l 0 s := by
  refine w299747.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact w860551
  · rw [zero_mul]; exact w480872 v e 1

theorem w724526 (h : P ∈ w516496 p K m r l T s) (h' : P' ∈ w516496 p K m r l T' s) : P * P' ∈ w516496 p K m r l (T + T') s := by
  obtain ⟨hd, w573381⟩ := w299747.1 h
  obtain ⟨hd', hv'⟩ := w299747.1 h'
  refine w299747.2 ⟨fun i => ?_, fun v e he w270717 => ?_⟩
  · rw [add_mul]; exact w294710 (hd i) (hd' i)
  · rw [add_mul]; exact w327275 (w573381 v e he w270717) (hv' v e he w270717)

theorem w307208 (h : P ∈ w516496 p K m r l T s) {I : v174850 (w158898 2 (m + 1))} (hI : 2 * (m + 1) * v957260 p 1 I ≤ T) :
    D p K I P ∈ w516496 p K m r l T (s + 1) := by
  obtain ⟨hd, w573381⟩ := w299747.1 h
  have hI0 : 0 ≤ v957260 p 1 I := w166256 I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine w299747.2 ⟨fun i => w579604 (w780248 I (hd i)) ?_, fun v e he w270717 => w730097 (w584588 (w573381 v e he w270717) I) ?_⟩
  · have : 0 ≤ v957260 p (w502878 {i}) I := w073840 (fun l => by unfold w502878; split_ifs <;> norm_num) I
    linarith
  · have w681963 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     v957260 p 1 I ≤ 2 * (m + 1) * e * v957260 p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * v957260 p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith

theorem w093244 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    w516496 p K m r l T' s ≤ w516496 p K m r l T (s + 1) := by
  intro P h
  obtain ⟨w795580, w573381⟩ := w299747.1 h
  refine w299747.2 ⟨fun i => w579604 (w795580 i) ?_, fun v e he w270717 => w730097 (w573381 v e he w270717) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have w681963 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith

theorem w440543 : w516496 p K m r l T s ≤ w271546 p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := w299747.1 h
  refine w606670.2 fun a ha => ?_
  have hsum : v957260 p 1 a = v957260 p (w502878 {0}) a + v957260 p (w502878 {1}) a := by
    simp [w723958, w502878, Fin.sum_univ_two]
  have h0 := w606670.1 (hd 0) a ha
  have h1 := w606670.1 (hd 1) a ha
  linarith

variable (p m) in
private def w462715 (v : v973332 (w158898 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem w753978 (σ : ℤ) (t : Fin 3) :
    w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) (if t = 1 then 0 else σ) m (w317477 p (w158898 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < w158898 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : v973332 (w158898 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (w317477 p (w158898 3 (m + 1)) K t).coeff j = X w := by
    rw [w317477, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * w462715 p m w := by
    by_cases ht : t = 1 <;> simp [w462715, w, ht]
  rw [hc, hw]
  exact w548559.w901833 (R := K) (fun v => σ * w462715 p m v) w

private theorem w301357 (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) σ m (w296434 p K m v e i) := by
  have h0 := w753978 (p := p) (K := K) (m := m) σ 0
  have h1 := w753978 (p := p) (K := K) (m := m) σ 1
  have h2 := w753978 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).v712382 (δ := σ) (by ring)
  have hsub := hl.add h0.v480196
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]

private theorem w068557 {v : Fin 3} {e : ℕ} {a : v174850 (w158898 2 (m + 1))} {c : K}
    {b : v174850 (w158898 3 (m + 1))} (hb : b ∈ (ev K _ (w296434 p K m v e) (monomial a c)).support) :
    Finsupp.weight (w462715 p m) b = ∑ i, (w731930 p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (w462715 p m) b ≤ σ * ∑ i, (w731930 p a i : ℤ) := by
    intro σ
    have w000881 : ev K _ (w296434 p K m v e) (monomial a c) ∈
        (w548559.w178168 K fun v => σ * w462715 p m v).F (σ * ∑ i, (w731930 p a i : ℤ)) := by
      refine w566167 (K := K) (dep := w158898 2 (m + 1)) (w548559.w178168 K fun v => σ * w462715 p m v) (w548559.w957124 _)
        (fun c => ?_) (z := w296434 p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact w548559.w789809 _ c
      · exact w301357 σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := w548559.w731466.1 w000881 b hb
    have hσ : Finsupp.weight (fun v => σ * w462715 p m v) b = σ * Finsupp.weight (w462715 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem w009319 {v : Fin 3} {e : ℕ} {I : v174850 (w158898 2 (m + 1))} {b : v174850 (w158898 3 (m + 1))}
    (hb : b ∈ (ev K _ (w296434 p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, v957260 p 1 a = (Finsupp.weight (w462715 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + v957260 p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, w895881⟩ := w166669 ha'
  refine ⟨a, ha, ?_⟩
  rw [w068557 hb']
  simp only [w723958, w895881, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem w372095 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ w530030 p K m v e g)
    (hP : ∀ a ∈ P.support, v957260 p 1 a = γ) (hP' : ∀ a ∈ P'.support, v957260 p 1 a ≠ γ) : P ∈ w530030 p K m v e g := by
  refine w201001.2 fun I => w046215.2 fun b hb => w046215.1 (w201001.1 h I) b ?_
  have hb' : b ∉ (ev K _ (w296434 p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := w009319 hb
    obtain ⟨a', ha', hd'⟩ := w009319 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

theorem w165295 (h : P ∈ w516496 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ w516496 p K m r l T s ∧ P₁ ∈ w548977 p _ K 1 γ := by
  classical
  obtain ⟨hd, w573381⟩ := w299747.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * w269440 p v) (v957260 p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if v957260 p 1 a = v957260 p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, v957260 p 1 a = v957260 p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have w220781 : ∀ a ∈ (P - P₁).support, v957260 p 1 a ≠ v957260 p 1 a₀ := fun a ha w795580 => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left w795580, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, v957260 p 1 a₀, fun hz => ?_, w299747.2 ⟨fun i => ?_, fun v e he w270717 => ?_⟩,
    w423200.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact w606670.2 fun a ha => w606670.1 (hd i) a (hsupp a ha).2
  · refine w372095 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) w220781
    rw [add_sub_cancel]
    exact w573381 v e he w270717

theorem w904802 (h : P ∈ w693388 p K m r l T s δ) (h' : P' ∈ w693388 p K m r l T' s δ') :
    P * P' ∈ w693388 p K m r l (T + T') s (δ + δ') := by
  have hmul : w693388 p K m r l T s δ * w693388 p K m r l T' s δ' ≤ w693388 p K m r l (T + T') s (δ + δ') := by
    rw [w693388, w693388, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', w724526 hQ hQ', A * A', w294710 hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')

theorem w315870 (h : P ∈ w693388 p K m r l T s δ) (k : ℕ) : P ^ k ∈ w693388 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, w410274, 1, w860551, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact w904802 ih h

theorem w874264 (h : w516496 p K m r l T s ≤ w516496 p K m r l T' s') (hδ : δ ≤ δ') :
    w693388 p K m r l T s δ ≤ w693388 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, w579604 hA hδ, rfl⟩

end w357961.w560388.w846893
