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

def w755000 (s : ℝ) : Submodule K (v129527 K (w158898 3 (m + 1))) :=
  restrictSupport K {a | s ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m}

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
  simp only [w530030, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply]

theorem w299747 : P ∈ w516496 p K m r l T s ↔ (∀ i : Fin 2, P ∈ w271546 p _ K (w502878 {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ w530030 p K m v e (T * ((e - 1) * l - s * e)) := by
  simp only [w516496, Submodule.mem_inf, Submodule.mem_iInf]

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
private theorem w019744 {Q R : v129527 K (w158898 3 (m + 1))} (h : Q ∈ w755000 p K m s)
    (h' : R ∈ w755000 p K m s') : Q * R ∈ w755000 p K m (s + s') := by
  refine w046215.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (w046215.1 h b hb) (w046215.1 h' c hc)

private theorem w579604 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : v129527 K dep}
    (h : Q ∈ w271546 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hγ

private theorem w860551 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} :
    (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0

private theorem w166256 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) : 0 ≤ v957260 p 1 a :=
  w073840 (fun _ => by norm_num) a

private theorem w730097 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ w530030 p K m v e g)
    (hg : g' ≤ g) : P ∈ w530030 p K m v e g' :=
  w201001.2 fun I => w124525 (w201001.1 h I) (sub_le_sub_right hg _)

private theorem w480872 (v : Fin 3) (e : ℕ) (P : v129527 K (w158898 2 (m + 1))) :
    P ∈ w530030 p K m v e 0 :=
  w201001.2 fun I => w383714 _ (sub_nonpos.2 (mul_nonneg (by positivity)
    (w166256 I)))

theorem w327275 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ w530030 p K m v e g)
    (h' : P' ∈ w530030 p K m v e g') : P * P' ∈ w530030 p K m v e (g + g') := by
  classical
  refine w201001.2 fun I => ?_
  rw [w079083, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [map_mul]
  refine w124525 (w019744 (w201001.1 h q.1) (w201001.1 h' q.2)) (le_of_eq ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, w763942]
  ring

theorem w584588 {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ w530030 p K m v e g)
    (I : v174850 (w158898 2 (m + 1))) : D p K I P ∈ w530030 p K m v e (g - (e + m + 1) * v957260 p 1 I) := by
  classical
  refine w201001.2 fun J => ?_
  have hJI : D p K J (D p K I P) = (D p K J * D p K I) P := rfl
  rw [hJI, w934202, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (w124525 (w201001.1 h L) (le_of_eq ?_))
  have w895881 : w731930 p (J + I) = w731930 p J + w731930 p I :=
    funext fun i => by simp only [w731930, Pi.add_apply, map_add]
  have w795580 : v957260 p 1 L = v957260 p 1 (J + I) := by
    rw [w723958, w723958 1 (J + I), (Set.Finite.mem_toFinset _).1 hL, w895881]
  rw [w795580, w763942]
  ring

theorem w410274 : (1 : v129527 K (w158898 2 (m + 1))) ∈ w516496 p K m r l 0 s := by
  refine w299747.2 ⟨fun _ => w579604 w860551 (by simp), fun v e _ _ => ?_⟩
  rw [zero_mul]; exact w480872 v e 1

theorem w724526 (h : P ∈ w516496 p K m r l T s) (h' : P' ∈ w516496 p K m r l T' s) :
    P * P' ∈ w516496 p K m r l (T + T') s := by
  obtain ⟨hd, w573381⟩ := w299747.1 h
  obtain ⟨hd', hv'⟩ := w299747.1 h'
  refine w299747.2 ⟨fun i => ?_, fun v e h1 h2 => ?_⟩
  · rw [add_mul]; exact w294710 (hd i) (hd' i)
  · rw [add_mul]; exact w327275 (w573381 v e h1 h2) (hv' v e h1 h2)

theorem w307208 (h : P ∈ w516496 p K m r l T s) {I : v174850 (w158898 2 (m + 1))}
    (hI : 2 * (m + 1) * v957260 p 1 I ≤ T) : D p K I P ∈ w516496 p K m r l T (s + 1) := by
  obtain ⟨hd, w573381⟩ := w299747.1 h
  have w579870 := w166256 (p := p) I
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w404670 : 0 ≤ T := le_trans (mul_nonneg (by positivity) w579870) hI
  refine w299747.2 ⟨fun i => w579604 (w780248 I (hd i)) ?_, fun v e h1 h2 =>
    w730097 (w584588 (w573381 v e h1 h2) I) ?_⟩
  · have : 0 ≤ v957260 p (w502878 {i}) I := w073840 (fun _ => by unfold w502878; split_ifs <;> norm_num) I
    nlinarith
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    have he0 : (0 : ℝ) ≤ e := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hI) he0, mul_nonneg (mul_nonneg w579870 (sub_nonneg.2 he)) hm0,
      mul_nonneg w579870 (sub_nonneg.2 he), mul_nonneg (mul_nonneg w579870 he0) hm0]

theorem w093244 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    w516496 p K m r l T' s ≤ w516496 p K m r l T (s + 1) := by
  intro Q hQ
  obtain ⟨w049608, w734758⟩ := w299747.1 hQ
  refine w299747.2 ⟨fun i => w579604 (w049608 i) ?_, fun v e h1 h2 => w730097 (w734758 v e h1 h2) ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hT (add_nonneg hl hs)]
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.2 he),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hT) hs) (by linarith : (0 : ℝ) ≤ e)]

private theorem w765113 (a : v174850 (w158898 2 (m + 1))) :
    v957260 p 1 a = v957260 p (w502878 {0}) a + v957260 p (w502878 {1}) a := by
  simp [w723958, Fin.sum_univ_two, w502878]

theorem w440543 : w516496 p K m r l T s ≤ w271546 p _ K 1 (2 * (T * (l + s))) := by
  intro Q hQ
  have hd := (w299747.1 hQ).1
  refine w606670.2 fun a ha => ?_
  have h0 := w606670.1 (hd 0) a ha
  have h1 := w606670.1 (hd 1) a ha
  rw [w765113 a]
  linarith

variable (p m) in
private def w462715 (v : v973332 (w158898 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem w753978 (σ : ℤ) (t : Fin 3) :
    w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) (if t = 1 then 0 else σ) m
      (w317477 p (w158898 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < w158898 3 (m + 1) t := Nat.lt_succ_of_le hj
  have hc : (w317477 p (w158898 3 (m + 1)) K t).coeff j = X (⟨(t, j), hj'⟩ : v973332 (w158898 3 (m + 1))) := by
    simp [w317477, hj]
    rfl
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * w462715 p m ⟨(t, j), hj'⟩ := by
    by_cases ht : t = 1 <;> simp [w462715, ht]
  rw [hc, hw]
  exact w548559.w901833 _ _

private theorem w301357 (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) σ m (w296434 p K m v e i) := by
  have h0 : w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) σ m (w317477 p (w158898 3 (m + 1)) K 0) :=
    (w753978 σ 0).v712382 (by simp)
  have h1 : w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) 0 m (w317477 p (w158898 3 (m + 1)) K 1) :=
    (w753978 σ 1).v712382 (by simp)
  have h2 : w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) σ m (w317477 p (w158898 3 (m + 1)) K 2) :=
    (w753978 σ 2).v712382 (by simp)
  have hw : w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) σ m
      (w317477 p (w158898 3 (m + 1)) K 1 ^ e * w317477 p (w158898 3 (m + 1)) K 2) :=
    ((h1.pow e).mul h2).v712382 (by ring)
  have hd : w548559.w265716 (w548559.w178168 K fun v => σ * w462715 p m v) σ m
      (w317477 p (w158898 3 (m + 1)) K 1 ^ e * w317477 p (w158898 3 (m + 1)) K 2 -
        w317477 p (w158898 3 (m + 1)) K 0) := by
    rw [sub_eq_add_neg]
    exact hw.add h0.v480196
  fin_cases v <;> fin_cases i <;> simp [w296434, sig] <;> first | exact hw | exact h0 | exact hd

private theorem w068557 {v : Fin 3} {e : ℕ} {a : v174850 (w158898 2 (m + 1))} {c : K}
    {b : v174850 (w158898 3 (m + 1))} (hb : b ∈ (ev K _ (w296434 p K m v e) (monomial a c)).support) :
    Finsupp.weight (w462715 p m) b = ∑ i, (w731930 p a i : ℤ) := by
  have key : ∀ σ : ℤ, Finsupp.weight (fun v => σ * w462715 p m v) b ≤ σ * ∑ i, (w731930 p a i : ℤ) := by
    intro σ
    refine w548559.w731466.1 (w566167 (Q := monomial a c) (w548559.w178168 K fun v => σ * w462715 p m v)
      (w548559.w957124 _) (fun c => ?_) (z := w296434 p K m v e) (g := fun _ => σ)
      (fun i j hj => w301357 σ v e i j (Nat.le_of_lt_succ hj)) ?_) b hb
    · rw [MvPolynomial.algebraMap_eq]
      exact w548559.w789809 _ c
    · intro a' ha'
      obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha')
      exact le_of_eq (Finset.mul_sum _ _ _).symm
  have w745081 : ∀ σ : ℤ, Finsupp.weight (fun v => σ * w462715 p m v) b =
      σ * Finsupp.weight (w462715 p m) b := by
    intro σ
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := key 1
  have h2 := key (-1)
  rw [w745081] at h1 h2
  linarith

private theorem w009319 {v : Fin 3} {e : ℕ} {I : v174850 (w158898 2 (m + 1))}
    {b : v174850 (w158898 3 (m + 1))} (hb : b ∈ (ev K _ (w296434 p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, v957260 p 1 a =
      (Finsupp.weight (w462715 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + v957260 p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, w630299⟩ := w166669 ha'
  refine ⟨a, ha, ?_⟩
  rw [w068557 hb', w723958, w723958 1 I, w630299]
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.one_apply, one_mul, w158898]
  push_cast
  ring

private theorem w372095 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ w530030 p K m v e g)
    (hP : ∀ a ∈ P.support, v957260 p 1 a = γ) (hP' : ∀ a ∈ P'.support, v957260 p 1 a ≠ γ) :
    P ∈ w530030 p K m v e g := by
  refine w201001.2 fun I => w046215.2 fun b hb => ?_
  refine w046215.1 (w201001.1 h I) b ?_
  have h0 : (ev K _ (w296434 p K m v e) (D p K I P')).coeff b = 0 := by
    by_contra w713276
    obtain ⟨a', ha', e'⟩ := w009319 (mem_support_iff.2 w713276)
    obtain ⟨a, ha, e⟩ := w009319 hb
    exact hP' a' ha' (e'.trans (e.symm.trans (hP a ha)))
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0,
    add_zero]
  exact mem_support_iff.1 hb

theorem w165295 (h : P ∈ w516496 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ w516496 p K m r l T s ∧ P₁ ∈ w548977 p _ K 1 γ := by
  classical
  obtain ⟨a₀, ha₀⟩ := ne_zero_iff.1 h0
  set P₁ := weightedHomogeneousComponent
    (fun v : v973332 (w158898 2 (m + 1)) => (1 : Fin 2 → ℝ) v.1.1 * w269440 p v) (v957260 p 1 a₀) P
  have c1 : ∀ a, v957260 p 1 a = v957260 p 1 a₀ → P₁.coeff a = P.coeff a := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_left ha)
  have c2 : ∀ a, v957260 p 1 a ≠ v957260 p 1 a₀ → P₁.coeff a = 0 := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_right ha)
  have s1 : ∀ a ∈ P₁.support, v957260 p 1 a = v957260 p 1 a₀ ∧ a ∈ P.support := by
    intro a ha
    have w713276 := mem_support_iff.1 ha
    by_cases hd : v957260 p 1 a = v957260 p 1 a₀
    · exact ⟨hd, mem_support_iff.2 (c1 a hd ▸ w713276)⟩
    · exact absurd (c2 a hd) w713276
  have s2 : ∀ a ∈ (P - P₁).support, v957260 p 1 a ≠ v957260 p 1 a₀ := by
    intro a ha hd
    rw [mem_support_iff, MvPolynomial.coeff_sub, c1 a hd, sub_self] at ha
    exact ha rfl
  obtain ⟨hd, w573381⟩ := w299747.1 h
  have hsum : P₁ + (P - P₁) = P := by ring
  refine ⟨P₁, v957260 p 1 a₀, ne_zero_iff.2 ⟨a₀, by rwa [c1 a₀ rfl]⟩, w299747.2 ⟨fun i =>
    w606670.2 fun a ha => w606670.1 (hd i) a (s1 a ha).2, fun v e h1 h2 =>
    w372095 (by rw [hsum]; exact w573381 v e h1 h2) (fun a ha => (s1 a ha).1) s2⟩,
    w423200.2 fun a ha => (s1 a ha).1⟩

theorem w904802 (h : P ∈ w693388 p K m r l T s δ) (h' : P' ∈ w693388 p K m r l T' s δ') :
    P * P' ∈ w693388 p K m r l (T + T') s (δ + δ') := by
  have hmem := Submodule.mul_mem_mul h h'
  rw [w693388, w693388, Submodule.span_mul_span] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨P₁, h₁, A₁, hA₁, rfl⟩, _, ⟨P₂, h₂, A₂, hA₂, rfl⟩, rfl⟩
  exact ⟨P₁ * P₂, w724526 h₁ h₂, A₁ * A₂, w294710 hA₁ hA₂, by ring⟩

theorem w315870 (h : P ∈ w693388 p K m r l T s δ) (k : ℕ) :
    P ^ k ∈ w693388 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, w410274, 1, w860551, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul, add_one_mul]
    exact w904802 ih h

theorem w874264 (h : w516496 p K m r l T s ≤ w516496 p K m r l T' s') (hδ : δ ≤ δ') :
    w693388 p K m r l T s δ ≤ w693388 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨P₁, h₁, A, hA, rfl⟩
  exact ⟨P₁, h h₁, A, w579604 hA hδ, rfl⟩

end w357961.w560388.w846893
