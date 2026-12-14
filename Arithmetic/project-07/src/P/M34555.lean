module
public import P.M72688

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial w439130.V.w618655 NumberField Height Filter

namespace w969234

theorem w692499 {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, v992012 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem w998951 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | v992012 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have w295639 : ∀ H : MvPolynomial σ ℤ, v992012 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, v992012 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' w837062 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := w295639 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := w295639 H' w837062 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem w899999 (g : w260135) :
    ∃ (D : ℚ) (G : MvPolynomial (Fin 2) ℤ), D ≠ 0 ∧ map (Int.castRingHom ℚ) G = C D * g := by
  classical
  let N : ℕ := ∏ m ∈ g.support, (g.coeff m).den
  have hN : (N : ℚ) ≠ 0 := by
    simp only [N, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.2 fun m _ => by exact_mod_cast (g.coeff m).den_nz
  refine ⟨N, ∑ m ∈ g.support, monomial m (((N / (g.coeff m).den : ℕ) : ℤ) * (g.coeff m).num), hN, ?_⟩
  ext m
  simp only [map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · have hd : (g.coeff m).den ∣ N := Finset.dvd_prod_of_mem _ hm
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hd (by exact_mod_cast (g.coeff m).den_nz)]
    conv_rhs => rw [← Rat.num_div_den (g.coeff m)]
    ring
  · rw [notMem_support_iff.1 hm, mul_zero]

theorem w753715 (p : Fin 2 → ℤ) (Q : MvPolynomial (Fin 2) ℤ) :
    aeval (fun t => (p t : ℚ)) Q = ((eval p Q : ℤ) : ℚ) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [map_intCast]
  | add q r hq hr => simp only [map_add, Int.cast_add, hq, hr]
  | mul_X q i hq => simp only [map_mul, aeval_X, eval_X, Int.cast_mul, hq]

theorem w172444 (Q : MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    ((eval ![z.1, z.2] Q : ℤ) : ℚ) = eval ![(z.1 : ℚ), (z.2 : ℚ)] (map (Int.castRingHom ℚ) Q) := by
  have w167635 : ![(z.1 : ℚ), (z.2 : ℚ)] = fun t => ((![z.1, z.2] t : ℤ) : ℚ) := by
    funext t
    fin_cases t <;> rfl
  rw [w167635, ← w753715, eval_map, aeval_def, algebraMap_int_eq]

theorem w376017 (Q : MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    |((eval ![z.1, z.2] Q : ℤ) : ℝ)| ≤
      (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) * v115716 z ^ (Q.support.sup fun m => m 0 + m 1) := by
  have h1 : |(z.1 : ℝ)| ≤ v115716 z := by unfold v115716; linarith [abs_nonneg (z.2 : ℝ)]
  have h2 : |(z.2 : ℝ)| ≤ v115716 z := by unfold v115716; linarith [abs_nonneg (z.1 : ℝ)]
  have hs : 1 ≤ v115716 z := by unfold v115716; linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  rw [eval_eq', Int.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [Int.cast_mul, abs_mul, Int.cast_prod, Fin.prod_univ_two]
  gcongr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_pow, abs_mul, abs_pow]
  calc |(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1 ≤ v115716 z ^ m 0 * v115716 z ^ m 1 := by gcongr
    _ = v115716 z ^ (m 0 + m 1) := (pow_add _ _ _).symm
    _ ≤ v115716 z ^ (Q.support.sup fun m => m 0 + m 1) :=
      pow_le_pow_right₀ hs (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 + m           1) hm)

theorem w160270 (n : ℤ) {A s : ℝ} {D : ℕ} (hA : 0 ≤ A) (hs : 1 ≤ s)
    (h : |(n : ℝ)| ≤ A * s ^ D) : logHeight₁ (n : ℚ) ≤ Real.log (1 + A) + D * Real.log s := by
  rw [Rat.logHeight₁_eq_log_max]
  simp only [Rat.num_intCast, Rat.den_intCast]
  have w599326 : 1 ≤ s ^ D := one_le_pow₀ hs
  have hpos : (0 : ℝ) < ((max n.natAbs 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log hpos ?_
  rw [Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
  refine max_le ?_ ?_ <;> nlinarith [abs_nonneg (n : ℝ)]

theorem w110377 {σ ν : Type} (j : ν) (P : MvPolynomial σ ℤ) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]

theorem w634368 (w : FinitePlace ℚ) (n : ℤ) : w (n : ℚ) = 1 ∨ w ((n : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun a b => map_add_le_max w a b
  have hle : ∀ k : ℤ, w (k : ℚ) ≤ 1 := fun k =>
    hna.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
  by_contra h
  push_neg at h
  have h0 : w (n : ℚ) < 1 := lt_of_le_of_ne (hle n) h.1
  have h1 : w ((n : ℚ) + 1) < 1 := lt_of_le_of_ne (by exact_mod_cast hle (n + 1)) h.2
  have h2 := map_add_le_max w ((n : ℚ) + 1) (-(n : ℚ))
  rw [add_neg_cancel_comm, map_one, map_neg_eq_map] at h2
  exact absurd h2 (not_le.2 (max_lt h1 h0))

theorem w982989 (q : ℚ) :
    ∑ v : InfinitePlace ℚ, (v.mult : ℝ) * Real.log (v q) = Real.log |(q : ℝ)| := by
  rw [Fintype.sum_unique]
  have w573381 : (default : InfinitePlace ℚ) = Rat.infinitePlace := Subsingleton.elim _ _
  rw [w573381, InfinitePlace.mult, if_pos Rat.isReal_infinitePlace, Rat.infinitePlace_apply]
  simp

theorem w608367 {x : Fin 2 ⊕ Fin 4 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 4 → ℚ} (I : Fin 2 → Fin 2 ⊕ Fin 4)
    (w573381 : ∀ s t, v s (I t) = if s = t then 1 else 0) : w015344 x v I = 1 / (x (I 0) * x (I 1)) := by
  unfold w015344
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, w573381]
  simp
  ring

def v812463 (G₁ G₂ : MvPolynomial (Fin 2) ℤ) : Fin 4 → MvPolynomial (Fin 2) ℤ := ![X 0 + 1, X 1 + 1, G₁, G₂]

def v076777 (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (j : Fin 4) : MvPolynomial (Fin 2 ⊕ Fin 4) ℤ :=
  X (Sum.inr j) - rename Sum.inl (P j)

def lift (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) : Fin 2 ⊕ Fin 4 → ℚ :=
  Sum.elim (fun t => ((eval ![z.1, z.2] (X t) : ℤ) : ℚ)) fun j => ((eval ![z.1, z.2] (P j) : ℤ) : ℚ)

def v466447 (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) : Fin 2 → Fin 2 ⊕ Fin 4 → ℚ := fun s =>
  Sum.elim (fun t => if s = t then 1 else 0) fun j => ((eval ![z.1, z.2] (pderiv s (P j)) : ℤ) : ℚ)

theorem w435731 (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) (Q : MvPolynomial (Fin 2) ℤ) :
    aeval (lift P z) (rename Sum.inl Q) = ((eval ![z.1, z.2] Q : ℤ) : ℚ) := by
  have h : lift P z ∘ Sum.inl = fun t => ((![z.1, z.2] t : ℤ) : ℚ) := by
    funext t
    simp [lift]
  rw [aeval_rename, h, w753715]

theorem w128299 (P : Fin 4 → MvPolynomial (Fin 2) ℤ) (z : ℤ × ℤ) :
    v732650 (v076777 P) (lift P z) (v466447 P z) := by
  refine ⟨fun i => ?_, ?_, fun s t => rfl, fun s i => ?_⟩
  · rw [v076777, map_sub, w435731, aeval_X]
    simp [lift]
  · have h : (Matrix.of fun i j => aeval (lift P z) (pderiv (Sum.inr j) (v076777 P i))) = 1 := by
      ext i j
      simp [v076777, w110377, pderiv_X, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [h, Matrix.det_one]
    exact one_ne_zero
  · rw [Fintype.sum_sum_type]
    simp only [v076777, map_sub, pderiv_X, w110377,
      pderiv_rename Sum.inl_injective, w435731, v466447]
    simp [Pi.single_apply]

end w969234

open w969234 in
theorem w063968 : w969234 := by
  intro e w016332 w102697 g₁ g₂ ε hε
  set w275744 : w260135 := pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂ with w271607
  by_cases w632629 : w275744 = 0
  · refine ⟨1, 0, one_ne_zero, fun z _ => ?_⟩
    rw [w632629]
    simp [val, ev]
  have hg₁ : g₁ ≠ 0 := fun h => w632629 (by simp [w271607, h])
  have hg₂ : g₂ ≠ 0 := fun h => w632629 (by simp [w271607, h])
  obtain ⟨D₁, G₁, w731726, hG₁⟩ := w899999 g₁
  obtain ⟨D₂, G₂, w027689, hG₂⟩ := w899999 g₂
  set P := v812463 G₁ G₂ with hP
  let Q : Fin 2 ⊕ Fin 4 → MvPolynomial (Fin 2) ℤ := Sum.elim X P
  let A : Fin 2 ⊕ Fin 4 → ℝ := fun l => ∑ m ∈ (Q l).support, |((Q l).coeff m : ℝ)|
  let Dg : Fin 2 ⊕ Fin 4 → ℕ := fun l => (Q l).support.sup fun m => m 0 + m 1
  set K₁ : ℝ := ∑ l, Real.log (1 + A l) with hK₁
  set w063846 : ℕ := ∑ l, Dg l with w378312
  have hA : ∀ l, 0 ≤ A l := fun l => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have w492555 : 0 ≤ K₁ := Finset.sum_nonneg fun l _ => Real.log_nonneg (by linarith [hA l])
  obtain ⟨g, w444282, hgB, w475632⟩ : ∃ g : ℕ, 6 ≤ g ∧ (∀ i, v992012 g (v076777 P i)) ∧ (w063846 : ℝ) ≤ ε * (g + 1) := by
    obtain ⟨g, h1, h2, h3⟩ := ((eventually_ge_atTop 6).and ((eventually_all.2 fun i =>
      w692499 (v076777 P i)).and (eventually_ge_atTop ⌈(w063846 : ℝ) / ε⌉₊))).exists
    refine ⟨g, h1, h2, ?_⟩
    have h4 : (w063846 : ℝ) / ε ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast h3)
    rw [div_le_iff₀ hε] at h4
    nlinarith
  have hS := w998951 (Fin 2) (e g)
  classical
  set E : w260135 := ∏ R ∈ hS.toFinset.filter (· ≠ 0), map (Int.castRingHom ℚ) R with hE
  set H : w260135 := g₁ * g₂ * w275744 * E with hH
  set K₀ : ℝ := (w016332 g (Module.finrank ℚ ℚ) : ℝ) * (1 + Real.log |(discr ℚ : ℝ)|) with hK₀
  have w701250 : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun R hR h =>
    (Finset.mem_filter.1 hR).2 (map_injective _ Int.cast_injective (h.trans (map_zero _).symm))
  refine ⟨H, Real.exp (K₁ + K₀), ?_, fun z hz => ?_⟩
  · simp only [hH]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg₁ hg₂) w632629) w701250
  set pt : Fin 2 → ℚ := ![(z.1 : ℚ), (z.2 : ℚ)] with w167635
  have w107972 : ∀ f : w260135, val f z = eval pt f := fun f => rfl
  rw [w107972] at hz
  simp only [hH, map_mul] at hz
  obtain ⟨⟨⟨w224294, w042814⟩, w276914⟩, w081051⟩ := by
    simpa only [mul_ne_zero_iff] using hz
  set x := lift P z with hx
  set v := v466447 P z with w573381
  have hcard : Fintype.card (Fin 2 ⊕ Fin 4) ≤ g := by simp; omega
  rcases w102697 g (Fin 2) (Fin 4) (v076777 P) hcard hgB ℚ x v (w128299 P z) with
    ⟨R, w221876, hRb, hR⟩ | w264725
  ·
    exfalso
    apply w081051
    simp only [hE, map_prod]
    refine Finset.prod_eq_zero (i := R) (Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hRb, w221876⟩) ?_
    have h : aeval (x ∘ Sum.inl) R = aeval (lift P z) (rename Sum.inl R) := by
      rw [aeval_rename]
    rw [h, w435731] at hR
    rw [w167635, ← w172444]
    exact_mod_cast hR
  have w405861 : ∀ (G : MvPolynomial (Fin 2) ℤ) (D : ℚ) (g' : w260135), map (Int.castRingHom ℚ) G = C D * g' →
      ((eval ![z.1, z.2] G : ℤ) : ℚ) = D * eval pt g' ∧
      ∀ s, ((eval ![z.1, z.2] (pderiv s G) : ℤ) : ℚ) = D * eval pt (pderiv s g') := by
    intro G D g' hG
    refine ⟨by rw [w172444, hG]; simp [w167635], fun s => ?_⟩
    rw [w172444, ← pderiv_map, hG, pderiv_C_mul]
    simp [w167635]
  obtain ⟨w490267, w848335⟩ := w405861 G₁ D₁ g₁ hG₁
  obtain ⟨w976438, w150371⟩ := w405861 G₂ D₂ g₂ hG₂
  let a : InfinitePlace ℚ → Fin 2 → Fin 2 ⊕ Fin 4 := fun _ => ![Sum.inr 2, Sum.inr 3]
  have w112085 : w015344 x v ![Sum.inr 2, Sum.inr 3] = eval pt w275744 / (eval pt g₁ * eval pt g₂) := by
    have e₁ : ∀ s, v s (Sum.inr 2) = D₁ * eval pt (pderiv s g₁) := fun s => w848335 s
    have e₂ : ∀ s, v s (Sum.inr 3) = D₂ * eval pt (pderiv s g₂) := fun s => w150371 s
    have f₁ : x (Sum.inr 2) = D₁ * eval pt g₁ := w490267
    have f₂ : x (Sum.inr 3) = D₂ * eval pt g₂ := w976438
    have w353089 : eval pt w275744 = eval pt (pderiv 0 g₁) * eval pt (pderiv 1 g₂) -
        eval pt (pderiv 1 g₁) * eval pt (pderiv 0 g₂) := by
      rw [w271607, map_sub, map_mul, map_mul]
    unfold w015344
    rw [Matrix.det_fin_two]
    show v 0 (Sum.inr 2) / x (Sum.inr 2) * (v 1 (Sum.inr 3) / x (Sum.inr 3)) -
      v 0 (Sum.inr 3) / x (Sum.inr 3) * (v 1 (Sum.inr 2) / x (Sum.inr 2)) = _
    rw [e₁, e₁, e₂, e₂, f₁, f₂, w353089]
    field_simp
  let c : FinitePlace ℚ → Fin 2 → Fin 2 ⊕ Fin 4 := fun w t =>
    if w (x (Sum.inl t)) = 1 then Sum.inl t else (![Sum.inr 0, Sum.inr 1] : Fin 2 → Fin 2 ⊕ Fin 4) t
  have w012822 : ∀ s t : Fin 2, v s ((![Sum.inr 0, Sum.inr 1] : Fin 2 → Fin 2 ⊕ Fin 4) t) =
      if s = t then 1 else 0 := by
    intro s t
    fin_cases s <;> fin_cases t <;>
      simp [w573381, v466447, hP, v812463, pderiv_X, Pi.single_apply, Derivation.map_one_eq_zero]
  have hvc : ∀ w s t, v s (c w t) = if s = t then 1 else 0 := by
    intro w s t
    by_cases h : w (x (Sum.inl t)) = 1
    · simp only [c, if_pos h]
      rfl
    · simp only [c, if_neg h]
      exact w012822 s t
  have hunit : ∀ (w : FinitePlace ℚ) (t : Fin 2), w (x (c w t)) = 1 := by
    intro w t
    simp only [c]
    split_ifs with h
    · exact h
    · have h' := (w634368 w (![z.1, z.2] t)).resolve_left (by simpa [hx, lift] using h)
      fin_cases t <;> simpa [hx, lift, hP, v812463] using h'
  have w380577 : ∀ w, w015344 x v (c w) = 1 / (x (c w 0) * x (c w 1)) := fun w =>
    w608367 (c w) (hvc w)
  have hxc : ∀ w t, x (c w t) ≠ 0 := fun w t h => by
    have := hunit w t
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hsum := w264725 a c (fun _ => by
      rw [w112085]; exact div_ne_zero w276914 (mul_ne_zero w224294 w042814))
    (fun w => by rw [w380577]; exact one_div_ne_zero (mul_ne_zero (hxc w 0) (hxc w 1)))
  have hframe : w439130.V.w449595 (w015344 x v) (fun I s => x (I s)) a c =
      Real.log |((eval pt w275744 / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| := by
    simp only [w439130.V.w449595]
    rw [finsum_eq_zero_of_forall_eq_zero fun w => ?_, add_zero]
    · simp only [a]
      rw [w112085, w982989]
    · have w713276 : ¬ ∃ i, w (x (c w i)) ≠ 1 := by
        push_neg
        exact hunit w
      rw [if_neg w713276, w380577, map_div₀, map_one, map_mul, hunit w 0, hunit w 1]
      simp
  rw [hframe, ← hK₀] at hsum
  have hs1 : 1 ≤ v115716 z := by unfold v115716; linarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ)]
  have hL : 0 ≤ Real.log (v115716 z) := Real.log_nonneg hs1
  have hxQ : ∀ l, x l = ((eval ![z.1, z.2] (Q l) : ℤ) : ℚ) := by
    rintro (t | j) <;> rfl
  have w774704 : ∑ l, logHeight₁ (x l) ≤ K₁ + w063846 * Real.log (v115716 z) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ l, (Real.log (1 + A l) + Dg l * Real.log (v115716 z)) :=
          Finset.sum_le_sum fun l _ => by
            rw [hxQ]
            exact w160270 _ (hA l) hs1 (w376017 (Q l) z)
      _ = K₁ + w063846 * Real.log (v115716 z) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hK₁, w378312, Nat.cast_sum]
  have hgp : (0 : ℝ) < g + 1 := by positivity
  have w137697 : Real.log |((eval pt w275744 / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| ≤
      K₁ + K₀ + ε * Real.log (v115716 z) := by
    have h1 : (1 / (g + 1 : ℝ)) * ∑ l, logHeight₁ (x l) ≤ K₁ + ε * Real.log (v115716 z) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hgp]
      have hg0 : (0 : ℝ) ≤ g := by positivity
      nlinarith [mul_nonneg w492555 hg0, mul_nonneg (sub_nonneg.2 w475632) hL]
    linarith
  have hq : (0 : ℝ) < |((eval pt w275744 / (eval pt g₁ * eval pt g₂) : ℚ) : ℝ)| := by
    apply abs_pos.2
    exact_mod_cast div_ne_zero w276914 (mul_ne_zero w224294 w042814)
  have hgg : (0 : ℝ) < |((eval pt g₁ * eval pt g₂ : ℚ) : ℝ)| := by
    apply abs_pos.2
    exact_mod_cast mul_ne_zero w224294 w042814
  have w354342 : Real.exp (K₁ + K₀ + ε * Real.log (v115716 z)) = Real.exp (K₁ + K₀) * v115716 z ^ ε := by
    rw [Real.exp_add, Real.rpow_def_of_pos (by linarith), mul_comm ε]
  rw [Real.log_le_iff_le_exp hq, w354342, Rat.cast_div, abs_div, div_le_iff₀ hgg] at w137697
  simp only [w107972, map_mul]
  exact w137697

end w439130.v648205.w626428
