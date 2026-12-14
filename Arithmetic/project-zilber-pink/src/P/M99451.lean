module
public import P.M73428

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w360855
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

omit [Fact p.Prime] in
private theorem w901833 {σ : Type} (u : σ → ℤ) (v : σ) {x : ℤ} (h : u v ≤ x) :
    (X v : MvPolynomial σ K) ∈ (w548559.w178168 K u).F x := by
  change ∀ a ∈ (X v : MvPolynomial σ K).support, Finsupp.weight u a ≤ x
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  simpa [ha, Finsupp.weight_apply, Finsupp.sum_single_index] using h

variable (p K m) in
def w405912 : w300491 p (Fin 2) (v129527 K (w949607 (m + 1))) := ![w317477 p (w949607 (m + 1)) K 2, w317477 p (w949607 (m + 1)) K 3]

variable (p K m) in
def v066965 : w300491 p (Fin 2) (v129527 K (w949607 (m + 1))) :=
  ![w317477 p (w949607 (m + 1)) K 0 - w317477 p (w949607 (m + 1)) K 2, w317477 p (w949607 (m + 1)) K 1 - w317477 p (w949607 (m + 1)) K 3]

theorem w191139 {S : Type} [CommRing S] {Φ : w548559.w560912 S} {g : ℤ} {a b : WittVector p S} (ha : w548559.w265716 Φ g m a)
    (hb : w548559.w265716 Φ g m b) : w548559.w265716 Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.v480196

theorem w776626 {T : Finset (Fin 7)} {l : Fin 7} (hl : l ≠ 6) (h : l ∈ T) :
    w548559.w265716 (w100584 p _ K (m + 1) T) 1 m (w317477 p (w949607 (m + 1)) K l) := by
  intro j hj
  have hd : w949607 (m + 1) l = m + 1 := ite_eq_right hl
  simp only [w317477, WittVector.coeff_mk, show j < w949607 (m + 1) l by omega, ↓reduceDIte]
  exact w901833 _ _ (by simp [w544844, h, hd])

theorem w410751 {T : Finset (Fin 7)} {l : Fin 7} (h : l ∉ T) :
    w548559.w265716 (w100584 p _ K (m + 1) T) 0 m (w317477 p (w949607 (m + 1)) K l) := by
  intro j _
  by_cases hj : j < w949607 (m + 1) l
  · simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact w901833 _ _ (by simp [w544844, h])
  · simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact zero_mem _

theorem w598454 {y : w300491 p (Fin 7) K} {l : Fin 7} (hl : l ≠ 6) :
    w548559.w265716 (w039200 _ K (m + 1) Finset.univ y) (-1) m
      (w317477 p (w949607 (m + 1)) K l - w300491.map (C : K →+* v129527 K (w949607 (m + 1))) y l) := by
  intro j hj
  have hd : w949607 (m + 1) l = m + 1 := ite_eq_right hl
  set τ := (v159054 (w949607 (m + 1)) K y).toRingHom
  have hC : WittVector.map τ (w300491.map (C : K →+* v129527 K (w949607 (m + 1))) y l) = w300491.map C y l := by
    refine WittVector.ext fun n => ?_
    simp only [w300491.map, WittVector.map_coeff]; exact (v159054 _ K y).commutes _
  have h1 : ∀ i ≤ m, (WittVector.map τ (w317477 p _ K l)).coeff i =
      ((w300491.map (C : K →+* v129527 K (w949607 (m + 1))) y + w317477 p (w949607 (m + 1)) K) l).coeff i := fun i hi => by
      rw [WittVector.map_coeff]
      simp only [w317477, WittVector.coeff_mk, show i < w949607 (m + 1) l by omega, ↓reduceDIte]
      exact w695311 _ _
  have hc : τ ((w317477 p _ K l - w300491.map C y l).coeff j) = (w317477 p (w949607 (m + 1)) K l).coeff j := by
    rw [← WittVector.map_coeff, map_sub, hC]
    refine w548559.w763967.mp ?_ j hj
    rw [map_sub, w548559.w763967.mpr h1, ← map_sub, Pi.add_apply, add_sub_cancel_left]
  refine AddSubgroup.mem_comap.mpr ?_
  change τ _ ∈ _
  rw [hc]
  simp only [w317477, WittVector.coeff_mk, show j < w949607 (m + 1) l by omega, ↓reduceDIte]
  exact w901833 _ _ (by simp [w544844, hd])

theorem w632611 (l : Fin 2) : w548559.w265716 (w100584 p _ K (m + 1) Finset.univ) 1 m (w405912 p K m l) := by
  fin_cases l
  exacts [w776626 (l := 2) (by decide) (Finset.mem_univ _),
    w776626 (l := 3) (by decide) (Finset.mem_univ _)]

theorem w025208 {T : Finset (Fin 7)} (h2 : 2 ∉ T) (h3 : 3 ∉ T) (l : Fin 2) :
    w548559.w265716 (w100584 p _ K (m + 1) T) 0 m (w405912 p K m l) := by
  fin_cases l
  exacts [w410751 (l := 2) h2, w410751 (l := 3) h3]

theorem w413737 (l : Fin 2) : w548559.w265716 (w100584 p _ K (m + 1) Finset.univ) 1 m (v066965 p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) :=
    w191139 (w776626 (p := p) (K := K) (m := m) ha (Finset.mem_univ a))
      (w548559.w265716.mono (w548559.w957124 _) (w776626 hb (Finset.mem_univ b)) le_rfl)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide), h 1 3 (by decide) (by decide)]

theorem w871118 (l : Fin 2) : w548559.w265716 (w100584 p _ K (m + 1) {4, 5, 6}) 0 m (v066965 p K m l) := by
  fin_cases l
  exacts [w191139 (w410751 (l := 0) (by decide)) (w410751 (l := 2) (by decide)),
    w191139 (w410751 (l := 1) (by decide)) (w410751 (l := 3) (by decide))]

theorem w238528 {y : w300491 p (Fin 7) K} (h0 : y 2 = y 0) (h1 : y 3 = y 1) (l : Fin 2) :
    w548559.w265716 (w039200 _ K (m + 1) Finset.univ y) (-1) m (v066965 p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) (hab : y b = y a) :
      w548559.w265716 (w039200 _ K (m + 1) Finset.univ y) (-1) m (w317477 p (w949607 (m + 1)) K a - w317477 p _ K b) := by
    have e : w317477 p (w949607 (m + 1)) K a - w317477 p _ K b =
        (w317477 p _ K a - w300491.map C y a) - (w317477 p _ K b - w300491.map C y b) := by
      simp only [w300491.map, hab]; ring
    rw [e]; exact w191139 (w598454 ha) (w598454 hb)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide) h0, h 1 3 (by decide) (by decide) h1]

theorem w531367 (v : Fin 3) {θ : ℝ} {I : v174850 (w158898 2 (m + 1))} (hI : θ < v957260 p 1 I) :
    ev K _ (v066965 p K m) (monomial I 1) ∈ w935308 p K m v θ := by
  refine Submodule.mem_iInf _ |>.mpr fun z => ?_
  exact w280978 w504630 (w238528 (y := w664217 p K (w660062 v z)) rfl rfl) hI

theorem w146255 (A : v129527 K (w158898 2 (m + 1))) :
    v602423 p K m A = ∑ I ∈ (w073250 p _ K A).support,
      ev K _ (w405912 p K m) (D p K I A) * ev K _ (v066965 p K m) (monomial I 1) := by
  have e : (![w317477 p (w949607 (m + 1)) K 0, w317477 p (w949607 (m + 1)) K 1] : w300491 p (Fin 2) (v129527 K (w949607 (m + 1)))) =
      w405912 p K m + v066965 p K m := by
    funext l; fin_cases l <;> simp [w405912, v066965]
  show ev K _ ![w317477 p (w949607 (m + 1)) K 0, w317477 p (w949607 (m + 1)) K 1] A = _
  rw [e]
  exact v393700 _ _ _ subset_rfl

theorem w666480 (v : Fin 3) {γ μ θ N : ℝ} {𝒦 : Submodule K (v129527 K (w949607 (m + 1)))} {P A : v129527 K (w158898 2 (m + 1))}
    (hP : P ∈ w271546 p _ K 1 μ) (hA : A ∈ w271546 p _ K 1 γ)
    (hK : ∀ R, R ∈ w271546 p _ K 1 (γ + θ) → R ∈ w240864 p _ K (w502878 {4, 5, 6}) θ →
      R ∈ w271546 p _ K (w502878 {0, 1}) (4 * θ) → v602423 p K m P * R ∈ 𝒦)
    (hN : μ + γ + θ ≤ N) {Q : v129527 K (w949607 (m + 1))} (hQ : Q ∈ w240864 p _ K 1 θ) :
    v602423 p K m (P * A) * Q ∈ 𝒦 ⊔ (w935308 p K m v (3 * θ) ⊓ w722469 p _ K N) := by
  rw [map_mul, mul_assoc, w146255 A, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  set d := v957260 p 1 I
  set E := ev K _ (w405912 p K m) (D p K I A)
  set H := ev K _ (v066965 p K m) (monomial I 1)
  have hD := w780248 I hA
  have hE : E ∈ w271546 p _ K 1 (γ - d) := by
    simpa only [w263582, Int.cast_one, one_mul] using w435199 w504630 zero_le_one w632611 hD
  have hI1 : (monomial I 1 : v129527 K (w158898 2 (m + 1))) ∈ w271546 p _ K 1 d := w606670.mpr fun a ha => by
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]
  have hH : H ∈ w271546 p _ K 1 d := by
    simpa only [w263582, Int.cast_one, one_mul] using w435199 w504630 zero_le_one w413737 hI1
  by_cases hI : 3 * θ < d
  ·
    refine Submodule.mem_sup_right ⟨?_, ?_⟩
    · rw [show v602423 p K m P * (E * H * Q) = H * (v602423 p K m P * E * Q) by ring]
      exact w123206 (w531367 v hI) _
    · exact w239601 (fun _ => le_rfl) (by linarith)
        (w888703 (w684752 hP) (w888703 (w294710 hE hH) hQ))
  ·
    refine Submodule.mem_sup_left (hK _ ?_ ?_ ?_)
    · exact w333856 (fun _ => le_rfl) (by linarith) (w252369 (w888703 (w294710 hE hH) hQ))
    · have := w888703 (w294710 (w435199 w504630 le_rfl (w025208 (by decide) (by decide)) hD)
        (w435199 w504630 le_rfl w871118 hI1)) (w239601 (w098932 {4, 5, 6}) le_rfl hQ)
      exact w239601 (fun _ => le_rfl) (by simp) this
    · have := w294710 (w294710 (w435199 (T := {0, 1}) w504630 le_rfl (w025208 (by decide) (by decide)) hD)
        (w333856 (w098932 {0, 1}) le_rfl hH)) (w252369 (w239601 (w098932 {0, 1}) le_rfl hQ))
      exact w333856 (fun _ => le_rfl) (by push_cast; linarith) this

end w357961.w560388.w846893.w360855
