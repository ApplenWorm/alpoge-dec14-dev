import P.M33156
import P.M75318

set_option autoImplicit false

noncomputable section
namespace w018216.w052580
open NumberField Height MvPolynomial Module Filter w439130.V w439130.v819083
open w439130.V.w618655 (v992012 w536890 w015344)

theorem w692499 {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, v992012 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem w998951 (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | v992012 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have w295639 : ∀ H : MvPolynomial σ ℤ, v992012 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, v992012 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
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

theorem w638355 (σ : Type) [Finite σ] (e : ℕ) : ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧
    ∀ (F : Type) [Field F] (x : σ → F), w536890 e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (w998951 σ e).toFinset.erase 0, H, Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH,
    ?_⟩
  rintro F _ x ⟨H, h0, hb, hx⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

variable {m : ℕ}

def v779970 (m : ℕ) : Fin (m + 3) → MvPolynomial (Fin m ⊕ Empty) ℤ :=
  Fin.cons 0 (Fin.cons 0 (Fin.cons 1 fun k => X (.inl k)))

theorem w492769 : v779970 m 0 = 0 := rfl
theorem w277257 : v779970 m 1 = 0 := rfl
theorem w392869 : v779970 m 2 = 1 := rfl
theorem w558930 (k : Fin m) : v779970 m (v456095 k) = X (.inl k) := rfl

theorem w358125 {P : Fin (m + 3) → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h : ∀ k, P (v456095 k)) (j : Fin (m + 3)) :
    P j := Fin.cases h0 (Fin.cases h1 (Fin.cases h2 h)) j

theorem w105615 : StrictMono (v456095 (m := m)) := fun _ _ h => by simpa [v456095] using h

theorem w645605 (s : Fin m) (j : Fin (m + 3)) :
    pderiv (.inl s) (v779970 m j) = if j = v456095 s then 1 else 0 := by
  have h2 : (2 : Fin (m + 3)) ≠ v456095 s := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_two] at this
    simp [v456095] at this
  have h0 : (0 : Fin (m + 3)) ≠ v456095 s := (Fin.succ_ne_zero s.succ.succ).symm
  induction j using w358125 with
  | h0 => rw [if_neg h0, w492769, map_zero]
  | h1 => rw [if_neg (w375238 s).ne, w277257, map_zero]
  | h2 => rw [if_neg h2, w392869, pderiv_one]
  | h k =>
    rw [w558930]
    by_cases hk : k = s
    · rw [hk, pderiv_X_self, if_pos rfl]
    · rw [pderiv_X_of_ne (Sum.inl_injective.ne hk), if_neg (w105615.injective.ne hk)]

def v739766 (F : Type) [Field F] (s : Fin m) (q : Fin m × Fin (m + 3)) : F :=
  (if v456095 q.1 = v456095 s then 1 else 0) - if q.2 = v456095 s then 1 else 0

theorem w869275 {F : Type} [Field F] (u : Fin m × Fin (m + 3) → F) (p : Fin m → Fin (m + 3))
    (hp : ∀ k, p k < v456095 k) : w015344 u (v739766 F) (fun k => (k, p k)) = (∏ k, u (k, p k))⁻¹ := by
  rw [w015344, Matrix.det_of_upperTriangular, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Matrix.of_apply, v739766, if_pos rfl, if_neg (hp k).ne, sub_zero, one_div]
  · intro s t h
    have h' : v456095 t < v456095 s := w105615 h
    rw [Matrix.of_apply, v739766, if_neg h'.ne, if_neg ((hp t).trans h').ne, sub_zero, zero_div]

theorem w673672 {E : ℕ → ℕ} (hQ : w842224 E) (m : ℕ) : w642891 m := by
  obtain ⟨g, ⟨hcard, hg⟩, hb, hb1⟩ := (((eventually_ge_atTop
    (Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)))).and (eventually_ge_atTop (2 * m))).and
    ((eventually_all.2 fun q : Fin m × Fin (m + 3) => w692499 (v779970 m (v456095 q.1) - v779970 m q.2)).and
      (w692499 (1 : MvPolynomial (Fin m ⊕ Empty) ℤ)))).exists
  obtain ⟨H, w152520, hH⟩ := w638355 (Fin m) (E g)
  refine ⟨H, E g, w152520, fun F _ _ z z0 w617143 w020316 hz a b ha hb' => ?_⟩
  have w167635 : ∀ j, aeval (Sum.elim (fun k => z (v456095 k)) fun e : Empty => e.elim) (v779970 m j) = z j := fun j => by
    induction j using w358125 with
    | h0 => rw [z0, w492769, map_zero]
    | h1 => rw [w617143, w277257, map_zero]
    | h2 => rw [w020316, w392869, map_one]
    | h k => rw [w558930, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => v779970 m (v456095 q.1) - v779970 m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (v456095 k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (v456095 q.1) - z q.2) (v739766 F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [w167635])
    (fun s q => by simp [v739766, Fintype.sum_sum_type, w645605, apply_ite (aeval _)])
  have w112085 := fun v => w869275 (fun q => z (v456095 q.1) - z q.2) (a v) fun k => (ha v k).1
  have w531709 := fun w => w869275 (fun q => z (v456095 q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [w112085]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [w531709]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [w449595, w112085, w531709, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [w769057]
  congr!

end w018216.w052580
