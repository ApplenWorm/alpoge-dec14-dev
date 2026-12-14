import P.M40728
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w231710
open Matrix Complex w810138 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem w505743 {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
def w877789 {k : w870640} [NumberField k] (x : k) : ℝ := logHeight₁ x / Module.finrank ℚ k
section
variable {k : w870640} [NumberField k]
theorem w307508 (x : k) : 0 ≤ w877789 x := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem w422056 (h0 : v019152) {k' : w870640} [NumberField k'] {x : k} {x' : k'} (e : (x : ℂ) = x') : w877789 x = w877789 x' := by
  have a := w948957 h0 k x 1 one_ne_zero
  have b := w948957 h0 k' x' 1 one_ne_zero
  rw [div_one] at a b
  have c : (fun i => ((![x, 1] i : k) : ℂ)) = fun i => ((![x', 1] i : k') : ℂ) := funext (Fin.forall_fin_two.2 ⟨e, rfl⟩)
  exact a.symm.trans ((congrArg w958879 c).trans b)
theorem w711638 {κ : Type} [Fintype κ] (y : κ → k) : ht y = ∑ i, w877789 (y i) := Finset.sum_div _ _ _
theorem w100778 {κ : Type} [Fintype κ] (y : κ → k) (i : κ) : w877789 (y i) ≤ ht y :=
  (Finset.single_le_sum (fun i _ => w307508 (y i)) (Finset.mem_univ i)).trans (w711638 y).ge
theorem w287986 (x : k) (n : ℤ) : w877789 (x ^ n) = n.natAbs * w877789 x := by rw [w877789, logHeight₁_zpow, mul_div_assoc, w877789]
theorem w721555 {ι : Type} [Fintype ι] (x : ι → k) : w877789 (∏ i, x i) ≤ ∑ i, w877789 (x i) :=
  (div_le_div_of_nonneg_right (logHeight₁_prod_le _ _) (Nat.cast_nonneg _)).trans (Finset.sum_div _ _ _).le
theorem w368166 (a b c d : k) : w877789 (a * b / (c * d)) ≤ w877789 a + w877789 b + (w877789 c + w877789 d) := by
  simp only [w877789, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans (add_le_add (logHeight₁_mul_le _ _)
    ((logHeight₁_inv _).le.trans (logHeight₁_mul_le _ _)))
theorem w407805 (h0 : v019152) {X : Type} [Fintype X] {T : w300491 (g + r)} {c₀ : w570889 r → w529675 g M} {e : X → w570889 r → ℤ} {k' : w870640}
    [NumberField k'] {y : w247873 g r M × w247873 g r M → k'} (hy : ∀ i, (y i : ℂ) = w022064 (w228282.co M T) i)
    (ne : ∀ o, w228282.co M T (o, c₀ o) ≠ 0) (he : ∀ χ, ∑ o, e χ o = 0) (z : w247873 g r M ⊕ X → k) (hz : ∀ j, (z j : ℂ) = w902116 c₀ e T j) :
    (∀ j, w877789 (z j) ≤ (1 + ∑ χ, ∑ o, ((e χ o).natAbs : ℝ)) * ht y) ∧
    ((∀ o, w228282.co M T (o, c₀ o) = w228282.co M T (none, c₀ none) ∨ ∃ χ, e χ o ≠ 0 ∧
      ∀ o' ≠ o, e χ o' = 0 ∨ w228282.co M T (o', c₀ o') = w228282.co M T (none, c₀ none)) →
      ht y ≤ Fintype.card (w247873 g r M × w247873 g r M) * (4 * ht z)) := by
  have a1 : ∀ p, w877789 (z (.inl p)) = w877789 (y (p, p.1, c₀ p.1)) := fun p => w422056 h0 (by rw [hz, hy]; rfl)
  have a2 : ∀ χ, w877789 (z (.inr χ)) = w877789 (∏ o, y ((o, c₀ o), none, c₀ none) ^ e χ o) := fun χ => w422056 h0 (by
    rw [hz]
    change ∏ o, w228282.co M T (o, c₀ o) ^ e χ o = algebraMap k' ℂ _
    rw [← w505743 (fun o => w228282.co M T (o, c₀ o)) (e χ) (he χ) (ne none), map_prod]
    exact Finset.prod_congr rfl fun o _ => by rw [map_zpow₀, IntermediateField.algebraMap_apply, hy]; rfl)
  have w253539 : 0 ≤ ht y := (Finset.sum_nonneg fun i _ => w307508 (y i)).trans (w711638 y).ge
  have s0 : ∀ χ, 0 ≤ ∑ o, ((e χ o).natAbs : ℝ) := fun χ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨?_, fun h => ?_⟩
  · rintro (p | χ)
    · exact ((a1 p).le.trans (w100778 y _)).trans
        (le_mul_of_one_le_left w253539 (le_add_of_nonneg_right (Finset.sum_nonneg fun χ _ => s0 χ)))
    · refine (a2 χ).le.trans ((w721555 _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le
        zero_le_one (Finset.single_le_sum (fun χ _ => s0 χ) (Finset.mem_univ χ))) w253539)))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun o _ => (w287986 _ _).le.trans (mul_le_mul_of_nonneg_left (w100778 y _) (Nat.cast_nonneg _))
  have one : ∀ o, w228282.co M T (o, c₀ o) = w228282.co M T (none, c₀ none) → y ((o, c₀ o), none, c₀ none) = 1 := fun o h =>
    Subtype.ext (by
      rw [hy]
      change w228282.co M T (o, c₀ o) / w228282.co M T (none, c₀ none) = 1
      rw [h, div_self (ne none)])
  have a3 : ∀ o, w877789 (y ((o, c₀ o), none, c₀ none)) ≤ ht z := fun o => by
    obtain h | ⟨χ, h1, h2⟩ := h o
    · rw [one o h, w877789, logHeight₁_one, zero_div]
      exact (w307508 _).trans (w100778 z (.inl (o, c₀ o)))
    · refine le_trans ?_ (w100778 z (.inr χ))
      rw [a2, Finset.prod_eq_single o (fun o' _ ho => ?_) (by simp), w287986]
      · exact le_mul_of_one_le_left (w307508 _) (Nat.one_le_cast.2 (Int.natAbs_pos.2 h1))
      · rcases h2 o' ho with h | h
        · rw [h, zpow_zero]
        · rw [one o' h, _root_.one_zpow]
  rw [w711638, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ⟨p, q⟩ _ => ?_
  have e : y (p, q) = y (p, p.1, c₀ p.1) * y ((p.1, c₀ p.1), none, c₀ none) /
      (y (q, q.1, c₀ q.1) * y ((q.1, c₀ q.1), none, c₀ none)) := (algebraMap k' ℂ).injective (by
    simp only [map_div₀, map_mul, IntermediateField.algebraMap_apply, hy, w022064, div_mul_div_cancel₀ (ne _),
      div_div_div_cancel_right₀ (ne none)])
  rw [e]
  refine (w368166 _ _ _ _).trans ?_
  linarith [a1 p, a1 q, a3 p.1, a3 q.1, w100778 z (.inl p), w100778 z (.inl q)]
end

theorem w450894 {𝔲 : Sub r} {T : w300491 (g + r)} {k : w870640} (h : ∀ e : w247873 g r M → ℤ, ∑ j, e j = 0 →
    (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (w693447 S) = 0) → ∏ j, w228282.co M T j ^ e j ∈ k) {X : Type} (c₀ : w570889 r → w529675 g M)
    {e : X → w570889 r → ℤ} (he : ∀ χ, w728383 𝔲 (e χ)) (j) : w902116 c₀ e T j ∈ k := by
  classical
  rcases j with p | χ
  · change w228282.co M T p / w228282.co M T (p.1, c₀ p.1) ∈ k
    by_cases hp : p = (p.1, c₀ p.1)
    · rw [← hp]
      by_cases z : w228282.co M T p = 0
      · rw [z, div_zero]; exact zero_mem _
      · rw [div_self z]; exact one_mem _
    · have := h (Pi.single p 1 - Pi.single (p.1, c₀ p.1) 1) (by simp) fun S _ => by
        simp [sub_mul, Pi.single_apply]
      rw [Fintype.prod_eq_mul _ _ hp fun x hx => by simp [hx.1, hx.2], Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_same, Pi.single_eq_of_ne hp, Pi.single_eq_of_ne (Ne.symm hp)] at this
      simpa [div_eq_mul_inv] using this
  · have := h (fun j => if j.2 = c₀ j.1 then e χ j.1 else 0) (by simpa [Fintype.sum_prod_type] using (he χ).1)
      fun S hS => by simpa [Fintype.sum_prod_type] using (he χ).2 S hS
    simpa [Fintype.prod_prod_type, w902116] using this

theorem w578772 {a q h : ℕ → ℝ} {C : ℝ} (a0 : ∀ m, 0 ≤ a m) (ha : ∀ m, a m ≤ C * q m) (hq : ∀ m, 0 < q m)
    (hh : ∀ m : ℕ, (m + 1) * q m < h m) : Tendsto (fun m => a m / h m) (hyperfilter ℕ) (𝓝 0) := by
  have p : ∀ m : ℕ, 0 < (m + 1) * q m := fun m => mul_pos (by positivity) (hq m)
  refine (squeeze_zero (fun m => div_nonneg (a0 m) ((p m).trans (hh m)).le) (fun m => ?_)
    (mul_zero C ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)).mono_left Nat.hyperfilter_le_atTop
  refine (div_le_div₀ ((a0 m).trans (ha m)) (ha m) (p m) (hh m).le).trans (le_of_eq ?_)
  rw [mul_div_mul_right _ _ (hq m).ne', mul_one_div]

theorem triv (k : Type) [Field k] : ∃ v : AbsoluteValue k ℝ, (∀ p, v p ≤ 1) ∧ ∀ p q, v (p + q) ≤ Real.exp 0 * max (v p) (v q) := by
  classical
  have a : ∀ p : k, (AbsoluteValue.trivial : AbsoluteValue k ℝ) p ≤ 1 := fun p => by
    by_cases h : p = 0 <;> simp [h]
  refine ⟨_, a, fun p q => ?_⟩
  rw [Real.exp_zero, one_mul]
  by_cases h : p = 0
  · rw [h, zero_add]; exact le_max_right _ _
  · exact (a _).trans (le_max_of_le_left (AbsoluteValue.trivial_apply h).ge)

structure w544874 {𝔲 : Sub r} (D : v974137 g r M 𝔲) (E : w870640) (V : Set (w300491 (g + r)))
    (θ : Finset (w892880 r) × (w570889 r → w529675 g M) × Set (w247873 g r M)) where
  T : w300491 (g + r)
  (k k₁ : w870640)
  w086941 : NumberField k
  w191699 : NumberField k₁
  y : w247873 g r M × w247873 g r M → k₁
  t : ℝ
  mem : T ∈ V
  le : E ≤ k
  ζ : w882505 M ∈ k
  rat : ∀ i, w022064 (D.θ T) i ∈ k
  w715738 : w703009 M T k₁ y
  w754461 : w740649 𝔲 V T
  wt : w654877 k (v261831 M 𝔲 T) t
  bij : Function.Bijective fun (S : 𝔲) (m : θ.1) => w693447 S.1 m.1
  ne : ∀ o, w228282.co M T (o, θ.2.1 o) ≠ 0
  nm : ∀ μ ∈ θ.1, w228282.co M T (some μ, θ.2.1 (some μ)) = w228282.co M T (none, θ.2.1 none)
  w095070 : ∀ j, w228282.co M T j = 0 ↔ j ∈ θ.2.2
attribute [instance] w544874.w086941 w544874.w191699
theorem w708056 (k : w870640) [NumberField k] {P t} (h : w654877 k P t) : 0 ≤ w909225 k ∧ 0 ≤ t ∧ (0 : ℝ) < Module.finrank ℚ k := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  exact ⟨div_nonneg ((Real.log_intCast_nonneg _).trans (Real.log_abs _).ge) d.le,
    nonneg_of_mul_nonneg_left (h ∅ fun _ h => absurd h (Finset.notMem_empty _)) d, d⟩


end w228282.w642562.w231710
