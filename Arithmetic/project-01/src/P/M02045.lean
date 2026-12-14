import P.M88644
import P.M27318
import P.M60175

set_option autoImplicit false

noncomputable section
namespace w616241
open w018216 w018216.w052580 NumberField Height MvPolynomial Module w439130.V w439130.v819083
open w439130.V.w618655 (v992012 w536890 w015344 w951798)

theorem w064873 (m e : ℕ) : (w998951 (Fin m) e).toFinset.card ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m := by
  classical
  let mon : (Fin m → Fin (e + 1)) → Fin m →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have w295639 : ∀ H : MvPolynomial (Fin m) ℤ, v992012 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, v992012 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin m → Fin (e + 1) =>
    Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H v => H.coeff (mon v)) (fun H hH => ?_) (fun H hH H' w837062 h => ?_)).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 ?_)
    have := hcoeff H (by simpa using hH) (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := w295639 H (by simpa using hH) a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := w295639 H' (by simpa using w837062) a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']
  · rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
    have : (0 : ℤ) < 2 ^ e := by positivity
    push_cast
    rw [pow_add]
    linarith

theorem w504989 (m e : ℕ) : ∃ H : MvPolynomial (Fin m) ℤ, H ≠ 0 ∧
    H.totalDegree ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m * e ∧
    ∀ (F : Type) [Field F] (x : Fin m → F), w536890 e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (w998951 (Fin m) e).toFinset.erase 0, H,
    Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun H hH =>
      ((Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_erase hH)).1).trans ?_)
    exact Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (w064873 m e))
  · rintro F _ x ⟨H, h0, hb, hx⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

theorem w577070 (m : ℕ) (j : Fin (m + 3)) : v992012 1 (v779970 m j) := by
  obtain ⟨-, h0, hX, hC, -⟩ := w951798 (Fin m ⊕ Empty) Empty 1 1 0 0
  induction j using w358125 with
  | h0 => exact h0
  | h1 => exact h0
  | h2 => exact hC 1 (by norm_num)
  | h k => exact hX _

theorem w472939 {E : ℕ → ℕ} (hQ : w842224 E) {m g : ℕ} (hm : 1 ≤ m) (hg₀ : g = m * (m + 4)) :
    w073482 m ((2 ^ (E g + 2)) ^ (E g + 1) ^ m * E g) (E g) := by
  have hcard : Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)) ≤ g := by
    rw [hg₀, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_empty]
    exact le_of_eq (by ring)
  have hg : 2 * m ≤ g := by nlinarith
  have hb : ∀ q : Fin m × Fin (m + 3), v992012 g (v779970 m (v456095 q.1) - v779970 m q.2) := fun q => by
    rw [sub_eq_add_neg]
    exact (w951798 _ Empty 2 g _ 0).1 (by omega) ((w951798 _ Empty 1 1 _ _).2.2.2.2.2.1 (w577070 m _)
      ((w951798 _ Empty 1 1 _ 0).2.2.2.2.1 (w577070 m _)))
  have hb1 : v992012 g (1 : MvPolynomial (Fin m ⊕ Empty) ℤ) :=
    (w951798 _ Empty 1 g _ 0).1 (by omega) (w577070 m 2)
  obtain ⟨H, w152520, hd, hH⟩ := w504989 m (E g)
  refine ⟨H, w152520, hd, fun F _ _ z z0 w617143 w020316 hz a b ha hb' => ?_⟩
  have w167635 : ∀ j, aeval (Sum.elim (fun k => z (v456095 k)) fun e : Empty => e.elim) (v779970 m j) = z j := fun j => by
    induction j using w358125 with
    | h0 => rw [z0, w492769, map_zero]
    | h1 => rw [w617143, w277257, map_zero]
    | h2 => rw [w020316, w392869, map_one]
    | h k => rw [w558930, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => v779970 m (v456095 q.1) - v779970 m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (v456095 k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (v456095 q.1) - z q.2) (w018216.w052580.v739766 F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [w167635])
    (fun s q => by simp [w018216.w052580.v739766, Fintype.sum_sum_type, w645605, apply_ite (aeval _)])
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

end w616241
