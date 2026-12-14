module

public import P.M45919
public import P.M06834
public import P.M78263
public import P.M94537
public import P.M55086
public import P.M08736
public import P.M35098
public import P.M33027
public import P.M04575
public import P.M78089
public import P.M44989

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w978382

open w920300.w403676.w978382.w490973

variable {k : ℕ}

def w618671 (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := (w714982 R).trans Fin.revPerm

theorem w030148 {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((w618671 R p : Fin (2 * R * k)) : ℕ) = 2 * R * k - 1 - (w714982 R p : ℕ) := by
  simp [w618671, Fin.val_rev]
  omega

theorem w946895 {W : Type*} [AddCommGroup W] [Module ℚ W] {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : ι → W) (j : κ) : v089970 W (w223589 ℚ e) x j = x (e.symm j) := by
  rw [w357961.w830422, Finset.sum_eq_single (e.symm j)]
  · simp [w223589]
  · intro i _ hi
    have : e i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [w223589, this]
  · simp

theorem w654210 {W : Type*} [AddCommGroup W] [Module ℚ W] (d : ℕ) (y : Fin (d + 1) → W) (u : Unit) :
    v089970 W (w781849 ((1 : ℚ), 0) (d + 1)) y u = y (Fin.last d) := by
  rw [w357961.w830422, Finset.sum_eq_single (Fin.last d)]
  · simp [w781849]
  · intro i _ hi
    have hi' : (i : ℕ) < d := Fin.val_lt_last hi
    simp [w781849]
    left
    omega
  · simp

theorem w002460 {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (w714982 R p : ℕ) → x p = 0) (m : Fin (2 * R * k))
    (hm : d < (m : ℕ)) : v089970 W (w837720 ℚ (w279570 node R)) x m = 0 := by
  rw [w357961.w830422]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases lt_or_ge (w714982 R p : ℕ) m with h | h
  · simp [w837720, w199652 node h]
  · simp [hx p (by omega)]

theorem w204869 {W : Type*} [AddCommGroup W] [Module ℚ W] (node : Fin k → ℤ) {R d : ℕ}
    (x : Fin (2 * R) × Fin k → W) (hx : ∀ p, d < (w714982 R p : ℕ) → x p = 0) (hd : d < 2 * R * k) :
    v089970 W (w837720 ℚ (w279570 node R)) x ⟨d, hd⟩ = x ((w714982 R).symm ⟨d, hd⟩) := by
  rw [w357961.w830422, Finset.sum_eq_single ((w714982 R).symm ⟨d, hd⟩)]
  · have h1 := w537571 node ((w714982 R).symm ⟨d, hd⟩)
    rw [Equiv.apply_symm_apply] at h1
    simp [w837720, h1]
  · intro p _ hp
    have w713276 : (w714982 R p : ℕ) ≠ d := fun h => hp (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
    rcases lt_or_gt_of_ne w713276 with h | h
    · simp [w837720, w199652 node (n := ⟨d, hd⟩) h]
    · simp [hx p h]
  · simp

theorem w427475 {A : v746865} (E : w494126 A k) (node : Fin k → ℤ) (hg : ∀ v, E.w858857 v = w320320 (node v))
    {R : ℕ} (hR : ∀ v, E.R v = R) {n : ℕ} (hn : n < 2 * R * k) :
    w883580.w888118 n (v746865.v639631 (w618671 R) (pull node R (w239560 E.z R))) =
      (E.w915440 (2 * R * k - 1 - n + 1)).map (w781849 ((1 : ℚ), 0) (2 * R * k - 1 - n + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, 2 * R * k - 1 - n = d := ⟨_, rfl⟩
  rw [hd]
  have w490760 : d < 2 * R * k := by omega
  have hP := w361881 E node hg hR
  have hsymm : (w618671 R).symm ⟨n, hn⟩ = (w714982 R).symm ⟨d, w490760⟩ := by
    rw [Equiv.symm_apply_eq]
    ext
    rw [w030148, Equiv.apply_symm_apply]
    simp only
    omega
  ext c
  rw [w883580.w920570 hn, v747052.Sub.v501117]
  constructor
  · rintro ⟨g, w839725, h0, hc⟩
    obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 w839725
    have hxv : ∀ p, d < (w714982 R p : ℕ) → x p = 0 := fun p hp => by
      have h := h0 (w618671 R p) (by rw [w030148]; omega)
      rwa [w946895, Equiv.symm_apply_apply] at h
    rw [hP, v747052.Sub.v205885] at hx
    refine ⟨fun m => v089970 A.M.W (w837720 ℚ (w279570 node R)) x (Fin.castLE w490760 m),
      (w666343 E node hg hR w490760 _ (w002460 node x hxv)).1 hx, ?_⟩
    funext u
    rw [w654210, ← hc, w946895, hsymm, ← w204869 node x hxv w490760]
    rfl
  · rintro ⟨y', hy', hc⟩
    let y : Fin (2 * R * k) → A.M.W := fun m => if h : (m : ℕ) ≤ d then y' ⟨m, by omega⟩ else 0
    have hyv : ∀ m : Fin (2 * R * k), d < (m : ℕ) → y m = 0 := fun m hm => by
      simp [y, not_le.2 hm]
    have w592256 : (fun m : Fin (d + 1) => y (Fin.castLE w490760 m)) = y' := by
      funext m
      have hm : (m : ℕ) ≤ d := Nat.lt_succ_iff.1 m.isLt
      simp [y, hm]
    have hy : y ∈ (E.w915440 (2 * R * k)).1 := (w666343 E node hg hR w490760 y hyv).2 (w592256 ▸ hy')
    obtain ⟨x, hxB, hxv⟩ := w085804 node y d hyv
    refine ⟨v089970 A.M.W (w223589 ℚ (w618671 R)) x,
      v747052.Sub.v501117.2 ⟨x, by rw [hP, v747052.Sub.v205885, hxB]; exact hy, rfl⟩, fun j hj => ?_, ?_⟩
    · rw [w946895]
      refine hxv _ ?_
      have h := w030148 (R := R) ((w618671 R).symm j)
      rw [Equiv.apply_symm_apply] at h
      omega
    · rw [w946895, hsymm, ← w204869 node x hxv w490760, hxB, ← hc, w654210]
      simp [y]
      rfl

theorem w816126 : ∃ C : ℝ, ∀ (A : v746865) (d : v622112 A) (k : ℕ) (E : w494126 A k) (node : Fin k → ℤ)
    (R : ℕ), 1 ≤ k → Function.Injective node → (∀ v, E.w858857 v = w320320 (node v)) → (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.v892529 (1, 0)) ≤ -d.deg (pull node R (w239560 E.z R)) + C * k * R * Real.log (2 * k * R) := by
  refine ⟨4, fun A d k E node R hk _ hg hR hR1 => ?_⟩
  have hN2 : 2 ≤ 2 * R * k := by
    calc 2 = 2 * 1 * 1 := rfl
      _ ≤ 2 * R * k := by gcongr
  have w106157 : A.v968609 (pull node R (w239560 E.z R)) :=
    v746865.w258868 _ (v746865.w929122 fun v => v746865.w739496 fun m => (E.fin v).2 _)
  have w089497 : A.v968609 (v746865.v639631 (w618671 R) (pull node R (w239560 E.z R))) := v746865.w807091 _ w106157
  have w431676 := w883580.w600281 d w089497
  rw [d.reindex _ _ w106157] at w431676
  have w479898 : E.w932892 ((1 : ℚ), 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [w904492.v999155.v957874, E.cast v, hg v, w320320, w837720]
  have w258903 : ∑ n ∈ Finset.range (2 * R * k),
      d.deg (w883580.w888118 n (v746865.v639631 (w618671 R) (pull node R (w239560 E.z R)))) =
        ∑ j ∈ Finset.range (2 * R * k), d.deg ((E.v892529 ((1 : ℚ), 0)).step ((E.w492462 : ℝ) - (j : ℕ))) := by
    rw [← Finset.sum_range_reflect (fun j : ℕ => d.deg ((E.v892529 ((1 : ℚ), 0)).step ((E.w492462 : ℝ) - (j : ℕ))))]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [w427475 E node hg hR hn, w982506.w423134 E.tov999155 w479898]
  have w181890 : 2 * E.w492462 = 2 * R * k := by
    simp [w904492.v999155.w492462, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hq : v385319 ((1 : ℤ), (0 : ℤ)) = ((1 : ℚ), (0 : ℚ)) := by simp [v385319]
  have hD := w883580.w311927.w343081 d E (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left (hq ▸ w479898)
  rw [hq, Finset.sum_neg_distrib, w181890] at hD
  have hc1 : 1 ≤ Nat.clog 2 (2 * R * k) := Nat.clog_pos (by norm_num) hN2
  have w462571 : 2 ^ (Nat.clog 2 (2 * R * k) - 1) < 2 * R * k := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN2
    simpa [Nat.pred_eq_sub_one] using this
  have w463900 : ((Nat.clog 2 (2 * R * k) : ℝ) - 1) * Real.log 2 < Real.log ((2 * R * k : ℕ) : ℝ) := by
    have h := Real.log_lt_log (by positivity)
      (show ((2 : ℝ) ^ (Nat.clog 2 (2 * R * k) - 1)) < ((2 * R * k : ℕ) : ℝ) by exact_mod_cast w462571)
    rw [Real.log_pow, Nat.cast_sub hc1, Nat.cast_one] at h
    exact h
  have w667311 : Real.log 2 ≤ Real.log ((2 * R * k : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have w751008 : ((2 * R * k : ℕ) : ℝ) = 2 * k * R := by push_cast; ring
  have hconst : ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2 ≤
      4 * k * R * Real.log (2 * k * R) := by
    calc ((2 * R * k : ℕ) : ℝ) * (Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2
        = ((2 * R * k : ℕ) : ℝ) * ((Nat.clog 2 (2 * R * k) : ℝ) * Real.log 2) := by ring
      _ ≤ ((2 * R * k : ℕ) : ℝ) * (2 * Real.log ((2 * R * k : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sub_mul, one_mul] at w463900
        linarith
      _ = 4 * k * R * Real.log (2 * k * R) := by rw [w751008]; ring
  linarith

theorem w326513 (f : ℝ → ℝ) (R : ℕ) :
    ∑ m : Fin (2 * R), f ((R : ℝ) - (m : ℕ)) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f (i : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => f ((R : ℝ) - (m : ℕ)))]
  refine Finset.sum_nbij' (fun m : ℕ => (R : ℤ) - m) (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hm ⊢
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro m _
    simp
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_Ioc] at hi
    omega
  · intro m _
    push_cast
    rfl

theorem w032431 {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k) {R : ℕ} (hR : ∀ v, E.R v = R) :
    d.deg (w239560 E.z R) = -∑ v, d.D (E.z v) := by
  have hw : ∀ v (m : Fin (2 * R)), A.v968609 ((E.z v).step ((R : ℝ) - (m : ℕ))) := fun v m => (E.fin v).2 _
  rw [w239560, d.w195057 (fun v => v746865.w739496 (hw v)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hint : w904492.w327685 (E.z v) R := hR v ▸ E.int v
  rw [d.w296861 (hw v), w883580.w040759 d (E.fin v) hint, neg_neg]
  exact w326513 (fun a => d.deg ((E.z v).step a)) R

end w978382

end w920300.w403676
