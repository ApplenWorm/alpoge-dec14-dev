module

public import P.M31534
public import P.M88238
import P.M44211

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem w771808 (C : w039973) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → v297605) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {w009972 j h G : ℝ} (w604525 : 0 < w009972) (hj : 0 ≤ j)
    (hG : Flat.w844658 y ≤ G) (w736210 : 0 < G)
    (w125360 : w739545 T y (C.F.val (w156992 T y) - w009972) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → v955943 V) :
    ∑ ℓ ∈ S, Real.log ℓ *
      (C.F.val (w156992 (w595371 T (z ℓ).w401430) y) - v510590 C.F.tov412880 ℓ G (w595371 T (z ℓ).w401430) y) ≤ h + j := by
  haveI : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := v955943.w137291 fun i : S => z i
  obtain ⟨ord, w472461, ht⟩ := w660918.w026385 t
  have w574403 : w660918.v986516 (w595371 T w.w401430) y ord (h + 0) (j + 0)
      {F | C.F.val (w156992 (w595371 T w.w401430) y) - w009972 ≤ F.val (w156992 (w595371 T w.w401430) y)} := by
    refine (w660918.w146242 w472461 ht A hA (fun F hF => w125360 F ?_) hh).w595371
      (w660918.w638363 w472461 w) h0 w.w989443
    rw [Set.mem_setOf_eq, C.F.mul _ _ y h0 w.w989443, F.mul _ _ y h0 w.w989443] at hF
    linarith [w660918.w709797 C.F F w y]
  have hsum := w660918.v986516.w889596 C (hT.w595371 w.v950772)
    (w085598 h0 w.w989443) w604525 (by linarith) hG w736210 w574403 hS
  simp only [add_zero] at hsum
  refine le_trans (sum_le_sum fun ℓ hℓ => ?_) hsum
  exact mul_le_mul_of_nonneg_left (w660918.w701110 (hS ℓ hℓ)
    ((C.F.w385255 y).trans_le hG) w736210 hw h0 ⟨ℓ, hℓ⟩) (Real.log_natCast_nonneg ℓ)

theorem w050328 (C : w039973) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → v297605) {G : ℝ}
    (hG : Flat.w844658 y ≤ G)
    (w736210 : 0 < G) : w733139 C.F.tov412880 ℓ G y := by
  intro z
  have h1 := w771808 (w009972 := 1) (j := 0) (h := 0) C (w376850 (A := Unit) univ)
    (w842208 univ) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _) one_pos le_rfl
    hG w736210 (fun F _ => by simpa using w261772 (M := Unit) F univ_nonempty y)
    (fun a => by simp [w472680]) {ℓ} (by simpa using hℓ) fun _ => z
  have he : w280625 (w595371 (w472680 (A := Unit) (univ : Finset V)) z.w401430) z.w401430 :=
    w280625.v230986 (fun _ => Equiv.uniqueProd _ _) fun x => by simp [w595371, w472680]
  have hd := w660918.w475955 hℓ ((C.F.w385255 y).trans_le hG) w736210 he z.w989443
  simp only [w660918.w602506] at hd
  simp only [sum_singleton, add_zero, hd] at h1
  by_contra hc
  linarith [mul_pos (Real.log_pos (Nat.one_lt_cast.2 hℓ.one_lt)) (sub_pos.2 (not_le.1 hc))]

theorem w551661 (C : w039973) {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (y : V → v297605) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {w009972 j h G : ℝ} (w604525 : 0 < w009972) (hj : 0 ≤ j)
    (hG : Flat.w844658 y ≤ G) (w736210 : 0 < G)
    (w125360 : w739545 T y (C.F.val (w156992 T y) - w009972) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (w156992 T y) - w816101 C.F.tov412880 ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, w195725⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz : ∀ ℓ : ℕ, ∃ z : v955943 V, v510590 C.F.tov412880 ℓ G (w595371 T z.w401430) y - C.F.val (w156992 z.w401430 y) <
      w816101 C.F.tov412880 ℓ G T y + ε := fun ℓ => by
    obtain ⟨r, ⟨z, rfl⟩, hr⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : v955943 V, r = v510590 C.F.tov412880 ℓ G (w595371 T z.w401430) y - C.F.val (w156992 z.w401430 y)})
      ⟨_, ⟨0, finZeroElim, finZeroElim⟩, rfl⟩ hε
    exact ⟨z, hr⟩
  choose z hz using hz
  have key := w771808 C hT h0 y t A hA w604525 hj hG w736210 w125360 hh S hS z
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (w156992 T y) - w816101 C.F.tov412880 ℓ G T y) ≤
      ∑ ℓ ∈ S, (Real.log ℓ *
        (C.F.val (w156992 (w595371 T (z ℓ).w401430) y) - v510590 C.F.tov412880 ℓ G (w595371 T (z ℓ).w401430) y) +
        Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [C.F.mul _ _ y h0 (z ℓ).w989443, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith

def _root_.w357961.w039973.w832446 (C : w039973) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (y : V → v297605) (hy : 0 < Flat.w844658 y) : w315049 V :=
  v174784.w832446 hℓ (C.F.w385255 y).le hy (w050328 C hℓ y le_rfl hy)

end w357961.v174784
