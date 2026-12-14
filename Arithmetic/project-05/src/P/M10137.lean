module

public import P.M89310
public import P.M73014
public import Mathlib.NumberTheory.MahlerMeasure

@[expose] public section

namespace w387988.w206840

open Polynomial w439130.V.w618655

private theorem w706148 {f : ℤ[X]} (hf : f ≠ 0) (L : ℕ) :
    ∃ b ≤ f.natDegree, ∀ i < L, f.eval ((b * L + i : ℕ) : ℤ) ≠ 0 := by
  classical
  set Z := (Finset.range ((f.natDegree + 1) * L)).filter fun n : ℕ => f.eval (n : ℤ) = 0
  have w512847 : Z.card ≤ f.natDegree := by
    refine (Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℤ)) (t := f.roots.toFinset)
      (fun n hn => ?_) fun m _ n _ h => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' f))
    · simp only [Z, Finset.mem_coe, Finset.mem_filter] at hn
      simp [hf, hn.2]
    · exact Nat.cast_injective h
  have hcard : (Z.image (· / L)).card < (Finset.range (f.natDegree + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans w512847)
  obtain ⟨b, hb, w746082⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at hb
  refine ⟨b, Nat.lt_succ_iff.mp hb, fun i hi h0 => w746082 (Finset.mem_image.mpr
    ⟨b * L + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h0⟩, ?_⟩)⟩
  · calc b * L + i < (b + 1) * L := by rw [add_mul, one_mul]; omega
      _ ≤ (f.natDegree + 1) * L := Nat.mul_le_mul_right _ hb
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]

private theorem w801303 {g : ℤ[X]} (hg : g.IsPrimitive) (a : ℤ) :
    (taylor a g).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd] at hg ⊢
  intro d hd
  refine hg d ?_
  simpa [taylor_taylor] using map_dvd (taylorAlgHom (-a)) hd

private theorem w713065 {q : ℂ[X]} (hlc : 1 ≤ ‖q.leadingCoeff‖) {w : ℂ}
    (hw : q.IsRoot w) : ‖w‖ ≤ q.mahlerMeasure := by
  have hq : q ≠ 0 := by
    rintro rfl
    norm_num at hlc
  calc ‖w‖ ≤ max 1 ‖w‖ := le_max_right _ _
    _ ≤ (q.roots.map fun a => max 1 ‖a‖).prod :=
      Multiset.mem_le_prod_of_one_le (fun a => le_max_left 1 ‖a‖) ((mem_roots hq).mpr hw)
    _ ≤ q.mahlerMeasure := prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hlc

private theorem w158286 {G G' : ℕ → ℕ} (hL : Lift G G') (r : ℕ) :
    (r + 1) * (3 * G r + 1) ≤ G' r := by
  have h := hL.1
  have h₁ : r + 1 ≤ G^[1] r := h.v269580 r
  have hB : G r ≤ G^[1] r := le_rfl
  have h₃ : 3 ≤ G^[2] r := le_trans (by norm_num) (h.w397981 r)
  have h₄ : 3 * G r ≤ G^[3] r := h.v904578 h₃ (h.up hB (by norm_num))
  have h₅ : 3 * G r + 1 ≤ G^[4] r :=
    h.v707039 h₄ (h.up (le_trans (by norm_num) (h.w397981 r)) (by norm_num))
  exact hL.le (h.v904578 (h.up h₁ (by norm_num)) h₅) (by norm_num)

theorem w717922 : w060590 := by
  intro G G' hL hM r p c hp w110546 hdr hdisc hc w652731 w907166
  set B := G r
  set L := 3 * B + 1
  have hlen := w158286 hL r
  obtain ⟨b, hb, w150941⟩ := w706148 hp.ne_zero L
  have w751357 : b ≤ r := hb.trans hdr
  have key (j : ℕ) (hj : j ≤ 2 * B + 1) (z : ℂ) (hz : (p.map (Int.castRingHom ℂ)).IsRoot z) :
      ‖z - ((b * L + j : ℕ) : ℂ)‖ ≤ B := by
    set q := taylor ((b * L + j : ℕ) : ℤ) p
    have w146431 : q.discr = p.discr := by
      simp only [q, taylor_apply]
      exact w499857 p _
    have hq : (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B := by
      refine hM r q c (w801303 hp _) (by rwa [natDegree_taylor])
        (by rwa [w146431]) hc w652731 fun i hi => ?_
      have heval : q.eval (i : ℤ) = p.eval ((b * L + (j + i) : ℕ) : ℤ) := by
        rw [taylor_eval]
        push_cast
        ring_nf
      have hlt : b * L + (j + i) < G' r :=
        calc b * L + (j + i) < (b + 1) * L := by rw [add_mul, one_mul]; omega
          _ ≤ (r + 1) * L := Nat.mul_le_mul_right _ (by omega)
          _ ≤ G' r := hlen
      have w713276 := w150941 (j + i) (by omega)
      rw [leadingCoeff_taylor, w146431, heval]
      exact ⟨w713276, (w907166 _ hlt).resolve_left w713276⟩
    refine le_trans (w713065 ?_ ?_) hq
    · rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast,
        Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr (w801303 hp _).ne_zero)
    · rw [IsRoot.def, map_taylor, taylor_eval, eq_intCast, Int.cast_natCast, sub_add_cancel]
      exact hz
  have w795580 : 0 < (p.map (Int.castRingHom ℂ)).degree := by
    rw [degree_map_eq_of_injective (RingHom.injective_int _)]
    exact natDegree_pos_iff_degree_pos.mp w110546
  obtain ⟨z, hz⟩ := Complex.exists_root w795580
  have h₀ := key 0 (by omega) z hz
  have h₁ := key (2 * B + 1) le_rfl z hz
  have hdist : ((2 * B + 1 : ℕ) : ℂ) = (z - ((b * L + 0 : ℕ) : ℂ)) -
      (z - ((b * L + (2 * B + 1) : ℕ) : ℂ)) := by
    push_cast
    ring
  have h₂ : ((2 * B + 1 : ℕ) : ℝ) ≤ B + B := by
    rw [← Complex.norm_natCast, hdist]
    exact (norm_sub_le _ _).trans (add_le_add h₀ h₁)
  push_cast at h₂
  linarith

end w387988.w206840
