import P.M78877
import P.M57764
import P.M52583
import P.M90223

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.M.w778720
open w581521 w581521.L Matrix Filter w399838.K

theorem w740118 {F : ℕ → ℕ} (G : w265480 F) : w349446 (w733626 F) := by
  intro D c 𝔱 R r w m h δ ⟨sd, w774495, al, _⟩ hr rR ⟨w575353, hm, β, _, _, e, w807418⟩ t i j
  have b := sd.1
  have := w126738.w975141 v783589.w175094 b
  have : w387423 (w975141 b) D 0 := ⟨sd⟩
  have : w779472 ℝ (w975141 b) c 0 := ⟨al⟩
  have : w779472 ℝ (w975141 b) (D.w569409 c) 12 := ⟨v015092 (w975141 b) 12⟩
  have : w219439 (w975141 b) r 0 := ⟨rR⟩
  have fx : w343542 δ *ᵥ c = c := (w934931 (W := LinearMap.eqLocus (w343542 δ).mulVecLin .id)).2
    (fun a k => (w506176 δ a).trans (congrArg w729349 (t.2.1 a k))) w774495.1.2.2
  have q := Z.w767639.w621043 (L := D.L) (w381899 hm) ((w932100 δ β).symm.trans ((congrArg w343542 e).trans w261683)) c (Pi.single j 1)
  rw [fx] at q
  obtain ⟨v, w573381⟩ : ∃ v, w825663 D.L ℝ *ᵥ v = Pi.single i 1 :=
    ⟨(w825663 D.L ℝ)⁻¹ *ᵥ Pi.single i 1, by rw [mulVec_mulVec, mul_nonsing_inv _ (w084195 D.mem).isUnit, one_mulVec]⟩
  have k := (v783589.w617739 _ ((w975141 b).w774495 40)).1 (fun s => ∀ u : w295602 D.n ℝ, u ⬝ᵥ D.w569409 c *ᵥ u = D.w569409 c j j → |u i| ≤ s) (w402775 (w975141 b) 40)
    ((eventually_ge_atTop (D.w569409 c j j * (v ⬝ᵥ w814766 D.L c *ᵥ v) + 1)).mono fun s l u e => by
      have := Z.w767639.w542366 (connectedComponentIn_subset _ _ w774495.1.1) u v
      rw [w573381, dotProduct_single_one, show u ⬝ᵥ w814766 D.L c *ᵥ u = _ from e, ← sq_abs] at this
      nlinarith [sq_nonneg (|u i| - 1), abs_nonneg (u i)]).frequently _ le_rfl _ (q.trans (by rw [mulVec_single_one, single_one_dotProduct]; rfl))
  rw [mulVec_single_one] at k
  replace k : |((δ i j : ℚ) : ℝ)| ≤ ((w975141 b).v836415 41 : ℕ) := k.trans_eq (congrArg _ ((w975141 b).v639272 40).symm)
  replace k : |δ i j| ≤ ((w975141 b).v836415 41 : ℕ) := by exact_mod_cast k
  have n := Rat.coe_int_num_of_den_eq_one (w807418 i j).1
  have l : (w975141 b).v836415 42 ≤ w733626 F R := w349825 G (j := 42) (n := 99) (by decide) R
  refine Z.w767639.w327260 (u := r) (v := (r * δ i j).num) (Nat.cast_pos.2 w575353) (Nat.cast_le.2 ((o097893 (w975141 b) r 42).trans l))
    (le_trans ?_ (Nat.cast_le.2 ((o097893 (w975141 b) (r * (w975141 b).v836415 41) 42).trans l))) (by rw [n, Int.cast_natCast])
  have : |((r * δ i j).num : ℚ)| ≤ r * ((w975141 b).v836415 41 : ℕ) := by rw [n, abs_mul, Nat.abs_cast]; gcongr
  exact_mod_cast this

end w399838.M.w778720
