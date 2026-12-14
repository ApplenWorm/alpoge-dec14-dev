module

public import P.M18644
public import P.M80052
public import P.M05742
public import P.M04735
public import P.M51577
public import P.M00286
public import P.M24116
public import P.M90789
public import P.M50049
public import P.M19532
public import P.M30308
public import P.M44717
public import P.M89846
public import P.M65160

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w146217

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

open Classical in
theorem w617521 (S : w911996 D) (hW : w883580.w356041) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : w131897 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, w883580.w849085 n (b β)) (hc : ∀ β, w883580.w849085 n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ v383305 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K w682902 : 𝔅 → w228079 r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (w138854 : ∀ β i j μ, w682902 β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w687699 r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (w563615 : ν (OnePoint.some 1) = 1) (w678936 : ν (OnePoint.some 2) = 2)
    (w228033 : ν (OnePoint.some 3) = 3) (s : ℤ) (β : 𝔅) :
    w225675 (w085783 S n ((3 * a) • w682902 β) (fun ω => Z ω β) s) ^ 2 ≤ w530770 (v812354 p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => w381257 Finset.univ fun β => w085783 S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) (w085783 S n ((3 * a) • w682902 β) (fun ω => Z ω β) s) := by
  classical
  have w430520 : K = fun β => w631223 r (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => hK β i j μ
  have w160773 : w682902 = fun β => w604572 r a (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => w138854 β i j μ
  subst w430520 w160773
  obtain ⟨N, hN⟩ : ∃ N : Finset (OnePoint (ZMod p)), N = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} :=
    ⟨_, rfl⟩
  rw [← hN]
  have w040200 : ∀ β', w192414 n (a • w631223 r (b β') (c β')) := fun β' =>
    w920300.v493898.w141530.w827942 a (hb β') (hc β')
  have hσ : w192414 n ((3 * a) • w604572 r a (b β) (c β)) :=
    w920300.v493898.w141530.w763489 ha (hb β) (hc β) (hb01 β) fun j μ h => (hbs β j μ h).2
  have w097013 : w948984 p ((3 * a) • w604572 r a (b β) (c β)) :=
    w008961.w010839 r ha (hb β) (hb01 β) (fun j μ h => (hbs β j μ h).2) (hcb β)
  have w108399 : w369767 fun ω => Z ω β := w008961.w684230 w512847 β
  have hlift : ∀ v : OnePoint (ZMod p), ∃ w : v617641, w.v500975 p = v := by
    intro v
    induction v using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe k => exact ⟨some ((k.val : ℕ) : ℤ), by simp only [v617641.v500975, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  choose lift hlift using hlift
  obtain ⟨ℓ, w832117⟩ : ∃ ℓ : OnePoint (ZMod p) → v617641, ℓ = fun v => if v ∈ N then some (ν v) else lift v :=
    ⟨_, rfl⟩
  obtain ⟨y, w198322⟩ : ∃ y : OnePoint (ZMod p) → w228079 r,
      y = fun v => if v ∈ N then a • w631223 r (b β) (c β) else 0 := ⟨_, rfl⟩
  obtain ⟨u, w657862⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then
      w381257 (Finset.univ.erase β) (fun β' => w085783 S n (a • w631223 r (b β') (c β')) (fun ω => Z ω β') (ν v))
      else w381257 Finset.univ (fun β' => w085783 S n (a • w631223 r (b β') (c β')) (fun ω => Z ω β') (ν v)) :=
    ⟨_, rfl⟩
  have hℓ : ∀ v, (ℓ v).v500975 p = v := by
    intro v
    rw [w832117]
    dsimp only
    split_ifs with w573381
    · rw [hN] at w573381
      simp only [Finset.mem_insert, Finset.mem_singleton] at w573381
      rcases w573381 with rfl | rfl | rfl
      · rw [w563615]; simp [v617641.v500975]
      · rw [w678936]; simp [v617641.v500975]
      · rw [w228033]; simp [v617641.v500975]
    · exact hlift v
  have hy : ∀ v, w192414 n (y v) := by
    intro v
    rw [w198322]
    dsimp only
    split_ifs
    · exact w040200 β
    · exact w008961.w874514 n r
  have w726112 : ∀ v, w518834 p (y v) := by
    intro v
    rw [w198322]
    dsimp only
    split_ifs
    · exact w008961.w506635 r a (b β) (c β)
    · exact w008961.w778864 r
  have w328243 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ v383305 p, (∃ i' l', ((3 * a) • w604572 r a (b β) (c β)) i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    rw [w198322]
    dsimp only
    split_ifs
    · exact w008961.w320067 r a (hb01 β) (fun j μ h => (hbs β j μ h).2.1) i l μ
    · simp
  have hu : ∀ v, w406324 (u v) := by
    intro v
    rw [w657862]
    dsimp only
    split_ifs
    · exact w008961.w850385 S w512847 _ w040200 _ _
    · exact w008961.w850385 S w512847 _ w040200 _ _
  have key := w920300.w047857.w843151 S hW hn w108399 hσ w097013 N y (fun _ => (0 : w228079 r)) hy
    (fun _ => w008961.w874514 n r) (fun _ => w008961.w778864 r) w328243 ℓ lift hℓ hlift
    (fun v _ => w726112 v) u hu (some s)
  have w990265 : (fun v => w497057 S n (y v) (fun ω => Z ω β) (ℓ v) ⊞₂
      w497057 S n ((fun _ => (0 : w228079 r)) v) (fun ω => Z ω β) (lift v) ⊞₂ u v) =
      fun v => w381257 Finset.univ fun β' => w085783 S n (a • w631223 r (b β') (c β')) (fun ω => Z ω β') (ν v) := by
    funext v
    rw [w198322, w832117, w657862]
    dsimp only
    rw [w008961.w364066 S _ w108399, w360789]
    split_ifs with w573381
    · exact (w008961.w861424 S w512847 _ w040200 β (ν v)).symm
    · rw [w008961.w364066 S _ w108399, w305512]
  have w713276 : ∀ x z : ℕ, x < p → z < p → x ≠ z → ((x : ℕ) : ZMod p) ≠ (z : ZMod p) := by
    intro x z hx hz hxz h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] at h
    exact hxz h
  have h3 : N.card = 3 := by
    rw [hN]
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h
      have := w713276 1 2 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := w713276 1 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := w713276 2 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
  have hsum : ∑ v ∈ N, (w183652 p n (y v) ((3 * a) • w604572 r a (b β) (c β)) +
      w362081 p n (0 : w228079 r) ((3 * a) • w604572 r a (b β) (c β))) =
      3 * w183652 p n (a • w631223 r (b β) (c β)) ((3 * a) • w604572 r a (b β) (c β)) := by
    have hcg : ∀ v ∈ N, w183652 p n (y v) ((3 * a) • w604572 r a (b β) (c β)) +
        w362081 p n (0 : w228079 r) ((3 * a) • w604572 r a (b β) (c β)) =
        w183652 p n (a • w631223 r (b β) (c β)) ((3 * a) • w604572 r a (b β) (c β)) := by
      intro v w573381
      rw [w198322]
      dsimp only
      rw [if_pos w573381, w008961.w815863, add_zero]
    rw [Finset.sum_congr rfl hcg, Finset.sum_const, h3, nsmul_eq_mul]
    norm_num
  have hL : w225675 (w085783 S n ((3 * a) • w604572 r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 =
      ∑ v ∈ N, (w183652 p n (y v) ((3 * a) • w604572 r a (b β) (c β)) +
        w362081 p n (0 : w228079 r) ((3 * a) • w604572 r a (b β) (c β))) -
        w852782 p n ((3 * a) • w604572 r a (b β) (c β)) := by
    rw [hsum, w008961.w939028 ha (hb β) (hc β) (hb01 β) (hbs β)]
    rw [← w920300.w047857.w157749 S hσ hσ w108399 (some s)]
    show _ = w530770 (w085783 S n _ (fun ω => Z ω β) s) (w085783 S n _ (fun ω => Z ω β) s)
    unfold w530770
    rw [dist_self]
    ring
  calc _ = _ := hL
    _ ≤ _ := key
    _ = _ := by rw [w990265]; rfl

end w920300.v493898.w146217

