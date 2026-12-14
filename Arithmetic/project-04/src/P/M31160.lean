module

public import P.M32707

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w122954
variable {K : Type} [Field K] {M : w322504.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)

private theorem w910517 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (w264436 A) = w264436 (M := N) fun j => φ.app Unit (A j) := by
  rw [w264436, w264436, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact (φ.w801567 _ _).trans (congrArg _ (funext fun _ => φ.w884161 _ _))

private theorem w962411 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.w710231 _ _

theorem w443395 (hg : g.det ≠ 0) (𝔟 : w657597 M) (c : v174840 M)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (c' : v174840 N)
    (hz : c'.z = w322504.w842033 φ hφ c.z) (hz' : c'.z' = w322504.w842033 φ hφ c.z') :
    (𝔟.hom φ).w467236 g c' = φ.app Unit (𝔟.w467236 g c) := by
  have step : ∀ a, c'.z.step a = φ.app Unit (c.z.step a) := fun a => by rw [hz]; rfl
  have w979995 : ∀ a, c'.z'.step a = φ.app Unit (c.z'.step a) := fun a => by rw [hz']; rfl
  have int : w327685 c'.z c.R :=
    ⟨c'.int.1, by rw [step, c.int.2.1, φ.w922136], by rw [step, c.int.2.2, φ.w696044]⟩
  rw [← w727116 hg _ (c := c') (c' := ⟨c'.z, c'.z', c.R, c'.w224517, int⟩) rfl rfl, w657597.w467236, w657597.w467236, w962411]
  simp only [w657597.v382616, step, w979995, φ.w102243, φ.w107827, φ.w169061, w910517, 𝔟.w531692 φ hφ]
end Hom

private theorem w657747 {z : M.F} {R : ℕ} (hz : w327685 z R) {q : ℕ} (hq : 0 < q) {k a : ℤ}
    (h : q * (a - 1) < k) : v512875 ((q : ℝ≥0) • z) k ≤ v512875 z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [v512875, w560912.w927538 (Nat.cast_ne_zero.2 hq.ne'), hz.1]
  refine w394216 z (Int.lt_add_one_iff.1 (sub_lt_iff_lt_add.1 (Int.lt_ceil.2 ?_)))
  rw [NNReal.coe_natCast, lt_div_iff₀ hq', mul_comm]
  exact_mod_cast h

private theorem w014132 {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : v089970 M.W (v918387 K q r e) x j = x k := by
  rw [w830422, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), v918387, ite_eq_left h, one_smul]
  rw [v918387, ite_eq_right fun e => hi (Fin.ext (e.trans h.symm)), zero_smul]

private theorem w608696 (hg : g.det ≠ 0) (𝔟 : w657597 M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (w889322.pull q (𝔟.w324956 g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.w324956 g (2 * R + 1)).1 := by
  have le : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact le_of_eq (by simp only [add_mul, Nat.sub_zero, Nat.add_right_comm _ 1 q, Nat.add_sub_cancel]; ring)
  rw [← 𝔟.w147143 hg le]
  refine ⟨_, iInf_le (fun r : Fin q => (𝔟.w324956 g _).v663963 (v918387 K q r (2 * (q * R) + 1))) ⟨0, hq⟩ hx, ?_⟩
  rw [w581434 le]
  exact funext fun i => w014132 x _ _ (hf i)

theorem w586146 (𝔟 : w657597 M) (c : v174840 M) (Λ : w143928 K) (s : OnePoint K) :
    (𝔟.pull Λ).w467236 (w004295 s) (c.smul Λ.q) = 𝔟.w467236 (w004295 (Λ.up 1 s)) c := by
  have hg : ∀ s : OnePoint K, (w004295 s).det ≠ 0 := fun s => by rw [w554659]; exact one_ne_zero
  refine w322504.w481802 ?_ (by rw [w304464 (hg _), w304464 (hg _), (𝔟.w101167 Λ).1])
  have hq : (0 : ℤ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hR : ((c.smul Λ.q).R : ℤ) = Λ.q * c.R := Nat.cast_mul _ _
  rw [w307210, w307210]
  refine iSup_le fun j' => w876561 fun w hw => ?_
  by_cases hj : Λ.q ∣ j'
  · have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * i < 2 * (Λ.q * c.R) + 1 := fun i => by
      have := Nat.mul_le_mul_left Λ.q (Nat.lt_succ_iff.1 i.2)
      linarith
    obtain ⟨j, hj⟩ := hj
    have w627974 : j < 2 * c.R + 1 := by
      have : Λ.q * j ≤ Λ.q * (2 * c.R) := by
        linarith [Nat.lt_succ_iff.1 (show (j' : ℕ) < 2 * (Λ.q * c.R) + 1 from j'.2)]
      exact Nat.lt_succ_iff.2 (Nat.le_of_mul_le_mul_left this Λ.q_pos)
    obtain rfl : j' = ⟨Λ.q * j, hf ⟨j, w627974⟩⟩ := Fin.ext hj
    obtain ⟨x, hx, hx', h⟩ := w549712.1 hw.1
    rw [𝔟.w144339] at hx
    refine w319274 (le_iSup (fun j : Fin (2 * c.R + 1) =>
      𝔟.v382616 (w004295 (Λ.up 1 s)) c.z c.R j ⊓ v512875 c.z' (-(c.R - j))) ⟨j, w627974⟩) (w362631.2 ⟨w549712.2
        ⟨_, w608696 (hg _) 𝔟 Λ.q_pos hx (fun i => ⟨_, hf i⟩) fun _ => rfl, fun i => ?_, ?_⟩, ?_⟩)
    · refine w319274 (w657747 c.int Λ.q_pos ?_) (hx' ⟨_, hf i⟩)
      simp only [hR, Fin.lt_def, Nat.mul_lt_mul_left Λ.q_pos, Nat.cast_mul]
      split_ifs <;> linarith
    · refine w319274 (w657747 c.int Λ.q_pos ?_) h
      simp only [hR, Nat.cast_mul]
      linarith
    · refine w319274 (w657747 c.w318804 Λ.q_pos ?_) hw.2
      simp only [hR, Nat.cast_mul]
      linarith
  · have h₀ : (Λ.q : ℤ) * (j' / Λ.q : ℕ) + (j' % Λ.q : ℕ) = j' := by exact_mod_cast Nat.div_add_mod j' Λ.q
    have h₁ : (0 : ℤ) < (j' % Λ.q : ℕ) := Nat.cast_pos.2 (Nat.emod_pos_of_not_dvd hj)
    have h₂ : ((j' % Λ.q : ℕ) : ℤ) < Λ.q := Nat.cast_lt.2 (Nat.mod_lt _ Λ.q_pos)
    rw [w136893 (c := c) (m := c.R - (j' / Λ.q : ℕ) - 1)
      (w319274 (w657747 c.int Λ.q_pos (by linarith)) (w319274 (w460749 _ _ _ j') hw.1))
      (w319274 (w657747 c.w318804 Λ.q_pos (by linarith)) hw.2)]
    exact Submodule.zero_mem _

end w904492.w122954
end w357961
