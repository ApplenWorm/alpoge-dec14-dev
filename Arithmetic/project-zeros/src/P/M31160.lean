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
  simp only [w264436, ← Finset.inf_univ_eq_iInf, v747052.Hom.w801567]
  exact Finset.inf_congr rfl fun j _ => φ.w884161 _ _

private theorem w962411 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  simp only [← Finset.sup_univ_eq_iSup, v747052.Hom.w710231]

theorem w443395 (hg : g.det ≠ 0) (𝔟 : w657597 M) (c : v174840 M)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (c' : v174840 N)
    (hz : c'.z = w322504.w842033 φ hφ c.z) (hz' : c'.z' = w322504.w842033 φ hφ c.z') :
    (𝔟.hom φ).w467236 g c' = φ.app Unit (𝔟.w467236 g c) := by
  have hR : w327685 (w322504.w842033 φ hφ c.z) c.R :=
    ⟨fun a => by simp only [w322504.w829031, c.int.1 a], by simp [c.int.2.1], by simp [c.int.2.2]⟩
  rw [w727116 hg _ (c := ⟨_, _, c.R, w322504.w253856 φ hφ c.w224517, hR⟩) hz hz', w657597.w467236,
      w657597.w467236, w962411]
  refine iSup_congr fun j => ?_
  simp only [w657597.v382616, φ.w102243, φ.w107827, φ.w169061, w910517, w657597.w531692 _ φ hφ,
      w322504.w829031]
end Hom

private theorem w776258 {z : M.F} {R : ℕ} (hz : w327685 z R) {q : ℕ} (hq : 0 < q) {k : ℤ} (a : ℤ)
    (h₁ : q * (a - 1) < k := by (try split_ifs) <;> push_cast <;> linarith)
    (h₂ : k ≤ q * a := by (try split_ifs) <;> push_cast <;> linarith) :
    v512875 ((q : ℝ≥0) • z) k = v512875 z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : ⌈(k : ℝ) / q⌉ = a := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hq', div_le_iff₀ hq']
    norm_cast
    constructor <;> linarith
  rw [v512875, v512875, w560912.w927538 (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1 (_ / _), ha]

private theorem w014132 {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : v089970 M.W (v918387 K q r e) x j = x k := by
  rw [w830422, Finset.sum_eq_single k (fun i _ hi => by
    simp [v918387, show (i : ℕ) ≠ q * j + r from fun e => hi (Fin.ext (e.trans h.symm))]) (by simp)]
  simp [v918387, h]

private theorem w608696 (hg : g.det ≠ 0) (𝔟 : w657597 M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (w889322.pull q (𝔟.w324956 g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.w324956 g (2 * R + 1)).1 := by
  have hy := (iInf_le _ ⟨0, hq⟩ : w889322.pull q (𝔟.w324956 g) _ ≤ _) hx
  have hn : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    ring_nf
    omega
  rw [← w657597.w147143 𝔟 hg hn]
  refine ⟨_, hy, funext fun i => ?_⟩
  rw [w581434 hn]
  exact w014132 x _ (f i) (by simp [hf])

theorem w586146 (𝔟 : w657597 M) (c : v174840 M) (Λ : w143928 K) (s : OnePoint K) :
    (𝔟.pull Λ).w467236 (w004295 s) (c.smul Λ.q) = 𝔟.w467236 (w004295 (Λ.up 1 s)) c := by
  have hg : ∀ t : OnePoint K, (w004295 t).det ≠ 0 := fun t => by simp [w554659]
  have hq := Λ.q_pos
  refine w322504.w481802 ?_ (by rw [w304464 (hg _), w304464 (hg _), (𝔟.w101167 Λ).1])
  rw [w307210, w307210]
  refine iSup_le fun j => Sub.w876561 fun w hw => ?_
  obtain ⟨x, hx, hxi, hxj⟩ := w549712.1 hw.1
  have hs : w ∈ (v512875 ((Λ.q : ℝ≥0) • c.z') _).v602622 := hw.2
  have h1 := Sub.w319274 (w460749 _ _ _ j) hw.1
  dsimp only [v174840.smul] at hxj hs h1
  rw [w657597.w144339] at hx
  obtain ⟨j', r, hr, hj⟩ : ∃ j' r, r < Λ.q ∧ (j : ℕ) = Λ.q * j' + r :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  ·
    have hj' : j' < 2 * c.R + 1 := by
      have := j.2
      simp only [v174840.smul, hj] at this
      nlinarith
    have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * (i : ℕ) < 2 * (Λ.q * c.R) + 1 := fun i => by
      nlinarith [i.2]
    have hy := w608696 (hg _) 𝔟 hq hx (fun i => ⟨_, hf i⟩) fun _ => rfl
    have w610183 : (⟨Λ.q * j', hf ⟨j', hj'⟩⟩ : Fin (2 * (Λ.q * c.R) + 1)) = j := Fin.ext (by simp [hj])
    apply Sub.w319274 (le_iSup _ (⟨j', hj'⟩ : Fin (2 * c.R + 1)))
    refine Sub.w362631.2 ⟨w549712.2 ⟨_, hy, fun i => ?_, ?_⟩, ?_⟩
    · have key : (⟨_, hf i⟩ : Fin (2 * (c.smul Λ.q).R + 1)) < j ↔ i < ⟨j', hj'⟩ := by
        simp [Fin.lt_def, hj, hq]
      have := hxi ⟨_, hf i⟩
      simp only [key] at this
      dsimp only [v174840.smul] at this
      rwa [w776258 c.int hq (c.R - i + if i < ⟨j', hj'⟩ then 1 else 0)] at this
    · dsimp only
      rw [w610183]
      rwa [w776258 c.int hq (c.R - j' + 1)] at hxj
    · rwa [w776258 c.w318804 hq (-(c.R - j'))] at hs
  ·
    rw [w776258 c.int hq (c.R - j' - 1 + 1)] at h1
    rw [w776258 c.w318804 hq (-(c.R - j' - 1))] at hs
    exact w136893 h1 hs ▸ zero_mem _

end w904492.w122954
end w357961
