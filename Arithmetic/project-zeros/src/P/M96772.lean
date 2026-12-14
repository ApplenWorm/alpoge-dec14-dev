module
public import P.M59936

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
namespace v074912
variable {T : ℕ}

def v791575 (T i : ℕ) : v188849 T := fun j => if j.1 = i then 1 else 0

lemma w792028 (i : ℕ) : v791575 T i + v791575 T i = 0 := by
  funext j
  exact CharTwo.add_self_eq_zero _

def w164256 (c : v188849 T → ℕ) : ℕ → v188849 T → ℕ
  | 0, g => c g
  | i + 1, g => w164256 c i g + w164256 c i (g + v791575 T i)

variable {c : v188849 T → ℕ} {m : ℕ}

lemma w468268 (h : ∀ g, c g ≤ m) : ∀ i g, w164256 c i g ≤ 2 ^ i * m
  | 0, g => by simpa [w164256] using h g
  | i + 1, g => by
    rw [w164256, pow_succ, mul_right_comm, mul_two]
    exact add_le_add (w468268 h i g) (w468268 h i _)

lemma w744155 : ∀ i, ∑ g, w164256 c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [w164256]
  | i + 1 => by
    simp only [w164256, sum_add_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (v791575 T i)) (fun x => w164256 c i (x + v791575 T i)) (w164256 c i)
      fun _ => rfl, w744155 i]
    ring

lemma w427704 : ∀ i j, j < i → ∀ g, w164256 c i (g + v791575 T j) = w164256 c i g
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, j, h, g => by
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | h
    · rw [w164256, w164256, add_assoc, w792028, add_zero, add_comm]
    · rw [w164256, w164256, w427704 i j h, add_right_comm, w427704 i j h]

lemma w543039 (h : ∀ j < T, ∀ g, c (g + v791575 T j) = c g) (g) : c g = c 0 := by
  have hu (i : Fin T) : Pi.single i 1 = v791575 T i := by
    funext j
    simp [v791575, Pi.single_apply, Fin.ext_iff, eq_comm]
  have := @w737929 Val.v509967 T (fun g => v777704 (c g = c 0)) (fun g i => by
    simp only [hu, h i i.2]) g
  simpa [v777704] using this

lemma w172320 (g) : w164256 c T g = ∑ g, c g := by
  have hc := w543039 (c := w164256 c T) (fun j hj g => w427704 T j hj g)
  have := w744155 (c := c) T
  simp only [hc, sum_const, card_univ, smul_eq_mul] at this
  rw [hc]
  simpa [v188849] using this

lemma w395093 (r : v188849 T → Fin (T + 1) → ℕ) : (∀ g i, r g i = w164256 c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + v791575 T i) i.castSucc := by
  refine ⟨fun h g => ⟨by simp [h, w164256], fun i => by simp [h, w164256]⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => simpa [w164256] using (h g).1
  | succ i ih => rw [(h g).2 i, ih, ih]; simp [w164256]

variable [Val] {ι J : Type} [Fintype J]

lemma w922114 {a : (ι → F) → J → F} (ha : ∀ j, w843220 (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (w513829 : card J ≤ 2 ^ T) : w851932 (100 * (card J + (T + 1) ^ 2)) fun x : v188849 T → ι → F =>
      v777704 (∑ g, wt (a (x g)) ≤ σ) := by
  set w := 2 * T + 1 with hw
  let B := Fin (T + 1) × Fin w
  let R (y : v188849 T × (ι ⊕ B) → F) (h : v188849 T) (i : Fin (T + 1)) : Fin w → F := fun k => y (h, .inr (i, k))
  have : Nonempty (v188849 T × (ι ⊕ B)) := ⟨(0, .inr (0, 0))⟩
  have hR (h i) : ∀ k, w843220 fun y : v188849 T × (ι ⊕ B) → F => R y h i k := fun k => ⟨(h, .inr (i, k)), id, fun _ => rfl⟩
  have hK (v : F) : w843220 fun _ : v188849 T × (ι ⊕ B) → F => v := ⟨(0, .inr (0, 0)), fun _ => v, fun _ => rfl⟩
  have ha' (j) : w843220 fun y : v188849 T × (ι ⊕ B) → F => a (fun i => y (0, .inl i)) j := by
    obtain ⟨i, φ, e⟩ := ha j
    exact ⟨(0, .inl i), φ, fun y => e _⟩
  have h1 := v655071 (a := fun y : v188849 T × (ι ⊕ B) → F => a (fun i => y (0, .inl i))) ha' (hR 0 0)
  have h2 := w624417 (p := fun (i : Fin T) (y : v188849 T × (ι ⊕ B) → F) =>
      w733006 (R y 0 i.succ) = w733006 (R y 0 i.castSucc) + w733006 (R y (v791575 T i) i.castSucc) + (0 : F).val)
    fun i => w195602 w (hR 0 i.castSucc) (hR (v791575 T i) i.castSucc) (hR 0 i.succ) (hK 0)
  have h3 := w285766.w452360 w (a := fun y => R y 0 (Fin.last T)) (b := fun _ => w687516 w σ)
    (hR 0 (Fin.last T)) (fun i => hK (w687516 w σ i)) (hK 1) (hK 1)
  have hS := w256543 (B := B) (w599661 (T := T) (w782360 h1 (w782360 h2 h3)))
  refine w322627 hS ?_ fun x => ?_
  · simp only [B, Fintype.card_prod, Fintype.card_fin, w]
    nlinarith
  · simp only [w781523, R, Sum.elim_inr, Sum.elim_inl, add_zero, ZMod.val_zero, true_iff, and_true,
      w042790 hσ]
    set c : v188849 T → ℕ := fun g => wt (a (x g)) with hc
    have hf (i : Fin (T + 1)) (g) : w164256 c i g < 2 ^ w := by
      refine (w468268 (m := card J) (fun g => w569586 _) i g).trans_lt ?_
      calc 2 ^ (i : ℕ) * card J ≤ 2 ^ T * 2 ^ T :=
            Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 i.2)) w513829
        _ < 2 ^ w := by rw [← pow_add, hw]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
    symm
    refine w285766.w963056 (fun g (p : B) => w687516 w (w164256 c p.1 g) p.2) fun b => ⟨fun H => ?_, ?_⟩
    · have hr := (w395093 (c := c) fun g i => w733006 fun k => b g (i, k)).2
        fun g => ⟨(H g).1, fun i => (H g).2.1 i⟩
      refine ⟨funext fun g => funext fun p => congrFun (w348184 (hr g p.1)) p.2, ?_⟩
      have := (H 0).2.2
      rw [hr, Fin.val_last, w172320] at this
      exact le_iff_lt_or_eq.2 this
    · rintro ⟨rfl, hs⟩ g
      have hr (g) (i : Fin (T + 1)) : w733006 (w687516 w (w164256 c i g)) = w164256 c i g := w042790 (hf i g)
      have e := (w395093 _).1 hr g
      have hl : w733006 (w687516 w (w164256 c T g)) ≤ σ := (hr g (Fin.last T)).trans_le (by rw [Fin.val_last, w172320]; exact hs)
      exact ⟨e.1, e.2, Nat.lt_or_eq_of_le hl⟩

lemma w319290 {a : (ι → F) → J → F} (ha : ∀ j, w843220 (a · j)) (σ : ℕ) (w513829 : card J ≤ 2 ^ T) :
    w851932 (100 * (card J + (T + 1) ^ 2)) fun x : v188849 T → ι → F => v777704 (∑ g, wt (a (x g)) ≤ σ) := by
  by_cases hσ : σ < 2 ^ (2 * T + 1)
  · exact w922114 ha hσ w513829
  refine w322627 (w599661 (T := T) (w051011 (ι := v188849 T × ι) (s := 100 * (card J + (T + 1) ^ 2))))
    le_rfl fun x => ?_
  rw [prod_const_one, w147641]
  calc ∑ g, wt (a (x g)) ≤ ∑ _g : v188849 T, card J := sum_le_sum fun g _ => w569586 _
    _ = 2 ^ T * card J := by simp [v188849]
    _ ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul_left _ w513829
    _ ≤ σ := by rw [← pow_add]; exact (Nat.pow_le_pow_right two_pos (by omega)).trans (not_lt.1 hσ)

end v074912
end
end w357961.v810778
