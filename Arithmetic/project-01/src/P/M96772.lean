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

lemma w792028 (i : ℕ) : v791575 T i + v791575 T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _

def w164256 (c : v188849 T → ℕ) : ℕ → v188849 T → ℕ
  | 0, g => c g
  | i + 1, g => w164256 c i g + w164256 c i (g + v791575 T i)

variable {c : v188849 T → ℕ} {m : ℕ}

lemma w468268 (h : ∀ g, c g ≤ m) : ∀ i g, w164256 c i g ≤ 2 ^ i * m
  | 0, g => by simpa [w164256] using h g
  | i + 1, g => by
    have h1 := w468268 h i g
    have h2 := w468268 h i (g + v791575 T i)
    rw [w164256, pow_succ, mul_right_comm]; omega

lemma w744155 : ∀ i, ∑ g, w164256 c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [w164256]
  | i + 1 => by
    have : ∑ g, w164256 c i (g + v791575 T i) = ∑ g, w164256 c i g :=
      Equiv.sum_comp (Equiv.addRight (v791575 T i)) (w164256 c i)
    simp only [w164256, sum_add_distrib, this, w744155 i]; ring

lemma w427704 : ∀ i j, j < i → ∀ g, w164256 c i (g + v791575 T j) = w164256 c i g
  | i + 1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [w164256, w164256, add_assoc, w792028, add_zero, add_comm]
    · rw [w164256, w164256, add_right_comm, w427704 i j l, w427704 i j l]

lemma w543039 (h : ∀ j < T, ∀ g, c (g + v791575 T j) = c g) (g) : c g = c 0 := by
  have : ∀ S : Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (Pi.single a 1 : v188849 T) = v791575 T a := funext fun j => by simp [v791575, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ

lemma w172320 (g) : w164256 c T g = ∑ g, c g := by
  have k := w543039 (w427704 (c := c) T)
  have := w744155 (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma w395093 (r : v188849 T → Fin (T + 1) → ℕ) : (∀ g i, r g i = w164256 c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + v791575 T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl

variable [Val] {ι J : Type} [Fintype J]

lemma w922114 {a : (ι → F) → J → F} (ha : ∀ j, w843220 (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (w513829 : card J ≤ 2 ^ T) : w851932 (100 * (card J + (T + 1) ^ 2)) fun x : v188849 T → ι → F =>
      v777704 (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T + 1) × Fin (2 * T + 1)
  have v : ∀ g i k, w843220 fun x : v188849 T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => w843220.v910903 _
  have : Nonempty (v188849 T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine w322627 (w256543 (w599661 (w782360 (w782360 (v655071 (fun j => (ha j).w876644 fun i => (0, .inl i)) (v 0 0))
    (w624417 fun i : Fin T => w195602 _ (v 0 i.castSucc) (v (v791575 T i) i.castSucc) (v 0 i.succ) (w843220.const 0)))
    (w285766.w452360 _ (v 0 (.last T)) (fun k => w843220.const (w687516 (2 * T + 1) σ k)) (w843220.const 1) (w843220.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T ^ 2)]) fun x => ?_
  have hlt : ∀ (i : Fin (T + 1)) g, w164256 (fun g => wt (a (x g))) i g < 2 ^ (2 * T + 1) := fun i g =>
    calc _ ≤ 2 ^ i.1 * 2 ^ T := w468268 (fun g => (w569586 _).trans w513829) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [w781523, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, w042790 hσ,
    ← le_iff_lt_or_eq]
  refine (w285766.w963056 (fun g p => w687516 _ (w164256 (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← w395093 (c := fun g => wt (a (x g))) fun g i => w733006 fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (w348184 (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact w042790 (hlt i g)
  · rintro rfl
    simp only [w042790 (hlt _ _)]
    simp only [Fin.val_last, w172320, forall_const]

lemma w319290 {a : (ι → F) → J → F} (ha : ∀ j, w843220 (a · j)) (σ : ℕ) (w513829 : card J ≤ 2 ^ T) :
    w851932 (100 * (card J + (T + 1) ^ 2)) fun x : v188849 T → ι → F => v777704 (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2 ^ (2 * T + 1)) with h | h
  · exact w922114 ha h w513829
  refine w322627 (v708981.loc w051011) le_rfl fun x => ?_
  rw [prod_const_one, w147641]
  calc _ ≤ #univ * 2 ^ T := sum_le_card_nsmul _ _ _ fun g _ => (w569586 _).trans w513829
    _ ≤ 2 ^ (2 * T + 1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h

end v074912
end
end w357961.v810778
