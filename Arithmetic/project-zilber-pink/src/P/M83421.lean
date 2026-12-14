module

public import P.M32817
public import P.M50951

@[expose] public section

noncomputable section
namespace w357961.w560388.w779380.w611122
open w322504 v747052

variable {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} (G : w420888 M ι)

theorem w612514 : G.v780494 ∅ = 0 := by
  simp [w420888.v780494]

theorem w099272 {s : Set ι} {i : ι} (h : i ∈ s) : G.v780494 s * G.π i = G.π i := by
  rw [← G.w861796 i, G.w051792, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem w702828 {s : Set ι} {i : ι} (h : i ∉ s) : G.v780494 s * G.π i = 0 := by
  rw [← G.w861796 i, G.w051792, Set.inter_singleton_eq_empty.2 h, w612514]

theorem w594886 {f g : M.tov747052.w775052} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.v780494 s = g * G.v780494 s := by
  simp only [w420888.v780494, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem w947037 {f : M.tov747052.w775052} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  have := w594886 G (g := 0) (s := Set.univ) fun i _ => by rw [h, zero_mul]
  rwa [G.w482045, mul_one, mul_one] at this

section shift
variable {f : M.tov747052.w775052} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem w235241 (hs : ∀ i ∈ s, φ i ∈ s') : G.v780494 s' * f * G.v780494 s = f * G.v780494 s := by
  exact w594886 G fun i hi => by rw [mul_assoc, h, ← mul_assoc, w099272 G (hs i hi)]

theorem w000487 (hs : ∀ i ∈ s, φ i ∉ s') : G.v780494 s' * f * G.v780494 s = 0 := by
  refine (w594886 G (g := 0) fun i hi => ?_).trans (zero_mul _)
  rw [mul_assoc, h, ← mul_assoc, w702828 G (hs i hi), zero_mul, zero_mul]

theorem w766450 (hs : ∀ i ∈ s, φ i ∈ s') : (G.v121055 s).v945542 f ≤ G.v121055 s' := by
  refine (G.w651474 (fun i => by rw [← h, mul_assoc, G.idem]) s).trans
    (G.w020777 ?_)
  rintro _ ⟨i, hi, rfl⟩ _
  exact hs i hi

end shift

def v687374 (A B : M.Sub Unit) : Submodule K M.tov747052.w775052 where
  carrier := {f | A.v945542 f ≤ B}
  add_mem' {f g} hf hg := (Sub.w588601 f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.w661116 A).trans_le bot_le
  smul_mem' c f hf := (Sub.w245241 c f A).trans hf

def w174628 (e' e : M.tov747052.w775052) : Submodule K M.tov747052.w775052 where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem w398187 {e' e f : M.tov747052.w775052} : f ∈ w174628 e' e ↔ e' * f * e = 0 := by
  exact Iff.rfl

end w357961.w560388.w779380.w611122
