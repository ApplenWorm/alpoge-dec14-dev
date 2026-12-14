module

public import P.M19127
public import P.M13905
public import P.M47497

@[expose] public section

noncomputable section
namespace w883580
open w357961

section Frame
variable {K : Type} [Field K] {M : w322504.{0} K}

def w828010 (z : M.F) (c : ℤ) (e : ℕ) : M.Sub (Fin e) :=
  w904492.w264436 fun i : Fin e => z.step ((c : ℝ) - (i : ℝ))

theorem w982983 {z : M.F} {c : ℤ} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (w828010 z c e).1 ↔ ∀ j : Fin e, (fun _ : Unit => x j) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 :=
  w904492.w380618 _ _

theorem w684675 (α β : K) {e : ℕ} (x : Fin e → M.W) (i : Fin (e + 1)) :
    v089970 M.W (w904492.w271316 α β e) x i =
      (if h : 0 < (i : ℕ) then α • x ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (if h : (i : ℕ) < e then β • x ⟨i, h⟩ else 0) := by
  rw [w830422]
  simp only [w904492.w271316, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨i, h⟩]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro h'
        apply hb
        ext
        simp
        omega
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      intro j _
      rw [if_neg]
      omega

end Frame

section w057328
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w666930 {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u + w) ∈ S.1 :=
  S.1.add_mem hu hw

theorem w986520 {S : M.Sub Unit} (c : K) {u : M.W} (hu : (fun _ : Unit => u) ∈ S.1) :
    (fun _ : Unit => c • u) ∈ S.1 :=
  S.1.smul_mem c hu

theorem w689434 {S : M.Sub Unit} {u w : M.W} (hu : (fun _ : Unit => u) ∈ S.1)
    (hw : (fun _ : Unit => w) ∈ S.1) : (fun _ : Unit => u - w) ∈ S.1 :=
  S.1.sub_mem hu hw

theorem w344917 (S : M.Sub Unit) : (fun _ : Unit => (0 : M.W)) ∈ S.1 :=
  S.1.zero_mem

theorem w998072 (z : M.F) {a b : ℝ} (h : a ≤ b) {u : M.W} (hu : (fun _ : Unit => u) ∈ (z.step b).1) :
    (fun _ : Unit => u) ∈ (z.step a).1 :=
  v747052.Sub.v186788.1 (z.anti h) hu

theorem w938138 (z : M.F) (c : ℤ) (e : ℕ) (α β : K) :
    w828010 z c e ≤ v747052.Sub.v663963 (w904492.w271316 α β e) (w828010 z c (e + 1)) := by
  rw [v747052.Sub.v186788]
  intro x hx
  rw [w982983] at hx
  rw [v747052.Sub.v205885, w982983]
  intro i
  rw [w684675]
  apply w666930
  · split_ifs with h
    · apply w986520
      refine w998072 z ?_ (hx ⟨(i : ℕ) - 1, by omega⟩)
      simp only [Fin.val_mk]
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    · exact w344917 _
  · split_ifs with h
    · exact w986520 β (hx ⟨i, h⟩)
    · exact w344917 _

theorem w099113 (z : M.F) (c : ℤ) (e : ℕ) :
    v747052.Sub.v663963 (w904492.w271316 (1 : K) 0 e) (w828010 z (c + 1) (e + 1)) = w828010 z c e := by
  apply le_antisymm
  · rw [v747052.Sub.v186788]
    intro x hx
    rw [v747052.Sub.v205885, w982983] at hx
    rw [w982983]
    intro j
    have w573381 : v089970 M.W (w904492.w271316 (1 : K) 0 e) x ⟨(j : ℕ) + 1, by omega⟩ = x j := by
      rw [w684675, dif_pos (by simp)]
      simp
    have h1 := hx ⟨(j : ℕ) + 1, by omega⟩
    rw [w573381] at h1
    convert h1 using 3
    simp only [Fin.val_mk]
    push_cast
    ring
  · rw [v747052.Sub.v186788]
    intro x hx
    rw [w982983] at hx
    rw [v747052.Sub.v205885, w982983]
    intro i
    rw [w684675]
    apply w666930
    · split_ifs with h
      · apply w986520
        have h2 := hx ⟨(i : ℕ) - 1, by omega⟩
        convert h2 using 3
        simp only [Fin.val_mk]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · exact w344917 _
    · split_ifs with h
      · rw [zero_smul]; exact w344917 _
      · exact w344917 _

end w057328

section w932892
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w832254 (z : M.F) (c : ℤ) (e : ℕ) (α : K) {β : K} (hβ : β ≠ 0) :
    v747052.Sub.v663963 (w904492.w271316 α β e) (w828010 z c (e + 1)) = w828010 z c e := by
  refine le_antisymm ?_ (w938138 z c e α β)
  rw [v747052.Sub.v186788]
  intro x hx
  rw [v747052.Sub.v205885, w982983] at hx
  rw [w982983]
  have key : ∀ (j : ℕ) (hj : j < e), (fun _ : Unit => x ⟨j, hj⟩) ∈ (z.step ((c : ℝ) - (j : ℝ))).1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := hx ⟨0, by omega⟩
      rw [w684675, dif_neg (by simp), dif_pos (by simpa using hj), zero_add] at h1
      have h2 := w986520 β⁻¹ h1
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h2
      simpa using h2
    | succ j ih =>
      intro hj
      have h1 := hx ⟨j + 1, by omega⟩
      rw [w684675, dif_pos (by simp), dif_pos (by simpa using hj)] at h1
      have w405475 : (fun _ : Unit => α • x ⟨j, by omega⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        apply w986520
        refine w998072 z ?_ (ih (by omega))
        simp only [Fin.val_mk]
        push_cast
        linarith
      have h3 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) ∈
          (z.step ((c : ℝ) - (((⟨j + 1, by omega⟩ : Fin (e + 1)) : ℕ) : ℝ))).1 := by
        have h4 := w689434 h1 w405475
        have w033666 : (fun _ : Unit => β • x ⟨j + 1, hj⟩) =
            (fun _ : Unit => α • x ⟨j, by omega⟩ + β • x ⟨j + 1, hj⟩ - α • x ⟨j, by omega⟩) := by
          funext
          abel
        rw [w033666]
        exact h4
      have h5 := w986520 β⁻¹ h3
      simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul] at h5
      simpa using h5
  intro j
  exact key j j.2

end w932892

section Transport
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w930772 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (α β : K) (e : ℕ)
    (D : M.Sub (Fin (e + 1))) :
    v747052.Sub.v663963 (w904492.w271316 α β e) (v747052.Sub.map (w904492.w741098 g (e + 1)) D) =
      v747052.Sub.map (w904492.w741098 g e)
        (v747052.Sub.v663963 (w904492.w271316 (α * g⁻¹ 0 0 + β * g⁻¹ 1 0) (α * g⁻¹ 0 1 + β * g⁻¹ 1 1) e) D) := by
  rw [w904492.w942256.w098162 hg, w904492.w942256.w098162 hg, v747052.Sub.v915491,
    v747052.Sub.v915491, w904492.w151658.w972376]

end Transport

end w883580
