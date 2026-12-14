import P.M09808
import P.M50120
import P.M32220

noncomputable section

namespace w439130.w902588.Pair.w553072

open Module
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

def w861854 (hL : w325526) (P : w877358 k F) (n : ℤ) : Submodule k F where
  carrier := {f | P.v494659 n f}
  add_mem' ha hb := hL.w252861 k F P n _ _ ha hb
  zero_mem' := P.w919951 n
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    simpa using P.w058150 hL.w633397 (P.w133803 hL.w041664 c) hf

theorem w290149 (hL : w325526) (P : w877358 k F) (n : ℤ) (f : F) :
    f ∈ w861854 hL P n ↔ P.v494659 n f := Iff.rfl

theorem w564978 (hL : w325526) (P : w877358 k F) {n : ℤ} {a b : F} (ha0 : a ≠ 0)
    (ha : P.v121985 a = n) (hb : P.v494659 (n + 1) b) : a + b ≠ 0 ∧ P.v121985 (a + b) = n := by
  have hsum : P.v494659 n (a + b) :=
    hL.w252861 k F P n _ _ (Or.inr ha.ge) (P.w826404 (by omega) hb)
  have w713276 : a + b ≠ 0 := by
    intro h
    have hab : a = -b := eq_neg_of_add_eq_zero_left h
    rcases P.w621548 hL.w633397 hb with h1 | h1
    · exact ha0 (hab.trans h1)
    · rw [← hab] at h1
      omega
  refine ⟨w713276, ?_⟩
  rcases hsum with h | h
  · exact absurd h w713276
  by_contra hlt
  have h2 : P.v494659 (n + 1) (a + b) := Or.inr (by omega)
  have h3 : P.v494659 (n + 1) a := by simpa using P.w305260 hL.w633397 hL.w252861 h2 hb
  rcases h3 with h3 | h3
  · exact ha0 h3
  · omega

theorem w885909 (hL : w325526) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) (a : k) (i : ℤ) :
    P.v010477 z i (algebraMap k F a) = if i = 0 then a else 0 := by
  have hmem : i ∈ Finset.Ico (min i 0) (max i 0 + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine (hL.w368870 k F P z (algebraMap k F a) 0 (min i 0) (max i 0 + 1)
    (fun j => if j = 0 then a else 0) hz (P.w919951 0) (by omega) ?_).2 i hmem
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h0
    exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h0

theorem w515080 (hL : w325526) (Φ : Frame k F) (P : w877358 k F) {g : F} (hg : g ≠ 0)
    (hD : Φ.D g = 1) (h1 : 1 ≤ P.v121985 g) (hK : Φ.K P = 0) : P.v121985 g = 1 := by
  have : CharZero k := w030724.w734117 (k := k) (F := F)
  have hz := P.w768506 hL.w477299
  obtain ⟨hDz, w845572⟩ := Φ.w992032 hL.w041664 hL.w348956 hL.w302471 hL.w381394 P hz
  have w774830 : P.v121985 (Φ.D P.v901826) = 0 := by omega
  have hE := (hL.w078483 k F P P.v901826 (Φ.D.restrictScalars ℤ) 0 hz
    (by intro c; simp)).2 g (P.v121985 g - 1)
  simp only [Derivation.coe_restrictScalars, hD, w774830, Derivation.zero_apply, zero_add] at hE
  have w581741 : P.v121985 g - 1 + 1 - P.v121985 g = 0 := by ring
  rw [w581741, Finset.Icc_self, Finset.sum_singleton, ← map_one (algebraMap k F),
    w885909 hL P hz] at hE
  have hm : P.v121985 g - 1 - 0 + 1 = P.v121985 g := by ring
  rw [hm] at hE
  by_contra w713276
  have hne' : P.v121985 g - 1 ≠ 0 := by omega
  simp only [hne', ↓reduceIte] at hE
  have hc1 := (hL.w604795 k F P P.v901826 (Φ.D P.v901826) hz hDz).2
  rw [w774830] at hc1
  have w009678 := (hL.w604795 k F P P.v901826 g hz hg).2
  have hc3 : ((P.v121985 g : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hc1 hc3) w009678 hE.symm

theorem w278811 (hL : w325526) {U : Submodule k F} {E : v211053 k F} (hU : v810589 U E)
    (S : Finset (w877358 k F)) (V : Submodule k F) (hV : ¬ U ≤ V) :
    ∃ u ∈ U, u ∉ V ∧ ∀ P ∈ S, P.v121985 u = -E P := by
  have : IsAlgClosed k := w030724.w026728 (k := k) (F := F)
  let p : Option S → Submodule k U := fun o => match o with
    | none => V.comap U.subtype
    | some P => (w861854 hL P.1 (-E P.1 + 1)).comap U.subtype
  have hp : ∀ o, p o ≠ ⊤ := by
    intro o
    cases o with
    | none =>
      intro h
      apply hV
      intro u hu
      have hmem : (⟨u, hu⟩ : U) ∈ p none := h ▸ Submodule.mem_top
      simpa [p] using hmem
    | some P =>
      intro h
      obtain ⟨u, hu, hu0, w472461⟩ := hU.2 P.1
      have hmem : (⟨u, hu⟩ : U) ∈ p (some P) := h ▸ Submodule.mem_top
      simp only [p, Submodule.mem_comap, Submodule.subtype_apply, w290149] at hmem
      rcases hmem with h0 | h0
      · exact hu0 h0
      · omega
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x.1, x.2, fun h => hx none (by simpa [p] using h), fun P hP => ?_⟩
  have h1 := hx (some ⟨P, hP⟩)
  have h2 : P.v494659 (-E P) x.1 := (hL.w335429 k F E x.1).1 (hU.1 x.2) P
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, w290149, w877358.v494659,
    not_or, not_le] at h1
  rcases h2 with h2 | h2
  · exact absurd h2 h1.1
  · omega

end w439130.w902588.Pair.w553072
