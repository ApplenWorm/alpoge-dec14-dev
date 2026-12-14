module
public import P.M05017
public import P.M00266
public import P.M73159
public import P.M02695
public import P.M50779

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

section Stable
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : v556251}
  {ω : Module.Basis D ℤ O} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem w853742 {A B : T.Sub (κ × D)} (hA : w937777 T ω A) (hB : w937777 T ω B) :
    w937777 T ω (A ⊓ B) := fun a =>
  le_inf ((v747052.Sub.v146988 _ inf_le_left).trans (hA a)) ((v747052.Sub.v146988 _ inf_le_right).trans (hB a))

theorem w177148 {A B : T.Sub (κ × D)} (hA : w937777 T ω A) (hB : w937777 T ω B) :
    w937777 T ω (A ⊔ B) := fun a => by
  have e : w711097 T ω a (A ⊔ B) = w711097 T ω a A ⊔ w711097 T ω a B := v747052.Sub.v732127 _ _ _
  rw [e]
  exact sup_le_sup (hA a) (hB a)

theorem w118337 [DecidableEq D] (t : Matrix κ' κ O) {A : T.Sub (κ × D)} (hA : w937777 T ω A) :
    w937777 T ω (w796711 T ω t A) := fun a => by
  have hc : (a • (1 : Matrix κ' κ' O)) * t = t * (a • (1 : Matrix κ κ O)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  unfold w711097 w796711
  rw [v747052.Sub.v708928, ← w919850, hc, w919850, ← v747052.Sub.v708928]
  exact v747052.Sub.v146988 _ (hA a)

end Stable

theorem w242189 {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    (T.o.pow ι).map t ≤ T.o.pow κ := by
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [v747052.Sub.v998217] at hx ⊢
  intro k
  convert Submodule.sum_mem T.o.1 (fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem T.o.1 (t k i) (hx i)) using 1
  funext
  simp [w830422, Finset.sum_apply]

namespace w005550
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : v556251} {ω : Module.Basis D ℤ O}
  {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (w963359 : w005550 T ω P 𝔓 u f)

theorem w837463 (A : w963359.T'.Sub κ) : w937777 T ω (w963359.J κ A) := (w963359.w471810 _).1 ⟨A, rfl⟩

theorem w267793 {S : T.Sub (κ × D)} (hS : w937777 T ω S) : w963359.J κ (w963359.w958161 S) = S := by
  obtain ⟨A, hA⟩ := (w963359.w471810 S).2 hS
  have h : ∃ A, w963359.J κ A = S := ⟨A, hA⟩
  unfold w958161
  rw [dif_pos h]
  exact h.choose_spec

theorem w315386 (A B : w963359.T'.Sub κ) : w963359.J κ (A ⊓ B) = w963359.J κ A ⊓ w963359.J κ B := by
  have hC := w963359.w267793 (w853742 (w963359.w837463 A) (w963359.w837463 B))
  have key : A ⊓ B = w963359.w958161 (w963359.J κ A ⊓ w963359.J κ B) := by
    apply le_antisymm
    · apply (w963359.J κ).le_iff_le.1
      rw [hC]
      exact le_inf ((w963359.J κ).monotone inf_le_left) ((w963359.J κ).monotone inf_le_right)
    · apply le_inf
      · apply (w963359.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_left
      · apply (w963359.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_right
  rw [key, hC]

theorem w212504 (A B : w963359.T'.Sub κ) : w963359.J κ (A ⊔ B) = w963359.J κ A ⊔ w963359.J κ B := by
  have hC := w963359.w267793 (w177148 (w963359.w837463 A) (w963359.w837463 B))
  have key : A ⊔ B = w963359.w958161 (w963359.J κ A ⊔ w963359.J κ B) := by
    apply le_antisymm
    · apply sup_le
      · apply (w963359.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_left
      · apply (w963359.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_right
    · apply (w963359.J κ).le_iff_le.1
      rw [hC]
      exact sup_le ((w963359.J κ).monotone le_sup_left) ((w963359.J κ).monotone le_sup_right)
  rw [key, hC]

end w005550

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w483140 (ℓ : Nat.Primes) : (h.A.pl ℓ).T.v001542 ℓ := fun S hS q hq => h.A.w282760 ℓ S hS q hq

theorem w199194 {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (a : L) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [toF, Matrix.one_apply, hij]

theorem w605169 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) (c : L) :
    S.map (c • (1 : Matrix κ κ L)) ≤ S := by
  rw [v747052.Sub.v186788, v747052.Sub.v279948, Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, w357961.w744018, w357961.v834731]
  exact S.1.smul_mem c hx

theorem v916809 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) {c : L} (hc : c ≠ 0) :
    S.map (c • (1 : Matrix κ κ L)) = S := by
  refine le_antisymm (h.w605169 S c) ?_
  calc S = (S.map (c⁻¹ • (1 : Matrix κ κ L))).map (c • (1 : Matrix κ κ L)) := by
        rw [v747052.Sub.v708928, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
          v747052.Sub.v117787]
    _ ≤ S.map (c • (1 : Matrix κ κ L)) := v747052.Sub.v146988 _ (h.w605169 S _)

theorem w638201 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    h.e κ' (S.map (toF t)) = (h.e κ S).map (w837720 ℚ (v675756 h.ω t)) := by
  rw [h.e_map, w671212 h.ω h.b h.b_eq]

theorem w030924 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ') :
    h.e κ (S.v663963 (toF t)) = (h.e κ' S).v663963 (w837720 ℚ (v675756 h.ω t)) := by
  rw [h.w578560, w671212 h.ω h.b h.b_eq]

theorem w590016 (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    w937777 (h.A.pl ℓ).T h.ω (h.A.w199037 ℓ (h.e κ S)) := fun a => by
  unfold w711097 w796711
  calc (h.A.w199037 ℓ (h.e κ S)).map (v675756 h.ω (a • (1 : Matrix κ κ (𝓞 L))))
      ≤ h.A.w199037 ℓ ((h.e κ S).map (w837720 ℚ (v675756 h.ω (a • (1 : Matrix κ κ (𝓞 L)))))) := h.A.w536965 ℓ _ _
    _ = h.A.w199037 ℓ (h.e κ (S.map (toF (a • (1 : Matrix κ κ (𝓞 L)))))) := by rw [h.w638201]
    _ ≤ h.A.w199037 ℓ (h.e κ S) := by
        apply (h.A.w199037 ℓ).monotone
        apply OrderHomClass.mono
        rw [w199194]
        exact h.w605169 S _

theorem w834785 (ℓ : Nat.Primes) {U U' : h.W.M.Sub Unit} (hU : U ∈ h.W.v160903) (hU' : U' ∈ h.W.v160903) :
    h.A.w199037 ℓ (h.e Unit U ⊔ h.e Unit U') = h.A.w199037 ℓ (h.e Unit U) ⊔ h.A.w199037 ℓ (h.e Unit U') := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  obtain ⟨x', a', hx', rfl⟩ := hU'
  rw [h.w645920 x a hx, h.w645920 x' a' hx', h.w196184, h.w196184, h.A.w359457, h.A.w359457]
  have hs : v747052.Sub.v361912 (fun _ : h.D => (h.A.F x).step a) ⊔ v747052.Sub.v361912 (fun _ : h.D => (h.A.F x').step a') =
      v747052.Sub.v361912 (fun _ : h.D => (h.A.F x).step a ⊔ (h.A.F x').step a') :=
    (v747052.Sub.w875400 (fun _ : h.D => (h.A.F x).step a) (fun _ : h.D => (h.A.F x').step a')).symm
  rw [hs, h.A.w359457, h.exact ℓ _ ⟨x, a, hx, rfl⟩ _ ⟨x', a', hx', rfl⟩]
  exact v747052.Sub.w875400 (fun _ : h.D => h.A.w199037 ℓ ((h.A.F x).step a)) (fun _ : h.D => h.A.w199037 ℓ ((h.A.F x').step a'))

end Ext

end w883580.Field
