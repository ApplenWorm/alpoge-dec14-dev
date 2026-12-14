import Mathlib
import P.M76958
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w399838.U.v129527
open w581521 w581521.w063846 w581521.L Matrix Module

section
variable {D E : w063846} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def w967122 {R : Type} (a : w295602 E.n R) (i : Fin j) : w295602 D.n R := fun k => a (e (i, k))

theorem w620501 {R : Type} (a : w295602 E.n R) : w399838.U.w283160 e (w967122 e a) = a := funext fun k => by simp [w399838.U.w283160, w967122]
theorem w288789 {R : Type} (p : Fin j → w295602 D.n R) : w967122 e (w399838.U.w283160 e p) = p :=
  funext fun i => funext fun k => by simp [w399838.U.w283160, w967122]

theorem w109882 (h : w399838.U.w353565 e) (R : Type) [CommRing R] (a b : w295602 E.n R) (i : Fin j) :
    w967122 e (ad E.L R a *ᵥ b) i = ad D.L R (w967122 e a i) *ᵥ w967122 e b i := by
  have := h.1 R (w967122 e a) (w967122 e b)
  rw [w620501, w620501] at this
  rw [this, w288789]

def w220827 (R : Type) [CommRing R] (i : Fin j) : w295602 E.n R →ₗ[R] w295602 D.n R := LinearMap.funLeft R R fun k => e (i, k)
theorem w892947 (R : Type) [CommRing R] (i : Fin j) (a : w295602 E.n R) : w220827 e R i a = w967122 e a i := rfl
end

section
variable {D : w063846}
def w756048 (U : w508236 D.n) : w508236 D.n where
  carrier := {x | ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U}
  add_mem' := fun {a b} ha hb u hu => by rw [w512220, add_mulVec]; exact U.add_mem (ha u hu) (hb u hu)
  zero_mem' := fun u _ => by rw [w611040, zero_mulVec]; exact U.zero_mem
  smul_mem' := fun c a ha u hu => by rw [w758509, smul_mulVec]; exact U.smul_mem c (ha u hu)

theorem w012273 (U : w508236 D.n) : D.Sub (w756048 U) := fun x hx x' hx' u hu => by
  show ad D.L ℚ (ad D.L ℚ x *ᵥ x') *ᵥ u ∈ U
  rw [eq_sub_of_add_eq (v511422 x x' u).symm]
  exact U.sub_mem (hx _ (hx' u hu)) (hx' _ (hx u hu))

theorem w613585 {U : w508236 D.n} {y₀ y : w295602 D.n ℝ} (hN : D.w496948 U y₀) (hy : y ∈ D.v460018 U y₀) :
    ∀ x ∈ U, ad D.L ℝ y *ᵥ w729349 x ∈ w398963 U := fun x hx => by
  have h : y = y₀ + (y - y₀) := (add_sub_cancel y₀ y).symm
  rw [h, w512220, add_mulVec]
  exact (w398963 U).add_mem (hN.2.2 x hx) (w383338 hN.2.1 _ hy.2 _ (w663332 hx))

theorem w616814 {U : w508236 D.n} {y₀ y : w295602 D.n ℝ} (hN : D.w496948 U y₀) (hy : y ∈ D.v460018 U y₀) : D.w496948 U y :=
  ⟨hy.1, hN.2.1, w613585 hN hy⟩

theorem w420424 {U : w508236 D.n} {y₀ y : w295602 D.n ℝ} (hN : D.w496948 U y₀) (hy : y ∈ D.v460018 U y₀) (φ : ℝ →ₗ[ℚ] ℚ) :
    φ ∘ y ∈ w756048 U := fun u hu => by
  rw [← w194913]
  exact w990276.1 (w613585 hN hy u hu) φ

theorem w470303 {y : w295602 D.n ℝ} : y ∈ w398963 (D.v804134 y) := w791294.2 fun _ h => h.2

theorem w793851 (y : w295602 D.n ℝ) : D.Sub (D.v804134 y) := w771077 fun _ h => h.1

theorem w842404 {V : w508236 D.n} {w : w295602 D.n ℝ} (h : w ∈ w398963 V) : v337716 w ∈ v015092 V :=
  w101330.2 fun φ => w990276.1 h (φ.comp Complex.ofRealHom.toRatAlgHom.toLinearMap)

theorem w350480 {y w : w295602 D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) :
    D.pm y *ᵥ v337716 w = (2 : ℂ)⁻¹ • (Complex.I • v337716 (ad D.L ℝ y *ᵥ w) + v337716 w) := by
  have h1 : D.w046811 y *ᵥ v337716 w = v337716 (ad D.L ℝ y *ᵥ w) := by rw [w063846.w046811, w108612, ← w801708]
  have h2 : D.w046811 y *ᵥ v337716 (ad D.L ℝ y *ᵥ w) = - v337716 w := by
    rw [w063846.w046811, w108612, ← w801708, w769347 hy hw]; funext k; simp [v337716]
  rw [w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h1, h2, sub_neg_eq_add]

theorem w506574 {V : w508236 D.n} {y w : w295602 D.n ℝ} (hV : D.w496948 V y) (hw : w ∈ w398963 V ⊓ D.pp y) : D.pm y *ᵥ v337716 w ∈ v015092 V := by
  rw [w350480 hV.1 hw.2]
  exact (v015092 V).smul_mem _ ((v015092 V).add_mem ((v015092 V).smul_mem _ (w842404 (w922871 hV.2.2 w hw.1))) (w842404 hw.1))

theorem w560895 {y w : w295602 D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) (h0 : D.pm y *ᵥ v337716 w = 0) : w = 0 := by
  rw [w350480 hy hw, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · norm_num at h0
  · funext k
    have := congrArg (fun v => (v k).re) h0
    simpa [v337716] using this

theorem w698498 {V : w508236 D.n} {y : w295602 D.n ℝ} (hV : D.w496948 V y) {S : Submodule ℂ (w295602 D.n ℂ)}
    (hS : ∀ w ∈ w398963 V ⊓ D.pp y, D.pm y *ᵥ v337716 w ∈ S) : finrank ℝ ↥(w398963 V ⊓ D.pp y) ≤ 2 * finrank ℂ S := by
  let g : w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℂ := ((D.pm y).mulVecLin.restrictScalars ℝ).comp (LinearMap.pi fun i => Complex.ofRealAm.toLinearMap.comp (LinearMap.proj i))
  have hg : ∀ w, g w = D.pm y *ᵥ v337716 w := fun _ => rfl
  let f : ↥(w398963 V ⊓ D.pp y) →ₗ[ℝ] ↥(S.restrictScalars ℝ) :=
    LinearMap.codRestrict _ (g.comp (w398963 V ⊓ D.pp y).subtype) fun w => by
      show g w.1 ∈ S
      rw [hg]; exact hS w.1 w.2
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => by
    have h0 : g a.1 = 0 := congrArg Subtype.val ha
    rw [hg] at h0
    exact Subtype.ext (w560895 hV.1 a.2.2 h0)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  have h2 : finrank ℝ ↥(S.restrictScalars ℝ) = 2 * finrank ℂ S := by
    rw [← Module.finrank_mul_finrank ℝ ℂ ↥(S.restrictScalars ℝ), Complex.finrank_real_complex,
      (Submodule.restrictScalarsEquiv ℝ ℂ (w295602 D.n ℂ) S).finrank_eq]
  omega
end

section
variable {D E : w063846} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def w812186 (U : w508236 D.n) (p : Fin j → w295602 D.n ℝ) : w508236 E.n :=
  (⨅ i, ((D.v804134 (p i) ⊓ w756048 U).comap (w220827 e ℚ i))) ⊓ ⨅ i, ⨅ i', U.comap (w220827 e ℚ i - w220827 e ℚ i')

theorem w698463 {U : w508236 D.n} {p : Fin j → w295602 D.n ℝ} {a : w295602 E.n ℚ} : a ∈ w812186 e U p ↔
    (∀ i, w967122 e a i ∈ D.v804134 (p i) ∧ w967122 e a i ∈ w756048 U) ∧ ∀ i i', w967122 e a i - w967122 e a i' ∈ U := by
  simp only [w812186, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply, w892947]

theorem w075687 (hP : w399838.U.w353565 e) (U : w508236 D.n) (p : Fin j → w295602 D.n ℝ) : E.Sub (w812186 e U p) := by
  intro a ha b hb
  rw [w698463] at ha hb ⊢
  refine ⟨fun i => ?_, fun i i' => ?_⟩ <;> simp only [w109882 e hP]
  · exact ⟨w793851 _ _ (ha.1 i).1 _ (hb.1 i).1, w012273 U _ (ha.1 i).2 _ (hb.1 i).2⟩
  · have e1 : ad D.L ℚ (w967122 e a i) *ᵥ w967122 e b i - ad D.L ℚ (w967122 e a i') *ᵥ w967122 e b i' =
        ad D.L ℚ (w967122 e a i - w967122 e a i') *ᵥ w967122 e b i + ad D.L ℚ (w967122 e a i') *ᵥ (w967122 e b i - w967122 e b i') := by
      rw [w550753, sub_mulVec, mulVec_sub]; abel
    rw [e1, w605519 (w967122 e a i - w967122 e a i')]
    exact U.add_mem (U.neg_mem ((hb.1 i).2 _ (ha.2 i i'))) ((ha.1 i').2 _ (hb.2 i i'))

theorem w464937 {U : w508236 D.n} {y₀ : w295602 D.n ℝ} {p : Fin j → w295602 D.n ℝ} (hN : D.w496948 U y₀) (hw : ∀ i, p i ∈ D.v460018 U y₀) :
    w399838.U.w283160 e p ∈ w398963 (w812186 e U p) := by
  refine w990276.2 fun φ => (w698463 e).2 ?_
  have s : ∀ i, w967122 e (φ ∘ w399838.U.w283160 e p) i = φ ∘ p i := fun i => by
    funext k; simp [w967122, w399838.U.w283160]
  simp only [s]
  refine ⟨fun i => ⟨w990276.1 w470303 φ, w420424 hN (hw i) φ⟩, fun i i' => ?_⟩
  have m : p i - p i' ∈ w398963 U := by
    have := (w398963 U).sub_mem (hw i).2 (hw i').2
    rwa [sub_sub_sub_cancel_right] at this
  have := w990276.1 m φ
  convert this using 1
  funext k; simp

theorem w011849 (hP : w399838.U.w353565 e) (hj : 0 < j) {U : w508236 D.n} {y₀ : w295602 D.n ℝ} {p : Fin j → w295602 D.n ℝ}
    (hN : D.w496948 U y₀) (hw : ∀ i, p i ∈ D.v460018 U y₀) :
    finrank ℝ ↥(w398963 (w812186 e U p) ⊓ E.pp (w399838.U.w283160 e p)) ≤
      D.n + ∑ i, finrank ℝ ↥(w398963 (U ⊓ D.v804134 (p i)) ⊓ D.pp (p i)) := by
  set W := w398963 (w812186 e U p) ⊓ E.pp (w399838.U.w283160 e p)
  let i₀ : Fin j := ⟨0, hj⟩
  let Ψ : ↥W →ₗ[ℝ] w295602 D.n ℝ := (w220827 e ℝ i₀).comp W.subtype
  have hK : ∀ w : ↥(LinearMap.ker Ψ), ∀ i, w967122 e w.1.1 i ∈ w398963 (U ⊓ D.v804134 (p i)) ⊓ D.pp (p i) := by
    intro w i
    have h0 : w967122 e w.1.1 i₀ = 0 := LinearMap.mem_ker.1 w.2
    constructor
    · refine w990276.2 fun φ => ?_
      have m := (w698463 e).1 (w990276.1 w.1.2.1 φ)
      have z : w967122 e (φ ∘ w.1.1) i₀ = 0 := by
        show φ ∘ w967122 e w.1.1 i₀ = 0
        rw [h0]; funext k; exact φ.map_zero
      have := m.2 i i₀
      rw [z, sub_zero] at this
      exact ⟨this, (m.1 i).1⟩
    · obtain ⟨z, hz⟩ := LinearMap.mem_range.1 w.1.2.2
      refine LinearMap.mem_range.2 ⟨w967122 e z i, ?_⟩
      rw [← hz]
      simp only [mulVecLin_apply]
      rw [w109882 e hP, w288789]
  let Θ : ↥(LinearMap.ker Ψ) →ₗ[ℝ] (∀ i, ↥(w398963 (U ⊓ D.v804134 (p i)) ⊓ D.pp (p i))) :=
    LinearMap.pi fun i => LinearMap.codRestrict _ ((w220827 e ℝ i).comp (W.subtype.comp (LinearMap.ker Ψ).subtype))
      fun w => hK w i
  have inj : Function.Injective Θ := (injective_iff_map_eq_zero Θ).2 fun w hw => by
    have h1 : ∀ i, w967122 e w.1.1 i = 0 := fun i => congrArg Subtype.val (congrFun hw i)
    have h2 : w.1.1 = 0 := by
      rw [← w620501 e w.1.1]; funext k; simp [w399838.U.w283160, h1]
    exact Subtype.ext (Subtype.ext h2)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
  have h3 : finrank ℝ ↥(LinearMap.range Ψ) ≤ D.n := (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  omega
end

theorem w183696 : w399838.U.w335341 := by
  intro D E j e _ hP U y₀ p hN hw
  show finrank ℝ ↥(w398963 (E.v804134 (w399838.U.w283160 e p)) ⊓ E.pp (w399838.U.w283160 e p)) / 2 ≤ _
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hE : E.n = 0 := by simpa using (Fintype.card_congr e).symm
    have := Submodule.finrank_le (w398963 (E.v804134 (w399838.U.w283160 e p)) ⊓ E.pp (w399838.U.w283160 e p))
    rw [Module.finrank_fin_fun] at this
    omega
  · have hmt : E.v804134 (w399838.U.w283160 e p) ≤ w812186 e U p := sInf_le ⟨w075687 e hP U p, w464937 e hN hw⟩
    have a1 : finrank ℝ ↥(w398963 (E.v804134 (w399838.U.w283160 e p)) ⊓ E.pp (w399838.U.w283160 e p)) ≤
        finrank ℝ ↥(w398963 (w812186 e U p) ⊓ E.pp (w399838.U.w283160 e p)) :=
      Submodule.finrank_mono (inf_le_inf_right _ (w156905.2 hmt))
    have a2 := w011849 e hP hj hN hw
    have a3 : ∀ i, finrank ℝ ↥(w398963 (U ⊓ D.v804134 (p i)) ⊓ D.pp (p i)) ≤
        2 * finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.v804134 (p i)) (p i)) := fun i => by
      have hV : D.w496948 (U ⊓ D.v804134 (p i)) (p i) := w733777 (w616814 hN (hw i)) (w115923 (w958473 (hw i).1))
      refine w698498 hV fun w hw' => ?_
      have m := w506574 hV hw'
      rw [w227722] at m
      exact ⟨⟨m.1, LinearMap.mem_range.2 ⟨v337716 w, rfl⟩⟩, ⟨m.2, LinearMap.mem_range.2 ⟨v337716 w, rfl⟩⟩⟩
    have w560602 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => a3 i
    rw [← Finset.mul_sum] at w560602
    omega

end w399838.U.v129527
