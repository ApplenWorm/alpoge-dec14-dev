module
public import P.M28047

public section

noncomputable section
namespace w439130.v262029.w487073.w740849
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V.v801307

namespace w533142

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def w243271 (ι : Type) : WittVector p (w007973 K n ι) →+* w007973 K n ι :=
  (iterateFrobenius (w007973 K n ι) p (n - 1)).comp WittVector.constantCoeff

theorem w519453 {ι : Type} (x : WittVector p (w007973 K n ι)) :
    w243271 p K n ι x = x.coeff 0 ^ p ^ (n - 1) := by
  simp [w243271, iterateFrobenius_def, WittVector.constantCoeff_apply]

theorem w810456 {ι : Type} (l : ι) :
    w199037 p (fun _ : ι => n) K (X l) = w243271 p K n ι (w317477 p (fun _ : ι => n) K l) := by
  simp [w199037, w519453]

theorem w536588 {σ ι : Type} (v : σ → ι) (s : σ →₀ ℕ) :
    w199037 p (fun _ : ι => n) K (rename v (monomial s (1 : K))) =
      w243271 p K n ι (eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : ι => n) K (v l)) (monomial s 1)) := by
  rw [eval₂_monomial, monomial_eq]
  simp [map_finsuppProd, w810456]

omit [CharP K p] in
theorem w634049 {σ ι : Type} (e : σ → ι) (s : σ) :
    WittVector.map (pull p K n e).toRingHom (w317477 p (fun _ : σ => n) K s) = w317477 p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [w317477, pull, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [w317477, h]

omit [CharP K p] in
theorem w188402 {σ ι α : Type} (e : σ → ι) (x : α → WittVector p (w007973 K n σ))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom (w092630 p K x P) =
      eval₂ (WittVector.map C) (fun l => WittVector.map (pull p K n e).toRingHom (x l)) P := by
  rw [w092630, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  ext y j
  simp [WittVector.map_coeff, algebraMap_eq]

omit [Fact p.Prime] [CharP K p] in
theorem w304678 {ι κ : Type} {k₀ k : ℕ} (h : k₀ ≤ k) (r : w300491 p κ (w007973 K n ι)) :
    w783971 p K n k₀ r ≤ w783971 p K n k r :=
  Submodule.map_mono (inf_le_inf_left _ (restrictSupport_mono K
    (Set.ofPred_subset_ofPred.2 fun _ ha => ha.trans (by exact_mod_cast h))))

end w533142

open w533142 in
theorem w443452 : w035076 := by
  intro w564485 w699032 p _ K α β σ μ _ _ _ _ _ n d k a E den num e u mon hn hk i
  have hb := fun q => w699032 p K n k (w101140 p K n den num e u a E mon) q hn hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hb (.inr (.inl false), i)
    rw [← w519453] at h
    simp only [w101140, w101214, eval₂_sub, eval₂_mul, eval₂_X, eval₂_rename, map_sub, map_mul] at h
    simp only [w516845, w991323, w810456, ← w519453]
    convert h using 3
    rfl
  · have h := hb (.inr (.inl true), i)
    rw [← w519453] at h
    simp only [w101140, w101214, eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, map_sub, map_mul, map_pow] at h
    simp only [w516845, w810456]
    exact h
  · intro b j
    have h := hb (.inr (.inr (b, j)), i)
    rw [← w519453] at h
    simp only [w101140, w101214, eval₂_sub, eval₂_mul, eval₂_add, eval₂_X, eval₂_rename, map_sub, map_mul,
      map_add] at h
    simp only [w516845, w881378, w810456, w536588]
    convert h using 4
    rfl
  · intro k₀ hk₀
    have hinj : Function.Injective fun l : α ⊕ β => ((.inl l : v409706 α β μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    have w376249 : Function.Injective fun l : β => ((.inl l : β ⊕ Bool ⊕ μ × μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    refine le_trans (((w564485 p K n).2.2.2.1 _ hinj).2.2.2.2 _ (rel p K n (den i) (num i))
      (w101140 p K n den num e u a E mon) k₀ w376249 fun l j _ => ?_) (w304678 p K n hk₀ _)
    congr 1
    simp only [rel, map_sub, map_mul, w188402, w634049, w101140, w101214, eval₂_sub, eval₂_mul,
      eval₂_X, eval₂_rename]
    rfl

end w439130.v262029.w487073.w740849
