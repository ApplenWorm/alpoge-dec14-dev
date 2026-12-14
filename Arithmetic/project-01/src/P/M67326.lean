import P.M18148

set_option autoImplicit false

open MvPolynomial w341306

namespace w675311
namespace w512125
variable {σ : v088177} {A A' K : Type} [CommRing A] [CommRing A'] [Field K] (j : A →+* A') (φ : A' →+* K) (P : w689945 σ A)

theorem v674267 (β : Fin σ.q) (x : Fin σ.N' → K) : eval₂ φ x ((P.w910061 j).h β) = eval₂ (φ.comp j) x (P.h β) := eval₂_map _ _ _ _

theorem v749107 (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.w910061 j).v749107 φ β x i = P.v749107 (φ.comp j) β x i :=
  _root_.funext fun _ => congrArg₂ (· / ·) (eval₂_map _ _ _ _) (eval₂_map _ _ _ _)

theorem v489398 (β : Fin σ.q) (x : Fin σ.N' → K) (w) : (P.w910061 j).v489398 φ β x w = P.v489398 (φ.comp j) β x w := by
  simp only [w689945.v489398, w689945.w910061, pderiv_map, ← map_mul, ← map_sub, eval₂_map]

theorem on (o : v119115) {N : ℕ} {J : Type} [Fintype J] (G : J → v288669 N A) (x : Fin N → K) :
    (w662836 (gen (w910061 j G)) φ x ↔ w662836 (gen G) (φ.comp j) x) ∧
      (w662836 (gen G) (φ.comp j) x → v466447 (gen (w910061 j G)) φ x = v466447 (gen G) (φ.comp j) x) := by
  rw [((o.gen N A J G).2.2.2 A' j).1]
  exact ((o.sat N A (gen G)).2.2.2.2.2.2 A' j).2.1 K φ x

end w512125
open w512125

theorem w976849 : v119115 → w133071 := by
  intro o k k' A A' J J' _ _ _ _ _ _ _ _ _ _ σ p u u' θ ϑ ν j δ δ' G G' P res hres hδ hs
  have e : ∀ φ, (res φ : A →+* ℂ) = (φ : A' →+* ℂ).comp j := fun φ => RingHom.ext (hres φ)
  have e1 : ∀ (φ : A' →ₐ[k'] ℂ) (H : J' → v288669 σ.N' A), w910061 (φ : A' →+* ℂ) (w910061 j H) = w910061 (res φ : A →+* ℂ) H := fun φ H =>
    _root_.funext fun i => by rw [e]; exact map_map _ _ _
  have e2 : ∀ φ : A' →ₐ[k'] ℂ, (P.w910061 j).w910061 (φ : A' →+* ℂ) = P.w910061 (res φ : A →+* ℂ) := fun φ => by
    rw [e]
    simp only [w689945.w910061, map_map]
  have w694113 : ∀ a, (fun i => w106649 (δ' a) (w910061 j G' i)) = w910061 j fun i => w106649 (δ a) (G' i) := fun a => _root_.funext fun i =>
    MvPolynomial.ext _ _ fun α => by
      rw [((o.subst _ A' _).2.2.2.2.2.2.2.2.2 k' (δ' a)).1, w910061, w910061, coeff_map, coeff_map, hδ,
        ((o.subst _ A _).2.2.2.2.2.2.2.2.2 k (δ a)).1]
  have w033666 : ∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), w737743 ϑ δ' (w910061 j G') (P.w910061 j) φ v = w737743 ϑ δ G' P (res φ) v := fun φ i v => by
    simp only [w737743, v680926, e1, e2, w694113]
  refine ⟨⟨hs.iter, ((o.gen _ A J G).2.2.2 A' j).2.2.2 _ _ _ _ hs.base, ((o.gen _ A J' G').2.2.2 A' j).2.2.2 _ _ _ _ hs.top,
    ⟨fun β => ⟨(hs.patch.hom β).1.map j, (hs.patch.hom β).2.1.map j, fun i => ⟨congrArg (map j) ((hs.patch.hom β).2.2 i).1,
      fun l => (((hs.patch.hom β).2.2 i).2 l).map j⟩⟩, fun K _ φ x hx => ?_⟩, fun φ => ?_⟩, w033666,
    fun κ _ M a b ⟨B, h⟩ => ⟨B, fun φ i I => ?_⟩⟩
  · have hx' := (on j φ o G' x).1.1 hx
    simp only [v674267, v749107, v489398, fun x => (on j φ o G x).1, (on j φ o G' x).2 hx']
    exact hs.patch.w715738 K _ x hx'
  · obtain ⟨x, β, w, h1, h2, h3⟩ := hs.ne (res φ)
    rw [e] at h1 h2 h3
    exact ⟨x, β, w, (on j _ o G' x).1.2 h1, by rw [(on j _ o G' x).2 h1]; exact h2, by rw [v489398]; exact h3⟩
  · have := h (res φ) i I
    simp only [hres] at this
    rw [w033666, w033666, e1, e2]
    exact this

end w675311
