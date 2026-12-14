module
public import P.M30483
public import P.M42796
public import P.M87564
public import P.M11483
public import P.M61665
public import P.M31614
public import P.M03106
public import P.M10057
public import P.M72875

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w689362 {sc : w816080} (hω : w.w231743 sc.ω) (hc : w.w809109 ≤ sc.T) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, w849085 sc.n (a i))
    (ha : ∀ i k μ, a i k μ ≤ 1) {V V' : ν → w131897 → 𝓞 L} {x x' : w.W.M.F}
    (hx : w.w937997 sc a V x) (hx' : w.w937997 sc a V' x') {Δ : Type} [Fintype Δ] {Z : w131897 → Δ}
    (w512847 : Loc Z) (w336062 : w369767 Z) (hH : Real.log (Fintype.card Δ) ≤ sc.G) (κ : ν → Δ → 𝓞 L) {m : ℕ}
    (hm : 0 < m) (hml : (m : ℝ) < sc.lo)
    (hV' : ∀ α, v780494 (fun t => V' α t ≠ (m : 𝓞 L) * V α t + κ α (Z t)) ≤ sc.τ / 4)
    (hE : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n (sc.τ / 4) E V ∧ Indep (fun t i => E i t) Z) :
    dist (x' ⊞₂ w851296 w.W Z) (x ⊞₂ w851296 w.W Z) ≤ 50 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ : 0 < sc.τ := sc.w282656
  have he : 0 < sc.e := sc.w126749
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.v040221 P x' ⊞₂ w.v040221 P (w851296 w.W Z)) (w.v040221 P x ⊞₂ w.v040221 P (w851296 w.W Z)) ≤ 2 * sc.e := by
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω hx'.2.2 hx.2.2) (by norm_num) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.w467740 := hω hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    have w006016 : sc.lo ≤ (P : ℝ) := (sc.w694196 P hP).1
    obtain ⟨E, ⟨w904687, w736808⟩, w478534⟩ := hE P hP
    have w780938 : m < (P : ℕ) := by exact_mod_cast hml.trans_le w006016
    have hcop : Nat.Coprime m ((P : ℕ) ^ sc.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
        ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hm w780938)))
    set u : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ sc.n))ˣ := fun _ => ZMod.unitOfCoprime m hcop with hu
    have hu' : ∀ i, ((u i : (ZMod ((P : ℕ) ^ sc.n))ˣ) : ZMod ((P : ℕ) ^ sc.n)) = (m : ZMod ((P : ℕ) ^ sc.n)) :=
      fun i => ZMod.coe_unitOfCoprime m hcop
    set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ sc.n) := fun i c => w.w293067 P sc.n (i.2 • κ i.1 c) with hκ'
    set E' : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n) :=
      fun i o => (u i : ZMod ((P : ℕ) ^ sc.n)) * E i o + κ' i (Z o) with w745764
    have hs₁ := Indep.w381272 w904687 w478534 fun _ => Equiv.piCongrRight fun i => Units.mulLeft (u i)
    have hs₂ := Indep.w381272 hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
    have w783851 : w369767 (fun o i => E' i o) := hs₂.1
    have w605691 : ∀ α τ', v780494 (fun o => E' (α, τ') o ≠ w.w293067 P sc.n (τ' • V' α o)) ≤ sc.τ := by
      intro α τ'
      have hb := w357961.w080701.w181844.w268309 (w736808 α τ') (hV' α) (A := fun o =>
        E' (α, τ') o ≠ w.w293067 P sc.n (τ' • V' α o)) (fun o h1 h2 => by
          simp only [not_not, ne_eq] at h1 h2 ⊢
          have w573381 : τ' • ((m : 𝓞 L)) = (m : 𝓞 L) := by
            first
              | (rw [← nsmul_one, smul_comm, smul_one])
              | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ') m
          rw [h2, smul_add, smul_mul', map_add, w.w305434 hSp, w573381, w.w541811 hSp, ← h1]
          simp only [w745764, hκ', hu'])
      linarith
    have d₁ := h₁ E' ⟨w783851, w605691⟩
    have d₂ := h₂ E ⟨w904687, fun α τ' => (w736808 α τ').trans (by linarith)⟩
    have hcone : (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E' i)) ⊞₂ w851296 (w.A.res P) Z =
        (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i)) ⊞₂ w851296 (w.A.res P) Z := by
      have key := w802192 (w.sys P h7) hs (fun i μ _ => ha i 0 μ) u κ' w904687 w478534
      have w415429 := congrArg (w.core P).v133105 key
      erw [(w.core P).w046540, (w.core P).w046540, (w.core P).w740514 w512847] at w415429
      simp only [Cone.v896483, w883580.w544622] at w415429
      simp only [w883580.w178017.v439092, dif_pos h7]
      exact w415429
    rw [w.w936106 hSp w512847]
    calc dist (w.v040221 P x' ⊞₂ w851296 (w.A.res P) Z) (w.v040221 P x ⊞₂ w851296 (w.A.res P) Z)
        ≤ dist (w.v040221 P x' ⊞₂ w851296 (w.A.res P) Z)
            ((w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E' i)) ⊞₂ w851296 (w.A.res P) Z) +
          dist ((w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E' i)) ⊞₂ w851296 (w.A.res P) Z)
            (w.v040221 P x ⊞₂ w851296 (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (w933315 _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (w933315 _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have he1 : sc.e ≤ 1 := le_trans sc.w174030 (by rw [div_le_one (by linarith [sc.w487912])]; linarith [sc.w487912])
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w628739 : 0 ≤ w.w809109 := le_trans (by norm_num) (le_trans w110546 w.w284840)
  have hF0 : (w851296 w.W Z).v463997 = 0 := (w.W.w292090 (w437213 w512847)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have w922682 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have w523757 : H Z ≤ √sc.G ^ 2 := by rw [w922682]; exact (w883580.w340130 w512847).trans hH
  have hFa := w443747 w w512847 hsq he he1 w523757
  rw [w922682] at hFa
  have hsG : √sc.G ≤ sc.G := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have key := w.w560566 sc hω hc hx'.2.1 hx.2.1 hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (mul_nonneg w628739 (by linarith)) (by nlinarith [mul_le_mul_of_nonneg_left (show √sc.G + 1 ≤ 3000 * sc.G by linarith) w628739]) w892596
  linarith

end w178017

end w883580.Field.v690086
