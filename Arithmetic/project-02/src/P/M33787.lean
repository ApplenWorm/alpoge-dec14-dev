module
public import P.M00923

public section

noncomputable section
namespace w439130.w250134.w618655
open w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V.w618655
open w439130.v896959 (w168457 w627752)
open Fintype (card)

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [support_one] using Nat.one_le_two_pow⟩

private theorem w209331 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem w316282 (F : Type) [Field F] [NumberField F] : 0 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold w627752
  linarith

private theorem w666261 {F ι : Type} [Field F] [NumberField F] (x : ι → 𝓞 F)
    (q : MvPolynomial ι ℤ) : aeval (fun l ↦ (x l : F)) q = 0 ↔ aeval x q = 0 := by
  rw [show (fun l ↦ (x l : F)) = algebraMap (𝓞 F) F ∘ x from rfl, aeval_algebraMap_apply]
  exact map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)

private theorem w703477 {ι R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)} {x : ι → R}
    (h : w922406 S x) : w439130.w250134.w604488 (Ideal.span S) x := fun _ hq ↦
  RingHom.mem_ker.mp (Ideal.span_le.mpr (fun q hq ↦ RingHom.mem_ker.mpr (h q hq)) hq)

theorem w721640 : w662296 := by
  classical
  intro _ G G' hL proj w667821 diag ι ι' _ _ S u g hcard hS F _ _ hF J γ x t τ w513829 w579418 hh hγ hM
  have hG := hL.1
  have w759487 : id ≤ G := fun b ↦ (Nat.le_add_right b b).trans (w209331 hG b)
  have hle : ∀ n, g ≤ G^[n] g := fun n ↦ Function.id_le_iterate_of_id_le w759487 n g
  have hg0 : 0 < g := (Fintype.card_pos_iff.mpr ⟨u⟩).trans_le (by omega)
  have w439582 : card ι + card (ι ⊕ ι') ≤ G g := by
    rw [Fintype.card_sum]; exact le_trans (by omega) (w209331 hG g)
  obtain ⟨S', D', hS', hD', hzero', hne', lift⟩ := proj ι (ι ⊕ ι') Sum.inl F (G g) S 1 _ w439582
    (fun q hq ↦ w586498 (hle 1) (hS q hq)) (w002415 _) w579418 (by simp)
  obtain ⟨𝒟, hsize, w205301⟩ := w667821 ι F (G (G g)) S' D' (fun l ↦ (x l : F))
    (le_trans (by omega) (hle 2)) hS' hD' hzero' hne'
  have hG' : (G (G (G (G g))) : ℝ) ≤ G' g := by
    exact_mod_cast (Function.monotone_iterate_of_id_le w759487 (by norm_num : 4 ≤ 99) g).trans (hL.2 g)
  have hD0 := w316282 F
  have w632629 : 0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) hD0).trans w513829
  have hg3 : (g : ℝ) ≤ G (G (G g)) := by exact_mod_cast hle 3
  have w098827 : w398128 (Set.range 𝒟.rel) 𝒟.E u (G (G (G g))) τ γ := by
    have up : ∀ (p : ℕ) [Fact p.Prime] (y : w300491 p ι (w357961.w080701.w702044 p)),
        w090242 (Set.range 𝒟.rel) 𝒟.E y → ∃ z : w300491 p (ι ⊕ ι') (w357961.w080701.w702044 p),
          w439130.w250134.w604488 (Ideal.span S) z ∧ z ∘ Sum.inl = y := by
      intro p _ y hy
      have hE : aeval y 𝒟.E ≠ 0 := fun h ↦ hy.2 (by rw [h, WittVector.zero_coeff])
      have w215061 : (aeval y D').coeff 0 ≠ 0 := by
        obtain ⟨c, hc⟩ := w205301.dvd
        intro h
        apply hy.2
        rw [hc, map_mul, WittVector.mul_coeff_zero, h, zero_mul]
      obtain ⟨z, hz, rfl⟩ := lift p (w357961.w080701.w702044 p) y ⟨w205301.inside _ y hy.1 hE, w215061⟩
      exact ⟨z, w703477 hz.1, rfl⟩
    intro p _ hp y hy
    obtain ⟨z, hz, rfl⟩ := up p y hy
    have hgp : g < p := (hle 3).trans_lt hp
    obtain ⟨P, R, w261715, hP, hR, hP0, hPR⟩ := hM p hgp z hz
    have mono : ∀ Q, Q ∈ w271546 p (fun _ : ι ↦ 2) (w357961.w080701.w702044 p) 1 g →
        Q ∈ w271546 p (fun _ : ι ↦ 2) (w357961.w080701.w702044 p) 1 (G (G (G g))) :=
      fun _ hQ ↦ w606670.2 fun a ha ↦ (w606670.1 hQ a ha).trans hg3
    refine ⟨P, R, w261715, mono P hP, mono R hR, hP0, fun y' hy' ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := up p y' hy'
    exact hPR z' hz'
  have key := diag ι 𝒟 u _ hsize F (hF.trans (by exact_mod_cast hle 3)) J γ x τ
    ((mul_le_mul_of_nonneg_right hG' hD0).trans w513829)
    (fun q hq ↦ (w666261 x q).1 (w205301.zero q hq))
    (fun h ↦ w205301.ne_zero ((w666261 x _).2 h))
    (fun l ↦ ⟨(hh l).1, (hh l).2.trans hg3⟩) hγ w098827
  refine key.trans_le (mul_le_mul_of_nonneg_right ?_ w632629)
  gcongr

end w439130.w250134.w618655
