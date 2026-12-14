module
public import P.M48614
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 w439130.V.v801307
open w439130.v896959 (w168457 w627752)
open Fintype (card)

namespace w093826

theorem w166390 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    w271546 p (fun _ : ν => n) K 1 (k : ℝ) ≤ w271546 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  w606670.2 fun b hb => (w606670.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem w304678 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : w300491 p κ (v129527 K fun _ : ι => n)) (h : k ≤ k') : w783971 p K n k r ≤ w783971 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w166390 h))

theorem w942385 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : w363468 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    w363468 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, w152520, w606593, hH⟩ := h
  refine ⟨𝒳, h1.trans (w166390 hk), h2, fun Q hQ => ?_, H, w152520, w606593,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (w304678 _ hk) _) (w166390 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, w166390 hk hB, SetLike.le_def.1 (mul_le_mul' (w304678 _ hk) (w166390 hk)) hB'⟩

theorem w661677 {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : w980936 den num k ρ J c z τ M) (hk : k ≤ k') (w513829 : 0 ≤ J) :
    w980936 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  w330723 := h.w330723
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) w513829)⟩

theorem w586498 {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem w779849 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ w168457 x :=
  Real.log_nonneg (le_max_left _ _)

theorem w421693 (F : Type) [Field F] [NumberField F] : 1 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold w627752
  linarith

end w093826

open w093826 in
theorem w930052 : w093826 := by
  intro G G' hG w378697 bound w652370 γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum hr
  classical
  have w795580 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have w237745 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, w256465⟩ := w378697 n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', w348608, hk'⟩ := w256465 k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, w137697⟩ := w652370 γ α β σ den num e u n (max k k') d a a κ E g' r hn hsize
    (w586498 hden hgg) (fun l => w586498 (hnum l) hgg) hr'
  have w401770 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have w048693 : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have w578897 : k ≤ G^[0] g := by simp; omega
    have w110546 : d ≤ G^[0] g := by simp; omega
    have w169478 : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.v707039 hn1 h0
    have w342257 : t ≤ G^[2] g := ht.trans (hG.1.v073861 hng)
    have hdk : d * k ≤ G^[1] g := hG.1.v904578 w110546 w578897
    have w730739 : d * k * t ≤ G^[3] g := hG.1.v904578 (hG.1.up hdk (by norm_num)) w342257
    have w313712 : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have w461573 : d * k * t + 1 ≤ G^[4] g := hG.1.v707039 w730739 w313712
    have w837709 : a ≤ G^[5] g := hG.1.v904578 (hG.1.up w578897 (by norm_num)) w461573
    have w703883 : n + g + k ≤ G^[2] g := hG.1.v707039 (hG.1.up hng (by norm_num)) (hG.1.up w578897 (by norm_num))
    have w182475 : n + g + k + κ ≤ G^[3] g := hG.1.v707039 w703883 (hG.1.up w169478 (by norm_num))
    have w092377 : n + g + k + κ + a ≤ G^[6] g := hG.1.v707039 (hG.1.up w182475 (by norm_num)) w837709
    have w391614 : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.v073861 w092377
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.w188650 g; omega) (by norm_num)
    have w536068 : 2 * a ≤ G^[6] g := hG.1.v904578 htwo w837709
    have w622461 : g + 2 * a ≤ G^[7] g := hG.1.v707039 (hG.1.up h0 (by norm_num)) w536068
    have w578508 : g' ≤ G^[8] g := hG.1.v707039 w622461 w391614
    exact hG.le (hG.1.v073861 w578508) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w048693) w401770.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm w887369 => ?_⟩
  have w513829 : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((w421693 F).trans hP.discr)) w401770.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (w779849 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have w532320 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine w137697 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (w661677 hP (le_max_left _ _) w513829.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp w729626 s w594804
    exact w942385 (hk' p (w080701.w702044 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (w795580 _ _) (fun l => w237745 l _ _) w594804 hτ
      (w887369 p (lt_of_le_of_lt (le_max_left _ _) hp) w729626 s)) (le_max_right _ _)

end w439130.V.w618655.v477383
