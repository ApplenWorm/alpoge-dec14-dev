import P.M58238

noncomputable section

namespace w439130.w285463.v861911




def w919007 (k : ℕ) : ℕ+ := ⟨(k + 1).factorial, Nat.factorial_pos _⟩

lemma w192956 (M : ℕ+) :
    ∀ᶠ k in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      (M : ℕ) ∣ (w919007 k : ℕ) := by
  apply Filter.hyperfilter_le_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop (M : ℕ)] with k hk
  exact Nat.dvd_factorial M.pos (by omega)

lemma w302151 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : w862952 β)
    {M N : ℕ+}
    (h : (M : ℕ) ∣ (N : ℕ)) : β M ⊆ β N := by
  obtain ⟨c, hc⟩ := h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0] at hc
    · exact h0
  have hN : N = M * c.toPNat hc0 := PNat.eq (by rw [PNat.mul_coe]; exact hc)
  rw [hN]
  exact hβ.mono _ _

theorem w234904 : w821428 := by
  intro _ _ hLE w646408 hLP hSp X _ b _ ι _ U S hU hS
  classical
  by_contra hneg
  have key : ∀ N : ℕ+, ∃ (L : Type) (_ : Field L)
      (p : AlgebraicGeometry.Spec (CommRingCat.of L) ⟶ X) (β : ℕ+ → Set L),
      w862952 β ∧ ∀ i, ¬ v702672 p (β N) (U i) (S i) := by
    intro N
    by_contra h
    apply hneg
    refine ⟨N, fun L _ p β hβ => ?_⟩
    by_contra h'
    exact h ⟨L, inferInstance, p, β, hβ, fun i hi => h' ⟨i, hi⟩⟩
  choose L hF p β hβ hnb using key
  let _ : ∀ N, Field (L N) := hF
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let fac := w919007
  obtain ⟨⟨Ω, _, ℓ, hℓ⟩, -⟩ := hLE 𝒰 (fun k => L (fac k))
  obtain ⟨O, hO, w408410⟩ :=
    w646408 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => β (fac k)) hℓ (fun k => hβ (fac k))
  have : CompactSpace X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace b
  obtain ⟨q, w908310, hqV⟩ := hLP X 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => p (fac k)) hℓ
  obtain ⟨y, hy, w598112⟩ := hSp X b Ω q O w408410
  obtain ⟨i, hi⟩ : ∃ i, y ∈ U i := by
    have : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp this
  have w751579 : v586620 q ∈ U i := hy.mem_open (U i).isOpen hi
  have hf : ∀ f ∈ S i, ∀ᶠ k in (𝒰 : Filter ℕ),
      ∃ z ∈ β (fac k) (fac k), v230335 (p (fac k)) f z := by
    intro f w296595
    obtain ⟨z, w490566, hz⟩ := w598112 f ((hS i).2 f w296595 y hi)
    obtain ⟨w, hw, hwv⟩ := hqV f z hz
    rw [← hw] at w490566
    obtain ⟨M, hM⟩ := (hO w).1 w490566
    filter_upwards [hM, hwv, w192956 M] with k h1 h2 h3
    exact ⟨w k, w302151 (hβ _) h3 h1, h2⟩
  have w264725 : ∀ᶠ k in (𝒰 : Filter ℕ),
      ∀ f ∈ S i, ∃ z ∈ β (fac k) (fac k), v230335 (p (fac k)) f z :=
    (Filter.eventually_all_finite (hS i).1).2 hf
  obtain ⟨k, w578897, w053627⟩ := ((w908310 (U i) w751579).and w264725).exists
  exact hnb (fac k) i ⟨w578897, w053627⟩

end w439130.w285463.v861911
