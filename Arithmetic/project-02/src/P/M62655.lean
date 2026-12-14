import P.M70645

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

open w129379

private theorem w425273 {Δ : MvPolynomial (Fin 1) ℂ} {r : ℝ}
    (hr : ∀ b : ℂ, MvPolynomial.eval (fun _ => b) Δ = 0 → ‖b‖ + r < r⁻¹ ∧
      ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖)
    {b b' : Option ℂ} (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0)
    (hb' : ∀ c, b' = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {z : ℂ} (h : v412643 b z ∈ w940834 1 r)
    (h' : v412643 b' z ∈ w940834 1 r) : b = b' := by
  have key : ∀ c, MvPolynomial.eval (fun _ => c) Δ = 0 → v412643 none z ∈ w940834 1 r →
      v412643 (some c) z ∉ w940834 1 r := fun c hc h₁ h₂ => by
    have hz : 0 < ‖z‖ := norm_pos_iff.2 fun e => h₁.1 (by simp [v412643, e])
    have h₃ : ‖z‖⁻¹ < r := by simpa [v412643] using h₁.2
    have h₄ : ‖z - c‖ < r := by simpa [v412643] using h₂.2
    linarith [inv_lt_of_inv_lt₀ hz h₃, norm_sub_norm_le z c, (hr c hc).1]
  cases b with
  | none =>
    cases b' with
    | none => rfl
    | some c' => exact absurd h' (key c' (hb' c' rfl) h)
  | some c =>
    cases b' with
    | none => exact absurd h (key c (hb c rfl) h')
    | some c' =>
      by_contra w713276
      have h₁ : ‖z - c‖ < r := by simpa [v412643] using h.2
      have h₂ : ‖z - c'‖ < r := by simpa [v412643] using h'.2
      have h₃ := (hr c (hb c rfl)).2 c' (hb' c' rfl) fun e => w713276 (e ▸ rfl)
      have h₄ : c' - c = z - c - (z - c') := by ring
      linarith [norm_sub_le (z - c) (z - c'), h₄ ▸ h₃]

theorem w459673 : w619298 := by
  intro pd X _ C hC
  have w512847 := v728938.w067503 hC.1
  obtain ⟨r, hr, hsep⟩ := w253431 w512847
  let B : Set (Option ℂ) := {b | ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0}
  have hB : B.Finite := ((w512847.image some).insert none).subset fun b hb => by
    cases b with
    | none => exact mem_insert _ _
    | some c => exact mem_insert_of_mem _ ⟨c, hb c rfl, rfl⟩
  have := hB.to_subtype
  choose k e σ he hx using fun b : B =>
    w197291 pd hC b.1 hr fun t ht => w402313 hsep b.2 ht
  have h : C.w038698 (fun i : Σ b, Fin (k b) => i.1.1) (fun i => e i.1 i.2) (fun i => σ i.1 i.2) r := by
    refine ⟨hr, hsep, fun i => ⟨(he i.1 i.2).1, i.1.2, (he i.1 i.2).2⟩, fun x w535796 w752278 => ?_⟩
    have hΔ : MvPolynomial.eval (fun _ => C.p x 0) C.Δ ≠ 0 := by
      rw [v728938.w640075]
      exact hC.2.1 x w535796
    obtain ⟨b, hb⟩ : ∃ b : B, v412643 b.1 (C.p x 0) ∈ w940834 1 r := by
      rcases w752278 with hz | ⟨c, hc, hz⟩
      · have hpos := (inv_pos.2 hr).trans hz
        refine ⟨⟨none, fun _ h => absurd h (by simp)⟩, inv_ne_zero (norm_pos_iff.1 hpos), ?_⟩
        simpa [v412643] using inv_lt_of_inv_lt₀ hr hz
      · refine ⟨⟨some c, fun _ h => Option.some.inj h ▸ hc⟩, sub_ne_zero.2 fun h => hΔ (h ▸ hc), ?_⟩
        simpa [v412643] using hz
    obtain ⟨z, hz, huniq⟩ := hx b x w535796 hb
    refine ⟨(⟨b, z.1⟩, z.2), hz, ?_⟩
    rintro ⟨⟨b', i⟩, s⟩ ⟨hs, hsx⟩
    have hb' : v412643 b'.1 (C.p x 0) ∈ w940834 1 r := by
      rw [(w287358 b'.1 (e b' i) _ s).2 (hsx ▸ ((he b' i).2.2 s hs).2)]
      exact ⟨pow_ne_zero _ hs.1, by simpa using hs.2⟩
    obtain rfl : b' = b := Subtype.ext (w425273 hsep b'.2 b.2 hb' hb)
    rw [← huniq (i, s) ⟨hs, hsx⟩]
  exact ⟨_, _, _, _, r, w979253 h (Finite.equivFin _).symm⟩

end w439130.w705092.v776857
