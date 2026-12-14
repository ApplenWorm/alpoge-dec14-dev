import P.M63488

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

theorem w291888 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) (h : γ ≤ γ') : Q ∈ w271546 p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem w859761 (w733795 : w822858) (hR : w633485) (w901222 : w867010) (w948087 : w286607) (w138854 : w877826)
    (hS1 : w996287) (w262360 : w022056) (hSt : w200596) (w498103 : w892280) (w436837 : w348443) (w008207 : w676097) : w292731 := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨h1, h2, -⟩ := w733795 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, w632393⟩ := hC p (w357961.w080701.w702044 p) (r ^ 2) (by omega) (by omega)
  refine ⟨w476057 d κ δ, w111033 d κ, ?_⟩
  rw [← w008207 (w357961.w080701.w702044 p) d r κ δ h]
  exact w436837 p d r m k (w500368 d r s l m κ / 2) τ (w868153 d r s l m κ τ) (v387176 d s l m κ)
    (fun j => w199037 p (w225893 d r m) _ (w249105 (w357961.w080701.w702044 p) d r h κ δ j)) hd (by omega)
    (hS1 w733795 hR w901222 w948087 w138854 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ w632393 τ hτ)
    (fun j hj => hSt hR w901222 w262360 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    (fun j hj1 hj2 => ⟨w291888 (w498103 s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).1 (by exact_mod_cast hk),
      (w498103 s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).2⟩)

end w439130.A
