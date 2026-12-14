module

public import P.M00923

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.V.w618655
open w439130.v896959 (w627752)
open Fintype (card)

private theorem w421693 (F : Type) [Field F] [NumberField F] : 1 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [w627752] using Real.log_nonneg h

private theorem w586498 {σ : Type} {g g' : ℕ} {q : MvPolynomial σ ℤ} (h : v992012 g q)
    (hg : g ≤ g') : v992012 g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w878051 {σ : Type} (q : MvPolynomial σ ℤ) :
    v992012 (q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs) q :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le⟩

private theorem w338884 {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι}
    {β : φ → ι} {k k' : ℕ} (h : w129244 I z β k) (hk : k ≤ k') : w129244 I z β k' := by
  intro p _ hp x₀ hx₀ hβ
  obtain ⟨R, hR, w713276, heq⟩ := h p (hk.trans_lt hp) x₀ hx₀ hβ
  refine ⟨R, fun f => ?_, w713276, heq⟩
  have hle : w271546 p (fun _ : ζ => 2) (w080701.w702044 p) 1 k ≤ w271546 p _ _ 1 k' :=
    restrictSupport_mono _ fun a (ha : _ ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
  exact hle (hR f)

theorem w884571 : w559130 := by
  intro _ G hG w887421 ι ζ φ _ _ _ I z β k hk d δ hδ C
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  have hsize : ∀ q ∈ S, q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs ≤
      S.sup fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs :=
    fun q hq => Finset.le_sup
      (f := fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs) hq
  set g := card ι + card ζ + card φ + k + d + ⌈C / δ⌉₊ + 1 +
    S.sup fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have w822889 : C ≤ g * g * δ := by
    have h1 : C / δ ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C / δ⌉₊ ≤ g))
    calc C = C / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ g * δ := by gcongr
      _ ≤ g * g * δ := by gcongr; nlinarith
  have w736210 : (0 : ℝ) < G g := by
    exact_mod_cast (pow_pos (by omega) _).trans_le (hG.2 g)
  have hρ : (0 : ℝ) < g * δ / G g := by positivity
  refine ⟨g * δ / G g, hρ, fun F _ _ hd J t a b hD hI hh hβ hw w573381 => ?_⟩
  have w513829 : 0 ≤ J := (pos_of_mul_pos_right ((w421693 F).trans hD |>.trans_lt' one_pos) hρ.le).le
  have w477261 : Ideal.span (S : Set (MvPolynomial ι ℤ)) = I := hS
  have w774704 : ∀ l, ht (t l) ≤ g * (g * δ * J) := fun l =>
    (hh l).trans (by nlinarith [mul_le_mul_of_nonneg_right w822889 w513829])
  have key := w887421 ι ζ φ S z β g (by omega)
    (fun q hq => w586498 (w878051 q) ((hsize q hq).trans (by omega)))
    (w477261 ▸ w338884 hk (by omega)) F (by rw [hd]; omega) (g * δ * J) t a b
    (by rw [mul_comm (G g : ℝ), ← le_div_iff₀ w736210]; convert hD using 1; ring)
    (fun q hq => hI q (w477261 ▸ Ideal.subset_span hq)) (fun f i => w774704 _)
    (fun f => ⟨hβ f, w774704 _⟩) hw (fun v i => ?_)
  · rw [mul_assoc] at key
    exact lt_of_mul_lt_mul_left key (by positivity)
  · rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero, mul_zero]
      positivity
    · have := (Real.log_le_iff_le_exp hpos).2 (w573381 v i)
      calc (G g : ℝ) * Real.log (v (t (z (a v) i))) ≤ G g * (g * δ / G g * J) := by gcongr
        _ = g * δ * J := by field_simp

end w439130.w250134.w618655
