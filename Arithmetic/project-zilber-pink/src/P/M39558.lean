module
public import P.M99757
public import P.M51412

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

namespace w115111

variable {g : ℕ}

theorem w494235 {M : ℕ} (hM : 0 < M) (f : Frame g M) :
    ∃ e, w935909 (2 * M ^ 2) e (fun τ => w593078 M τ f) := by
  have hentry : ∀ s t : Option (w574215 g), ∃ e, w935909 (2 * M ^ 2) e
      (fun τ => (Matrix.of fun s t : Option (w574215 g) =>
        t.elim (w667951 M τ (f s)) fun p => w424508 M τ (f s) p) s t) := by
    intro s t
    cases t with
    | none => simpa using w385242 hM (f s)
    | some p => simpa using w162207 hM (f s) p
  have h := w539199 (L := 2 * M ^ 2)
    (Finset.univ : Finset (Equiv.Perm (Option (w574215 g))))
    (F := fun σ τ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, (Matrix.of fun s t : Option (w574215 g) =>
        t.elim (w667951 M τ (f s)) fun p => w424508 M τ (f s) p) (σ i) i)
    (fun σ _ => w303098 (isAlgebraic_intCast _)
      (w931263 Finset.univ (fun i _ => hentry (σ i) i)))
  simpa only [w593078, Matrix.det_apply'] using h

theorem w866632 {M : ℕ} (hM : 0 < M) (m : w935068 g M ⊕ Frame g M →₀ ℕ) :
    ∃ e, w935909 (2 * M ^ 2) e
      (fun τ => aeval (w167748 M τ) (monomial m (1 : ℂ))) := by
  have hgen : ∀ s : w935068 g M ⊕ Frame g M,
      ∃ e, w935909 (2 * M ^ 2) e (fun τ => w167748 M τ s) := by
    intro s
    cases s with
    | inl c => exact w385242 hM c
    | inr f => exact w494235 hM f
  have h := w931263 (L := 2 * M ^ 2) m.support
    (F := fun s τ => ∏ _k ∈ Finset.range (m s), w167748 M τ s)
    (fun s _ => w931263 _ (fun _ _ => hgen s))
  simpa [aeval_monomial, Finsupp.prod, Finset.prod_const, Finset.card_range] using h

end w115111

open w115111

theorem w312611 : w533910 := by
  intro g M hM
  refine ⟨2 * M ^ 2, by positivity, ?_⟩
  choose ψ hψ using fun m => w866632 (g := g) hM m
  let Φ := (basisMonomials (w935068 g M ⊕ Frame g M) ℂ).constr ℂ ψ
  have w598900 : ∀ u a, Φ (monomial u a) = a • ψ u := by
    intro u a
    have : monomial u a = a • (basisMonomials (w935068 g M ⊕ Frame g M) ℂ) u := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul, Module.Basis.constr_basis]
  have key : ∀ G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ,
      (∀ T, Φ G T ≠ 0 → w232899 T) ∧ ∀ τ, w137641 τ →
        Summable (fun T => ‖Φ G T * w075646 (2 * M ^ 2) T τ‖) ∧
        HasSum (fun T => Φ G T * w075646 (2 * M ^ 2) T τ)
          (aeval (w167748 M τ) G) := by
    intro G
    induction G using MvPolynomial.induction_on' with
    | monomial u a =>
      obtain ⟨h1, -, h3⟩ := hψ u
      refine ⟨fun T hT => h1 T ?_, fun τ hτ => ?_⟩
      · intro h0
        apply hT
        rw [w598900, Pi.smul_apply, h0, smul_zero]
      · obtain ⟨hs, hh⟩ := h3 τ hτ
        have e1 : aeval (w167748 M τ) (monomial u a) =
            a * aeval (w167748 M τ) (monomial u (1 : ℂ)) := by
          simp only [aeval_monomial, map_one, one_mul, Algebra.algebraMap_self, RingHom.id_apply]
        rw [w598900, e1]
        refine ⟨?_, ?_⟩
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, norm_mul] using hs.mul_left ‖a‖
        · simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hh.mul_left a
    | add p q hp hq =>
      refine ⟨fun T hT => ?_, fun τ hτ => ?_⟩
      · rw [map_add, Pi.add_apply] at hT
        by_cases h : Φ p T = 0
        · rw [h, zero_add] at hT
          exact hq.1 T hT
        · exact hp.1 T h
      · obtain ⟨hs1, w420040⟩ := hp.2 τ hτ
        obtain ⟨w344415, w004599⟩ := hq.2 τ hτ
        rw [map_add, map_add]
        refine ⟨?_, ?_⟩
        · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun T => ?_) (hs1.add w344415)
          simp only [Pi.add_apply, add_mul]
          exact norm_add_le _ _
        · simpa only [Pi.add_apply, add_mul] using w420040.add w004599
  refine ⟨Φ, fun G T hT => (key G).1 T hT, fun G τ hτ => ((key G).2 τ hτ).2, fun m T => ?_,
    fun G hG => ?_⟩
  · rw [w598900, one_smul]
    exact (hψ m).2.1 T
  · refine w824411 (L := 2 * M ^ 2) (by positivity) _
      (fun τ hτ => ((key G).2 τ hτ).1) (fun τ hτ => ?_)
    simpa only [hG τ hτ] using ((key G).2 τ hτ).2

end w439130.w611278
