import P.M22846
import P.M75619

namespace w439130.w618655
open w902588 IntermediateField w625482

theorem w529141 : w102981 := by
  intro L hP w883164 _ C n hC
  have hPl := hP ℂ C.K
  obtain ⟨G, hG, w779249, w736210⟩ := hC
  obtain ⟨hz, -, ⟨j, hj⟩⟩ := w883164 ℂ C.K C.z G n C.top hG w779249 w736210
  refine ⟨fun D y => ?_, fun f D hD => ?_⟩
  · unfold w523303.v602622
    rw [div_eq_mul_inv]
    have h1 := hPl.mul (MvPolynomial.aeval C.z (w455305 D fun m => y (true, m)))
      (MvPolynomial.aeval C.z (w455305 D fun m => y (false, m)))⁻¹
    rw [hPl.inv] at h1
    have h2 := w774554 L hP C.z n hz D (fun m => y (true, m))
    have h3 := w774554 L hP C.z n hz D (fun m => y (false, m))
    have : 4 * D * n = 2 * D * n + 2 * D * n := by ring
    omega
  · have hr : Set.range C.z = {C.z 0, C.z 1} := by
      ext a; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    have w639569 : adjoin ℂ ({C.z 0, C.z 1} : Set C.K) = ⊤ := hr ▸ C.top
    have w692201 : adjoin ℂ ({C.z 1, C.z 0} : Set C.K) = ⊤ := by
      rw [Set.pair_comm]; exact w639569
    have w446003 : n + 1 ≤ D := by nlinarith
    fin_cases j
    · replace hj : ∀ c : ℂ, C.z 0 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 0⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 0
      obtain ⟨c, c', -, hfeq⟩ := v455516 L hP hj w639569 n hN (hz 1) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K),
          ((p.1 : ℕ), (p.2 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨p.1.2, by have := p.2.2; omega⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K) =>
          ((p.1 : ℕ), (p.2 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      obtain ⟨w040275, w286368⟩ := w827828 C.z D _ c _ hinj hR _ (fun p => rfl)
      obtain ⟨w559395, w590547⟩ := w827828 C.z D _ c' _ hinj hR _ (fun p => rfl)
      refine ⟨fun b => cond b.1 (w040275 b.2) (w559395 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (w455305 D w040275) / MvPolynomial.aeval C.z (w455305 D w559395)
      rw [w286368, w590547]; exact hfeq
    · replace hj : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 1⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 1
      obtain ⟨c, c', -, hfeq⟩ := v455516 L hP hj w692201 n hN (hz 0) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K),
          ((p.2 : ℕ), (p.1 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨by have := p.2.2; omega, p.1.2⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K) =>
          ((p.2 : ℕ), (p.1 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.2) (Fin.ext h.1)
      obtain ⟨w040275, w286368⟩ := w827828 C.z D _ c _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      obtain ⟨w559395, w590547⟩ := w827828 C.z D _ c' _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      refine ⟨fun b => cond b.1 (w040275 b.2) (w559395 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (w455305 D w040275) / MvPolynomial.aeval C.z (w455305 D w559395)
      rw [w286368, w590547]; exact hfeq

end w439130.w618655
