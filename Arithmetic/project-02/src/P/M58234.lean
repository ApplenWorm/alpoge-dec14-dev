import P.M03148
import P.M74487

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w896327 (cl : w325526) (w733344 : w223670) (pf : w396321) (nm : w122613) (sf : w553688)
    {g k d : ℕ} {C : w569116 ℂ g} (hC : C.v225906) (hn : IsIntegrallyClosed C.ring) (hg : 2 * g + 6 ≤ k)
    (hd : d + 1 = 2 * g + k) : ∃ a : Fin k → ℤ, ∀ (a' : Fin (k + 1) → ℂ) (u : w209440 k d),
      w867960 C (fun j => (a j : ℂ)) a' u → (v730958 u.2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  obtain ⟨φ, hφ, hβ⟩ := sf g k C hC hn hg
  obtain ⟨a, ha⟩ := ((cl g ℂ C hC).2.2.2.1 k hg' φ.1).1 ⟨φ.2, hφ⟩
  obtain ⟨f, hf, -⟩ := cl.w083346 hC (hg'.trans k.le_succ) 0
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.w658876 (fun _ => C) (fun _ => a) (fun _ => 0) hk hg' hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  have w926297 := (nm C.ring g k d φ f (w ()) (w733344.1 g C hC) hk ((hw () φ f ha hf _).2 rfl)).2.2 hn hβ
  obtain ⟨Q, hQ⟩ := w921915 cl pf hC hk hg' hd
  have hQa := (hQ a 0 (w ()) fun φ f hφ hf => (hw () φ f hφ hf _).2 rfl).1 w926297.2
  obtain ⟨b, hb⟩ := w710509 (Q := Q) fun h => hQa (by rw [h, map_zero])
  exact ⟨b, fun a' u hu => (hQ _ a' u hu).2 hb⟩

theorem w381827 (cl : w325526) (w460362 : w578074) {g k d : ℕ} {R : Type} [CommRing R]
    {C : w569116 R g} (hC : C.v225906) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (a : Fin k → ℤ) : ∃ h : R, ∀ (ρ : R →+* ℂ) (φ f : (C.map ρ).ring), φ.1 = shift (C.map ρ) k (fun j => a j) →
      f.1 = shift (C.map ρ) (k + 1) 0 → ∃ u : w209440 k d, w486150 φ f u ∧ ((v730958 u.2).Separable ↔ ρ h ≠ 0) := by
  obtain ⟨c, hc, H⟩ := w460362 g k d hk hd
  obtain ⟨φ, hφ, hφ'⟩ := cl.w083346 hC hg fun j => (a j : R)
  obtain ⟨f, hf, hf'⟩ := cl.w083346 hC (hg.trans k.le_succ) 0
  obtain ⟨e, D, hD⟩ := H R C φ.1 f.1 hC φ.2 f.2 hφ' hf'
  obtain ⟨h, hh⟩ := w307017 D d
  refine ⟨h, fun ρ φ' f' h₁ h₂ => ?_⟩
  obtain ⟨u, hu, -, hu'⟩ := hD ρ φ' f' (by simp only [h₁, hφ, ← w939556, map_intCast])
    (by rw [h₂, hf, w535229, w535229]; rfl)
  exact ⟨u, hu, hh ρ c _ (Int.cast_ne_zero.2 hc) (w714236 _) (w736458 _) hu'⟩

theorem w583213 : w024539 := by
  intro cl w733344 dl w460362 pf nm sf g k d R _ _ _ _ C hC hS hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hV : ∀ ρ : R →+* ℂ, (C.map ρ).v225906 := fun ρ => ((cl g R C hC).2.2.2.2 ℂ ρ).1
  obtain ⟨ι, hι⟩ := w610061 R
  obtain ⟨a, ha⟩ := w896327 cl w733344 pf nm sf (hV ι) (hS ℂ ι hι) hg hd
  obtain ⟨h, hh⟩ := w381827 cl w460362 hC hk hg' hd a
  refine ⟨a, h, ?_, fun ρ φ f u hρ hφ hu => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := cl.w083346 (hV ι) hg' fun j => (a j : ℂ)
    obtain ⟨f, hf, -⟩ := cl.w083346 (hV ι) (hg'.trans k.le_succ) 0
    obtain ⟨u, hu, hs⟩ := hh ι φ f hφ hf
    have w713276 := hs.1 (ha 0 u fun φ' f' h₁ h₂ => by
      rwa [Subtype.ext (h₁.trans hφ.symm), Subtype.ext (h₂.trans hf.symm)])
    exact fun h0 => w713276 (by rw [h0, map_zero])
  · obtain ⟨f', hf', -⟩ := cl.w083346 (hV ρ) (hg'.trans k.le_succ) 0
    obtain ⟨v, w573381, hs⟩ := hh ρ φ f' hφ hf'
    have hA := w733344.1 g _ (hV ρ)
    have huv : v730958 u.2 = v730958 v.2 := (dl _ g k φ f hA hk hu.1 hu.2.1).1.unique
      ⟨w714236 _, hu.2.2.2⟩ ⟨w714236 _, w573381.2.2.2⟩
    exact (nm _ g k d φ f u hA hk hu).2.1 (huv ▸ hs.2 hρ)

end w439130.w705092.w742786
