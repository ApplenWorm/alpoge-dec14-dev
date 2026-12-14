module
public import P.M42101
public import P.M91697
public import P.M90439

@[expose] public section

noncomputable section
namespace w387988.w430892
open w196361 w711204

theorem w984804 : w711204 := by
  intro hCK w246785 w393929 k _ _ r ι ρ hρ ω G hSp w144644 hΛ E K _ _ _ _ _ _ _ o ξ h hξ F hF hd
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, w357194⟩ := hCK k r ι ρ hρ ω hSp w144644 E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have w681963 : ∀ t, (∃ D, w243684 (w594367 (E := E) ω o ξ) D ∧ w594367 ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, w605702⟩ := w154901 (K := K) e
  have w912840 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, w243684 (w594367 (E := E) ω o ξ) D ∧ w594367 ω o ξ D = t :=
    fun t ht => (w681963 t).2 ((w605702 t).1 ht)
  by_cases w264725 : ∀ D' : Derivation E C C, D' = 0
  · have w225853 : ∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := w785329 (C := C)
        (w671996.w832477 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [w264725 D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← w681963 t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, w225853 D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at w264725
    obtain ⟨D', hD'⟩ := w264725
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, w357194 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, w573381⟩ := w671996.w141057 (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← w573381]
      exact hf v
    have w629422 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.v080867 a o ξ v = 0 := by
      intro v i
      have w974297 : w243684 (w594367 (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (w605702 _).2 ((w681963 _).1 ⟨_, w974297, rfl⟩) i
    obtain ⟨n, o', y, hn, hy, hrel⟩ := w246785 k r ι ρ hρ ω G w144644 E C K o ξ h hξ hmax p lam w629422
    obtain ⟨F', hF', hd'⟩ := w924531 ξ hξ y F hF hd
    refine (w393929 k r ι ρ hρ ω hΛ E C o' y hy p lam ⟨D', hD'⟩
      (fun _ hw => w116743 (w' := fun D i => ∑ a, lam i a • ω.v080867 a o' y D) hN' w912840 hn hrel hSp h hξ hw)
      (fun _ hs => w585561 (w' := fun D i => ∑ a, lam i a • ω.v080867 a o' y D) hN' w912840 hn hrel hSp
        w144644 h hξ hs) F' hF' hd').elim

end w387988.w430892
