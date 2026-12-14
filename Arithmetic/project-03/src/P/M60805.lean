module
public import P.M67380
public import P.M84555
public import P.M54293
public import P.M60376
public import P.M46036

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w579866
open NumberField w681870 Dual

namespace w597018

variable {K' : Type} [Field K'] {M : Type} [AddCommGroup M] [Module K' M]

theorem w472318 {g : ℕ} (S : Subring K')
    (hM : ∀ (s : S) (x : M), s • x = (s : K') • x) (hE : ∀ (s : S) (e : ⋀[K']^g M), s • e = (s : K') • e)
    (V : Set M) (v : Fin g → M) (w573381 : ∀ i, v i ∈ Submodule.span S V) :
    exteriorPower.ιMulti K' g v ∈
      Submodule.span S (Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) := by
  classical
  choose n c u hcu using fun i => Submodule.mem_span_set'.mp (w573381 i)
  have hv' : v = fun i => ∑ t, ((c i t : S) : K') • ((u i t : V) : M) := by
    funext i
    rw [← hcu i]
    simp only [hM]
  rw [hv']
  have hsum := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_sum
    (fun i t => ((c i t : S) : K') • ((u i t : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have w239453 := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_smul_univ
    (fun i => ((c i (r i) : S) : K')) (fun i => ((u i (r i) : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at w239453
  rw [w239453]
  have hmem : (∏ i, ((c i (r i) : S) : K')) ∈ S := prod_mem fun i _ => (c i (r i)).2
  rw [show (∏ i, ((c i (r i) : S) : K')) = ((⟨_, hmem⟩ : S) : K') from rfl, ← hE]
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : S) (Submodule.subset_span (Set.mem_range_self
    (f := fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) fun i => u i (r i)))

end w597018

open w597018 in
theorem w439691 (hD : w572506) (hI : w524318) (hQ : w118863) :
    w664163 := by
  classical
  intro hF L K F _ _ _ _ _ _ a ψ w005232 g m w848696 hcov hO hc
  let O : ValuationSubring K := { w848696.toSubring with mem_or_inv_mem' := hO.1 }
  obtain ⟨L', K', _, _, _, _, _, b, O', c, n, A, f, hK, halg, hcomap, hL', hc0, hmem, heq⟩ :=
    hD hF L K F a ψ w005232 g m O hcov hc
  set ι := algebraMap K K'
  have w706554 (y : K) : ι y ∈ O' ↔ y ∈ w848696 := by
    rw [← ValuationSubring.mem_comap, hcomap]
    rfl
  set R := Subring.closure (ι '' O ∪ Set.range (algebraMap L' K')) with hR
  have w249984 : R ≤ O'.toSubring := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact (w706554 y).mpr hy
    · rintro _ ⟨l, rfl⟩
      exact hL' l
  set x : Fin g → K := fun j => (m.coord j : K) with hx
  have hxb : v359387 L x := ((hF.w566188 L K g).1 m).1
  have w291390 : v359387 L' (ι ∘ x) := w736610.w574684 hK hxb
  obtain ⟨hrep, -, -⟩ := (hF.w625828 L K g x).2.2 hxb
  choose J w513829 using fun o : Fin g → K => (hrep (v489398 L 1 o)).exists
  obtain ⟨w534835, -, -⟩ := (hF.w625828 L' K' g (ι ∘ x)).2.2 w291390
  set w644953 := exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (ι (x j)) with w829183
  have w082361 : w644953 ≠ 0 := by
    have := ((hF.w625828 L' K' g (ι ∘ x)).2.1).mp w291390.1
    simpa [v489398, w829183] using this
  have hJ' (o : Fin g → K) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (ι (o i))) = ι (J o) • w644953 := by
    have h0 : ∑ j, v489398 L (![1, -J o] j) (![o, x] j) = 0 := by
      rw [Fin.sum_univ_two]
      show v489398 L 1 o + v489398 L (-J o) x = 0
      rw [w513829 o]
      simp only [v489398, neg_smul, add_neg_cancel]
    have h1 := (hF.w188922 L K L' K' b ι g 2 ![1, -J o] ![o, x] hK.1).1 h0
    rw [Fin.sum_univ_two] at h1
    change v489398 L' (ι 1) (ι ∘ o) + v489398 L' (ι (-J o)) (ι ∘ x) = 0 at h1
    simp only [v489398, map_one, one_smul, map_neg, neg_smul, Function.comp_apply, add_neg_eq_zero] at h1
    exact h1
  let S := O'.toSubring
  set V : Set (Ω[K'⁄L']) := (fun y => KaehlerDifferential.D L' K' (ι y)) '' O
  have w054985 (z : K') (hz : z ∈ R) : KaehlerDifferential.D L' K' z ∈ Submodule.span S V := by
    rw [hR] at hz
    induction hz using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨y, hy, rfl⟩ | ⟨l, rfl⟩
      · exact Submodule.subset_span ⟨y, hy, rfl⟩
      · rw [Derivation.map_algebraMap]
        exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | one => rw [Derivation.map_one_eq_zero]; exact Submodule.zero_mem _
    | add z₁ z₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | neg z _ h => rw [map_neg]; exact Submodule.neg_mem _ h
    | mul z₁ z₂ hz₁ hz₂ h₁ h₂ =>
      rw [Derivation.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨z₁, w249984 (hR ▸ hz₁)⟩ : S) h₂)
        (Submodule.smul_mem _ (⟨z₂, w249984 (hR ▸ hz₂)⟩ : S) h₁)
  have w971176 (y : K') (hy : y ∈ O') : KaehlerDifferential.D L' K' y ∈ Submodule.span S V := by
    obtain ⟨r, s, hr, hs, hs0, hsi, w336925⟩ := hQ K K' O O' halg hcomap y hy
    have hlb := (KaehlerDifferential.D L' K').leibniz y s
    rw [w336925] at hlb
    have hy' : KaehlerDifferential.D L' K' y =
        s⁻¹ • (KaehlerDifferential.D L' K' r - y • KaehlerDifferential.D L' K' s) := by
      rw [hlb, add_sub_cancel_left, inv_smul_smul₀ hs0]
    rw [hy']
    exact Submodule.smul_mem _ (⟨s⁻¹, hsi⟩ : S) (Submodule.sub_mem _ (w054985 r (hI L K L' K' b O hK hc r hr))
      (Submodule.smul_mem _ (⟨y, hy⟩ : S) (w054985 s (hI L K L' K' b O hK hc s hs))))
  set w083519 : Set (⋀[K']^g Ω[K'⁄L']) :=
    Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : Ω[K'⁄L'])
  have w333555 (j : Fin n) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (f j i)) ∈ Submodule.span S w083519 :=
    w472318 S (fun _ _ => rfl) (fun _ _ => rfl) V _ fun i => w971176 _ ((hmem j).2 i)
  let w767388 : K' → Prop := fun z => z = 0 ∨ ∃ o : Fin g → K, (∀ i, o i ∈ w848696) ∧ J o ≠ 0 ∧ z * (ι (J o))⁻¹ ∈ O'
  have w864562 (e) (he : e ∈ Submodule.span S w083519) : ∃ z, e = z • w644953 ∧ w767388 z := by
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨u, rfl⟩ := he
      choose o ho w074567 using fun i => (u i).2
      have hu : (fun i => ((u i : V) : Ω[K'⁄L'])) = fun i => KaehlerDifferential.D L' K' (ι (o i)) :=
        funext fun i => (w074567 i).symm
      refine ⟨ι (J o), ?_, ?_⟩
      · show exteriorPower.ιMulti K' g (fun i => ((u i : V) : Ω[K'⁄L'])) = _
        rw [hu, hJ']
      by_cases h0 : J o = 0
      · left
        rw [h0, map_zero]
      · right
        refine ⟨o, ho, h0, ?_⟩
        rw [mul_inv_cancel₀ ((map_ne_zero ι).mpr h0)]
        exact O'.one_mem
    | zero => exact ⟨0, (zero_smul _ _).symm, Or.inl rfl⟩
    | add e₁ e₂ _ _ h₁ h₂ =>
      obtain ⟨z₁, rfl, g₁⟩ := h₁
      obtain ⟨z₂, rfl, g₂⟩ := h₂
      refine ⟨z₁ + z₂, (add_smul _ _ _).symm, ?_⟩
      rcases g₁ with rfl | ⟨o₁, ho₁, hJ₁, hz₁⟩
      · simpa using g₂
      rcases g₂ with rfl | ⟨o₂, ho₂, w328581, hz₂⟩
      · rw [add_zero]
        exact Or.inr ⟨o₁, ho₁, hJ₁, hz₁⟩
      right
      have w856525 : ι (J o₁) ≠ 0 := (map_ne_zero ι).mpr hJ₁
      have w470055 : ι (J o₂) ≠ 0 := (map_ne_zero ι).mpr w328581
      rcases O.mem_or_inv_mem (J o₂ / J o₁) with h | h
      · refine ⟨o₁, ho₁, hJ₁, ?_⟩
        have hq : ι (J o₂ / J o₁) ∈ O' := (w706554 _).mpr h
        have he : (z₁ + z₂) * (ι (J o₁))⁻¹ = z₁ * (ι (J o₁))⁻¹ + z₂ * (ι (J o₂))⁻¹ * ι (J o₂ / J o₁) := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem hz₁ (mul_mem hz₂ hq)
      · refine ⟨o₂, ho₂, w328581, ?_⟩
        have hq : ι (J o₁ / J o₂) ∈ O' := (w706554 _).mpr (by rw [inv_div] at h; exact h)
        have he : (z₁ + z₂) * (ι (J o₂))⁻¹ = z₁ * (ι (J o₁))⁻¹ * ι (J o₁ / J o₂) + z₂ * (ι (J o₂))⁻¹ := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem (mul_mem hz₁ hq) hz₂
    | smul s e _ h =>
      obtain ⟨z, rfl, hz⟩ := h
      refine ⟨(s : K') * z, ?_, ?_⟩
      · show (s : K') • (z • w644953) = _
        rw [smul_smul]
      rcases hz with rfl | ⟨o, ho, w001524, w884877⟩
      · left
        rw [mul_zero]
      · right
        refine ⟨o, ho, w001524, ?_⟩
        rw [mul_assoc]
        exact mul_mem s.2 w884877
  have w560031 : (∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)) ∈
      Submodule.span S w083519 :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨A j, (hmem j).1⟩ : S) (w333555 j)
  obtain ⟨z, hz, w101753⟩ := w864562 _ w560031
  rw [← heq] at hz
  have hφ : algebraMap L' K' c * ι (m.coeff : K) = z := by
    apply smul_left_injective K' w082361
    simp only
    rw [← hz, w219925.w876779, smul_smul]
  have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).mpr hc0
  have w333658 : z ≠ 0 := by
    rw [← hφ]
    exact mul_ne_zero hc' ((map_ne_zero _).mpr (by exact_mod_cast m.coeff_ne_zero))
  obtain ⟨o, ho, w001524, w884877⟩ := w101753.resolve_left w333658
  have w484457 : ι (J o) ≠ 0 := (map_ne_zero ι).mpr w001524
  have hq : (m.coeff : K) / J o ∈ w848696 := by
    rw [← w706554, map_div₀]
    have he : ι (m.coeff : K) / ι (J o) = algebraMap L' K' c⁻¹ * (z * (ι (J o))⁻¹) := by
      rw [← hφ, map_inv₀]
      field_simp
    rw [he]
    exact mul_mem (hL' _) w884877
  refine ⟨1, fun _ => (m.coeff : K) / J o, fun _ => o, fun _ => ⟨hq, ho⟩, ?_⟩
  have h1 := w513829 o
  simp only [v489398, one_smul] at h1
  rw [Fin.sum_univ_one, h1, smul_smul, div_mul_cancel₀ _ w001524, w219925.w876779]
  simp [hx]

public theorem w327801 : w664163 :=
  w439691 w288337 w059908 w605998

end w439130.w611278.w561494.w579866
