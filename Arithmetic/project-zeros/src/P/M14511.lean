module

public import P.M41338
public import P.M56375

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961.w560388.w043537
open w357961.w080701

section w334822
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem w084826 (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp

theorem v267083 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [w084826 f T]
  exact .iUnion fun k => hm k.1

theorem w253046 (ν : Measure X) [IsFiniteMeasure ν]
    (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) := by
  refine summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => ?_
  rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
  exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [w694147 L] (C : w420018 X L)

theorem w927027 {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F :=
  C.w872841 hE hF h.eventuallyLE

theorem w431800 {J : Type} [Countable J] {E : J → Set X}
    (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  cases isEmpty_or_nonempty J
  · simp [C.w476128]
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  rw [← hg.iUnion_comp E, ← hg.iSup_comp fun j => C.cell (E j)]
  exact C.w644102 fun n => hE (g n)

theorem w111619 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable)
    (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  refine le_antisymm ?_ (iSup₂_le fun k hk => w927027 C (hm k) (v267083 hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  haveI := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [w084826 f T, w431800 C fun k : ↥(T ∩ Set.range f) => hm k.1]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem w589904 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.w600719] using (w111619 C hm hc Set.univ).symm

theorem w798268 (hm : ∀ k, MeasurableSet (f ⁻¹' {k}))
    (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have hs := fun s : Finset β => v267083 hm hc (s : Set β)
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t hst =>
    w927027 C (hs s) (hs t) (Set.preimage_mono (Finset.coe_subset.2 hst))
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = ⊤ :=
    top_unique ((w589904 C hm hc).ge.trans (iSup_le fun k => le_iSup_of_le {k} (by simp)))
  have lim := (w694147.w446637 mono).const_sub (val (⊤ : L))
  rw [top, sub_self] at lim
  refine lim.congr fun s => ?_
  rw [C.w950659 _ (hs s).compl, measureReal_compl (hs s), ← C.w950659 _ (hs s),
    ← C.w950659 _ .univ, C.w600719]
end w334822

theorem w524770 {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have g := borel_eq_generateFrom_Ici ℝ
  refine (MeasurableSpace.generateFrom_induction _ (fun s _ => P s ∧ P sᶜ) ?_ ?_ ?_ ?_ E
    (g.le E hE)).1
  · rintro _ ⟨a, rfl⟩ -
    obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
    refine ⟨Ici a, ?_⟩
    rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht]
    exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic (u n)
  · exact ⟨empty, by simpa using univ⟩
  · exact fun t _ h => ⟨h.2, by simpa using h.1⟩
  · refine fun s hs h => ⟨iUnion s (fun n => g.ge _ (hs n)) fun n => (h n).1, ?_⟩
    rw [Set.compl_iUnion]
    exact iInter _ (fun n => (g.ge _ (hs n)).compl) fun n => (h n).2

section Line
variable {L : Type*} [w694147 L]

theorem w721708 {C C' : w420018 ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E := by
  refine w524770 (P := fun E => C.cell E = C'.cell E) Ici Iic
    (by rw [C.w476128, C'.w476128]) (by rw [C.w600719, C'.w600719])
    (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.w644102 hE, C'.w644102 hE]; exact iSup_congr h
  · rw [C.w067334 hE, C'.w067334 hE]; exact iInf_congr h

theorem w426544 (C : w420018 ℝ L) (a : ℝ) :
    C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  obtain ⟨u, -, hlt, ht⟩ := exists_seq_strictMono_tendsto a
  refine le_antisymm ?_ (iSup₂_le fun b hb => w927027 C measurableSet_Iic measurableSet_Iio
    fun x hx => Set.mem_Iio.2 (lt_of_le_of_lt hx (by linarith)))
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto hlt ht, C.w644102 fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (by linarith [hlt n]) (by simp)
end Line

variable {K : Type} [Field K] {M : w322504.{0} K} {e φ : M.tov747052.w775052}

theorem w003185 {a : K} (ha : a ≠ 0) (φ : M.tov747052.w775052) : v825352 (a • φ) = v825352 φ := by
  refine le_antisymm (v747052.Sub.w245241 a φ (⊤ : M.Sub Unit)) ?_
  have h := v747052.Sub.w245241 a⁻¹ (a • φ) (⊤ : M.Sub Unit)
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h

theorem w568678 {J : Type} {π : J → M.tov747052.w775052} (top : ⨆ j, v825352 (π j) = ⊤)
    {u v : M.tov747052.w775052}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← w305339, v825352, ← top, w322504.w989222]
  simp [← w613999, sub_mul, h, w305339]

theorem w211116 {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot]
    {ψ : α → M.tov747052.w775052} (lim : Tendsto (fun n => w322504.v857391 (φ - ψ n)) l (𝓝 0))
    (h : ∀ n, S.v945542 (ψ n) ≤ T) : S.v945542 φ ≤ T := by
  refine w322504.w372272 (T := fun n => v825352 (φ - ψ n)) (by simpa only [w832570] using lim)
    (.of_forall fun n => (add_sub_cancel (ψ n) φ ▸ v747052.Sub.w588601 (ψ n) (φ - ψ n) S).trans
      (sup_le_sup (h n) (w291878 _ _)))

theorem w839227 (he : e * e = e) (h₁ : Stab φ (v825352 e)) (h₂ : Stab φ (v825352 (1 - e))) :
    Commute e φ := by
  have a := (w210015 he).1 ((w613999 φ e).trans_le h₁)
  have b := (w210015 (IsIdempotentElem.one_sub he)).1 ((w613999 φ (1 - e)).trans_le h₂)
  calc e * φ = e * (φ * e) + (φ * (1 - e) - (1 - e) * (φ * (1 - e))) := by noncomm_ring
    _ = φ * e := by rw [b, sub_self, add_zero, a]

theorem w286705 (h : Commute e φ) : Stab φ (v825352 e) := by
  show (v825352 e).v945542 φ ≤ v825352 e
  rw [← w613999, ← h.eq]
  exact w675749 e φ

theorem w457093 (C : w420018 ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) :
    Stab φ (C.cell E) := by
  refine w524770 (P := fun E => Stab φ (C.cell E)) Ici Iic
    (by rw [Stab, C.w476128]; exact (v747052.Sub.w257148 φ).le)
    (by rw [Stab, C.w600719]; exact le_top)
    (fun E hE h => by rw [Stab, C.w644102 hE, w322504.w989222]; exact iSup_mono h)
    (fun E hE h => by
      rw [Stab, C.w067334 hE]
      exact le_iInf fun n => (v747052.Sub.w316784 φ (iInf_le _ n)).trans (h n)) hE

end w357961.w560388.w043537
