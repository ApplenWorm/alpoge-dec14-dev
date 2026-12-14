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
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨⟨f x, h, x, rfl⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.2.1⟩

theorem v267083 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [w084826]
  exact .iUnion fun k => hm k

theorem w253046 (ν : Measure X) [IsFiniteMeasure ν] (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) :=
  summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => by
    rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
    exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [w694147 L] (C : w420018 X L)

theorem w927027 {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.w872841 hE hF h.eventuallyLE

theorem w431800 {J : Type} [Countable J] {E : J → Set X} (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  rcases isEmpty_or_nonempty J with _ | _
  · rw [Set.iUnion_of_empty, iSup_of_empty, C.w476128]
  · obtain ⟨g, hg⟩ := exists_surjective_nat J
    rw [← hg.iUnion_comp, ← hg.iSup_comp]
    exact C.w644102 fun n => hE (g n)

theorem w111619 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  refine le_antisymm ?_ (iSup₂_le fun k hk => w927027 C (hm k) (v267083 hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  rw [w084826, w431800 C fun k => hm _]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem w589904 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.w600719] using (w111619 C hm hc Set.univ).symm

theorem w798268 (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have w766448 := v267083 hm hc
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t h =>
    w927027 C (w766448 _) (w766448 _) (Set.preimage_mono h)
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = C.cell Set.univ := by
    rw [C.w600719, ← top_le_iff, ← w589904 C hm hc]
    exact iSup_le fun k => le_iSup_of_le {k} (by rw [Finset.coe_singleton])
  have lim := (w694147.w446637 mono).const_sub (C.ν.real Set.univ)
  rw [top, C.w950659 _ .univ, sub_self] at lim
  exact lim.congr fun s => by rw [C.w950659 _ (w766448 _), C.w950659 _ (w766448 _).compl, measureReal_compl (w766448 _)]
end w334822

theorem w524770 {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have gen : Real.measurableSpace = .generateFrom (Set.range Set.Ici) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)
  have both : ∀ E, MeasurableSet[.generateFrom (Set.range Set.Ici)] E → P E ∧ P Eᶜ := fun E hE => by
    induction E, hE using MeasurableSpace.generateFrom_induction with
    | hC E mem _ =>
      obtain ⟨a, rfl⟩ := mem
      obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
      refine ⟨Ici a, ?_⟩
      rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim]
      exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic _
    | empty => exact ⟨empty, Set.compl_empty ▸ univ⟩
    | compl E _ h => exact ⟨h.2, (compl_compl E).symm ▸ h.1⟩
    | iUnion E hE h =>
      have w766448 : ∀ n, MeasurableSet (E n) := fun n => gen.ge _ (hE n)
      refine ⟨iUnion E w766448 fun n => (h n).1, ?_⟩
      rw [Set.compl_iUnion]
      exact iInter _ (fun n => (w766448 n).compl) fun n => (h n).2
  exact (both E (gen.le _ hE)).1

section Line
variable {L : Type*} [w694147 L]

theorem w721708 {C C' : w420018 ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E :=
  w524770 (P := fun E => C.cell E = C'.cell E) Ici Iic (by rw [C.w476128, C'.w476128])
    (by rw [C.w600719, C'.w600719])
    (fun E hE h => by rw [C.w644102 hE, C'.w644102 hE, iSup_congr h])
    (fun E hE h => by rw [C.w067334 hE, C'.w067334 hE, iInf_congr h]) hE

theorem w426544 (C : w420018 ℝ L) (a : ℝ) : C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  refine le_antisymm ?_ (iSup₂_le fun b hb => w927027 C measurableSet_Iic measurableSet_Iio
    (Set.Iic_subset_Iio.2 (neg_lt.1 hb)))
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim, C.w644102 fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (neg_lt_neg (lt n)) (by rw [neg_neg])
end Line

variable {K : Type} [Field K] {M : w322504.{0} K} {e φ : M.tov747052.w775052}

theorem w003185 {a : K} (ha : a ≠ 0) (φ : M.tov747052.w775052) : v825352 (a • φ) = v825352 φ :=
  le_antisymm (v747052.Sub.w245241 a φ ⊤)
    ((congrArg v825352 (inv_smul_smul₀ ha φ)).ge.trans (v747052.Sub.w245241 a⁻¹ (a • φ) ⊤))

theorem w568678 {J : Type} {π : J → M.tov747052.w775052} (top : ⨆ j, v825352 (π j) = ⊤) {u v : M.tov747052.w775052}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← w305339, v825352, ← top, w322504.w989222]
  exact iSup_eq_bot.2 fun j => by rw [← w613999, sub_mul, h, sub_self, w305339]

theorem w211116 {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot] {ψ : α → M.tov747052.w775052}
    (lim : Tendsto (fun n => w322504.v857391 (φ - ψ n)) l (𝓝 0)) (h : ∀ n, S.v945542 (ψ n) ≤ T) : S.v945542 φ ≤ T := by
  refine w322504.w372272 (T := fun n => v825352 (φ - ψ n)) lim (.of_forall fun n => ?_)
  conv_lhs => rw [← add_sub_cancel (ψ n) φ]
  exact (v747052.Sub.w588601 _ _ S).trans (sup_le_sup (h n) (w291878 _ S))

theorem w839227 (he : e * e = e) (h₁ : Stab φ (v825352 e)) (h₂ : Stab φ (v825352 (1 - e))) : Commute e φ := by
  have image : e * (φ * e) = φ * e := (w210015 he).1 ((w613999 φ e).trans_le h₁)
  have kernel : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (w210015 (IsIdempotentElem.one_sub he)).1 ((w613999 φ _).trans_le h₂)
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, image, sub_eq_zero] at kernel
  exact kernel

theorem w286705 (h : Commute e φ) : Stab φ (v825352 e) := by
  rw [Stab, ← w613999, ← h.eq]
  exact w675749 e φ

theorem w457093 (C : w420018 ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) : Stab φ (C.cell E) := by
  refine w524770 (P := fun E => Stab φ (C.cell E)) Ici Iic ?_ ?_ (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.w476128]
    exact (v747052.Sub.w257148 φ).le
  · rw [C.w600719]
    exact le_top
  · rw [C.w644102 hE, Stab, w322504.w989222]
    exact iSup_mono h
  · rw [C.w067334 hE]
    exact le_iInf fun n => (v747052.Sub.w316784 φ (iInf_le _ n)).trans (h n)

end w357961.w560388.w043537
