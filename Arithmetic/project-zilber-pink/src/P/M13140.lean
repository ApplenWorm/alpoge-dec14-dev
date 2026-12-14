module

public import P.M67877

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace w357961.w075803.w261963
open w080701 (v558972 v724479)
open w150153

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem w144128 (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ F : w131897 → σ → ℤ, Loc F ∧
      (w682678.map F = Measure.pi fun α => w842384 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : w131897,
        ω (v558972 (Q b α) (idx (b, α))) = ω' (v558972 (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun _ _ => NeZero.ne _⟩
  let e : ∀ α, ZMod (∏ b, Q b α) ≃+* ∀ b, ZMod (Q b α) := fun α =>
    ZMod.prodEquivPi _ (hc α)
  let E : w131897 → ∀ α, ZMod (∏ b, Q b α) := fun ω α =>
    (e α).symm fun b => v724479 (Q b α) (idx (b, α)) ω
  have hE : w369767 E := w080701.w063112.w523873
    (w822444 (π := κ × σ) _ (fun p => hQ p.1 p.2) idx)
    ⟨fun x α => (e α).symm fun b => x (b, α), fun c p => e p.2 (c p.2) p.1,
      fun x => by ext; simp, fun c => funext fun α => (e α).symm_apply_apply (c α)⟩
  refine ⟨fun ω α => ((E ω α).val : ℤ), hE.1.comp fun x α => ((x α).val : ℤ),
    w609340 hE, fun b α ω ω' hω => ?_⟩
  have hk : ∀ x : ZMod (∏ b, Q b α), ((x.val : ℤ) : ZMod (Q b α)) = e α x b := fun x => by
    have hd : Q b α ∣ ∏ b, Q b α := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
    rw [Int.cast_natCast, ZMod.natCast_val, ← ZMod.castHom_apply (h := hd)]
    exact congrArg (· x) (RingHom.ext_zmod _ ((Pi.evalRingHom _ b).comp (e α).toRingHom))
  rw [← ZMod.intCast_eq_intCast_iff, hk, hk]
  simp [E, v724479, hω]

theorem w196662 {Z : σ → w131897 → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : w354531, ∀ b α, ∀ h : w354531,
      (∀ ω, (g⁻¹ * h * g : w354531).1 ω (v558972 (Q b α) (idx (b, α))) =
        ω (v558972 (Q b α) (idx (b, α)))) →
      w682678.real {ω | ¬ Z α ω ≡ w205776 h (Z α) ω [ZMOD Q b α]} ≤
        2 * w514042 (w682678.map fun ω α => Z α ω % (∏ b, Q b α : ℕ))
          (Measure.pi fun α => w842384 (∏ b, Q b α : ℕ)) := by
  classical
  obtain ⟨F, hF, w451795, hres⟩ := w144128 hQ hc idx
  let w430761 : w131897 → σ → ℤ := fun ω α => Z α ω % (∏ b, Q b α : ℕ)
  have w749418 : Loc w430761 := by
    choose I hI using l
    exact ⟨Finset.univ.biUnion I, fun x y hxy => funext fun α =>
      congrArg (· % _) (hI α fun i hi => hxy i (by simpa using ⟨α, hi⟩))⟩
  obtain ⟨g, hg⟩ := w274642 hF w749418
  refine ⟨g, fun b α h hh => ?_⟩
  let A := {ω | w205776 g F ω ≠ w430761 ω}
  have hA : w682678.real A ≤ w514042 (w682678.map w430761) (Measure.pi fun α => w842384 (∏ b, Q b α : ℕ)) := by
    rw [w215416, ← w451795]; exact hg
  have hpre : w682678.real (h.1.symm ⁻¹' A) ≤ w682678.real A := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have := Measure.le_map_apply (w194019 h⁻¹).aemeasurable (μ := w682678) A
    rwa [w376822] at this
  have hd : ((Q b α : ℕ) : ℤ) ∣ ((∏ b, Q b α : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
  have hsub : {ω | ¬ Z α ω ≡ w205776 h (Z α) ω [ZMOD Q b α]} ⊆ A ∪ h.1.symm ⁻¹' A := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, A, Set.mem_ofPred_eq, not_or, not_not] at hn
    have h1 := congrFun hn.1 α
    have h2 := congrFun hn.2 α
    refine hω (((Int.mod_modEq _ _).symm.of_dvd hd).trans ?_)
    simp only [w205776, Function.comp_apply, w430761] at h1 h2 ⊢
    rw [← h1]
    have hn' := hh (g.1.symm (h.1.symm ω))
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hn'
    exact (hres b α _ _ hn').trans (h2 ▸ (Int.mod_modEq _ _).of_dvd hd)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

theorem w413590 {R : w913560} {Z : σ → w453644} (l : ∀ α i, Loc (Z α i))
    (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.w733192 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set w675311, w913560.w686907 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.v341837 (Q b α) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  have := fun i => w196662 (Q := fun b α => Q b α i) (fun α => l α i)
  choose! g hg using fun i (hi : _ ∧ _) => this i hi.1 hi.2 idx
  let I : κ → ℕ → Finset v642603 := fun b i =>
    Finset.univ.image fun α => v558972 (Q b α i) (idx (b, α))
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : w354531).1 ω m = ω m},
    ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · simp only [I, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro _ ⟨α, rfl⟩ α' he
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  · refine (hu.v305283 2).mono' (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hQ] with i hi
    exact hg i hi b α (h i) fun ω => hh i ω _ (by simp [I])

end w357961.w075803.w261963
