module

public import P.M67877

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace w357961.w075803.w261963
open w080701 (v558972 v724479)
open w150153

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem w144128 (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : w131897 → σ → ℤ, Loc F ∧ (w682678.map F = Measure.pi fun α => w842384 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : w131897, ω (v558972 (Q b α) (idx (b, α))) = ω' (v558972 (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let w123075 := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let w937960 : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (w822444 (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p => hQ _ _) w937960).comp (w080701.w546029
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (w123075 α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), w609340 hE, fun b α ω ω' h => ?_⟩
  have w945340 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = w123075 α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : w131897, ((((w123075 α).symm fun b => v724479 (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      v724479 (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((w123075 α).apply_symm_apply fun b => v724479 (Q b α) (idx (b, α)) ω) b
    exact (w945340 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [v724479, h]

theorem w196662 {Z : σ → w131897 → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : w354531, ∀ b α, ∀ h : w354531,
      (∀ ω, (g⁻¹ * h * g : w354531).1 ω (v558972 (Q b α) (idx (b, α))) = ω (v558972 (Q b α) (idx (b, α)))) →
      w682678.real {ω | ¬ Z α ω ≡ w205776 h (Z α) ω [ZMOD Q b α]} ≤
        2 * w514042 (w682678.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => w842384 (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := w144128 hQ hc idx
  have w957407 : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (w080701.Loc.v361912 l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := w274642 lF w957407
  rw [hF, w215416] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set w757149 : w131897 → Prop := fun ω => w205776 g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with w373821
  have w040552 : Loc w757149 := ((lF.w205776 g).v908891 w957407).comp fun v => v.1 ≠ v.2
  have w926297 : ∀ ω, ¬ w757149 ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ w205776 h (Z α) ω [ZMOD Q b α]} ⊆ {ω | w757149 ω} ∪ {ω | w205776 h w757149 ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((w926297 ω h₁).symm.trans ((hres b α _ _ ?_).trans (w926297 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have w399197 : w682678.real {ω | w205776 h w757149 ω} = w682678.real {ω | w757149 ω} := w080701.w428642 h w040552
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [w399197, two_mul]
  exact add_le_add hg hg

theorem w413590 {R : w913560} {Z : σ → w453644} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.w733192 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set w675311, w913560.w686907 H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.v341837 (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset v642603 := fun b i => Finset.univ.image fun α => v558972 (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    w196662 (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (w913560.w045432.v305283 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

end w357961.w075803.w261963
