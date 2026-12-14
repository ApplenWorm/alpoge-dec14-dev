module

public import P.M61676

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace w357961.w075803.w150153
open w080701 (v558972 v724479)

theorem w822444 {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)] (hq : ∀ p, 2 ≤ q p)
    (idx : π ↪ ℕ) : w369767 fun ω p => v724479 (q p) (idx p) ω := by
  have h₁ : ∀ p, w369767 (v724479 (q p) (idx p)) := fun p =>
    (w080701.w834876.1 (w080701.w750216 (hq p) (σ := Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine w080701.w834876.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj : Function.Injective fun p => v558972 (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind : iIndepFun (fun (n : v642603) (ω : w131897) => ω n) w682678 :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a : ℕ) : ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [v780494, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg w682678 ?_) h)
  ext ω
  simp [v724479]

theorem w609340 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : w131897 → ∀ α, ZMod (q α)} (h : w369767 E) :
    w682678.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => w842384 (q α) := by
  have := fun α => w772196 (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (w208564 l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, w738360 (Set.finite_Ico _ _), hc]
  by_cases w660186 : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (w660186 α).1 (w660186 α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [w660186]
  · obtain ⟨α, hα⟩ := not_forall.1 w660186
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (w683382 : σ → ι) (c : κ → ι) {Q : κ → ℕ}

theorem w144128 (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : w131897 → σ → ℤ, Loc F ∧ (w682678.map F = Measure.pi fun α => w842384 (∏ b with c b = w683382 α, Q b : ℕ)) ∧
      ∀ b α, w683382 α = c b → ∀ ω ω' : w131897, ω (v558972 (Q b) (idx (b, α))) = ω' (v558972 (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = w683382 α, Q b = ∏ b : {b // c b = w683382 α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = w683382 α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let w123075 := fun α => ZMod.prodEquivPi (fun b : {b // c b = w683382 α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let w937960 : (Σ α, {b // c b = w683382 α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (w822444 (fun p : Σ α, {b // c b = w683382 α} => Q p.2) (fun p => hQ _) w937960).comp (w080701.w546029
    ((Equiv.piCurry fun α (b : {b // c b = w683382 α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (w123075 α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), w609340 hE, fun b α hb ω ω' h => ?_⟩
  have w945340 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = w123075 α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = w683382 α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : w131897, ((((w123075 α).symm fun b => v724479 (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      v724479 (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((w123075 α).apply_symm_apply fun b => v724479 (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (w945340 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [v724479, h]

theorem w196662 {Z : σ → w131897 → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : w354531, ∀ b α, w683382 α = c b → ∀ h : w354531,
      (∀ ω, (g⁻¹ * h * g : w354531).1 ω (v558972 (Q b) (idx (b, α))) = ω (v558972 (Q b) (idx (b, α)))) →
      w682678.real {ω | ¬ Z α ω ≡ w205776 h (Z α) ω [ZMOD Q b]} ≤
        2 * w514042 (w682678.map fun ω α => Z α ω % (∏ b with c b = w683382 α, Q b : ℕ))
          (Measure.pi fun α => w842384 (∏ b with c b = w683382 α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := w144128 w683382 c hQ hc idx
  have w957407 : Loc fun ω α => Z α ω % (∏ b with c b = w683382 α, Q b : ℕ) :=
    (w080701.Loc.v361912 l).comp fun x α => x α % (∏ b with c b = w683382 α, Q b : ℕ)
  obtain ⟨g, hg⟩ := w274642 lF w957407
  rw [hF, w215416] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set w757149 : w131897 → Prop := fun ω => w205776 g F ω ≠ fun α => Z α ω % (∏ b with c b = w683382 α, Q b : ℕ) with w373821
  have w040552 : Loc w757149 := ((lF.w205776 g).v908891 w957407).comp fun v => v.1 ≠ v.2
  have w926297 : ∀ ω, ¬ w757149 ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ w205776 h (Z α) ω [ZMOD Q b]} ⊆ {ω | w757149 ω} ∪ {ω | w205776 h w757149 ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((w926297 ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (w926297 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have w399197 : w682678.real {ω | w205776 h w757149 ω} = w682678.real {ω | w757149 ω} := w080701.w428642 h w040552
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [w399197, two_mul]
  exact add_le_add hg hg

end w357961.w075803.w150153
