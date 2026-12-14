module

public import P.M83083
public import P.M95133
public import P.M91504
public import P.M69489
public import P.M84813
public import P.M89834
public import P.M90102
public import P.M68071
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w595988.w986353
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w870882 (E : w541013 L) (F : E.w168529) (o : w131897) (c : E.w.D) :
    (F.X.X 0 o c).val = F.S.Ω * (F.X.V o c).val + (F.X.w110366 o c).val := by
  have w911548 : (F.X.w110366 o c).val < F.S.Ω := ZMod.val_lt _
  have hV : (F.X.V o c).val < F.S.w211167 := ZMod.val_lt _
  have hlt : F.S.Ω * (F.X.V o c).val + (F.X.w110366 o c).val < F.S.N 0 := by
    rw [v349236.w785909.w923560.w410180]
    nlinarith
  have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.w110366 o c).val : ℕ) : ZMod (F.S.N 0)) := by
    simp [v349236.w785909.w673210.X, v349236.w785909.w673210.w627666, v349236.w785909.w673210.T,
      v349236.w785909.w524161]
  rw [hX, ZMod.val_natCast_of_lt hlt]

theorem w416981 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      w530770 (E.S.v040221 F.B) (E.S.v040221 (w851296 E.w.W F.X.V)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k', c₁, h₁⟩ := w920300.w541013.w922576 (L := L) 6 k
  obtain ⟨c₂, h₂⟩ := w920300.w541013.w033484 (L := L) 6
  obtain ⟨c₃, h₃⟩ := w750220 (L := L)
  refine ⟨k', max c₁ (max c₂ c₃), fun E hE F hR => ?_⟩
  have w400209 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w238992 : E.v364617 c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w303042 : E.v364617 c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨-, -, -, hVn, -, -⟩ := h₃ E w303042 F
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w023235 : w369767 (v908891 F.X.w110366 F.X.V) := by
    let f : w778835 E.w.D F.S.Ω × w778835 E.w.D F.S.w211167 × ((j : Fin F.S.r) → w778835 E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → w778835 E.w.D F.S.w245590) →+ w778835 E.w.D F.S.Ω × w778835 E.w.D F.S.w211167 :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact w369767.comp F.X.w405995 (w904530 f hf)
  have hV : w369767 F.X.V := (w250976.mp w023235).2.1
  have w966046 : w369767 (F.X.X 0) := by
    have h := F.X.w536483 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → w778835 E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → w778835 E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → w778835 E.w.D F.S.w245590) →+
        w778835 E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => w778835 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => w778835 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => w778835 E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact w369767.comp h (w904530 g hg)
  have : NeZero (E.P ^ F.r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ F.r ∣ F.S.Ω := by
    unfold v349236.w785909.w923560.Ω
    rw [F.w451127, F.r_eq]
    exact dvd_mul_right _ _
  have w286259 : ((F.S.Ω : ℕ) : ZMod (E.P ^ F.r)) = 0 := (CharP.cast_eq_zero_iff (ZMod (E.P ^ F.r)) _ _).2 hdvd
  have hres : ∀ o, E.v163401 F.r (F.X.X 0) o = E.v163401 F.r F.X.w110366 o := fun o => by
    funext j
    rw [w605544.w007417, w605544.w007417, w870882 E F o j]
    push_cast
    rw [w286259, zero_mul, zero_add]
  have w736808 : w369767 (fun ω => ((fun _ : Unit => E.v163401 F.r (F.X.X 0) ω), F.X.V ω)) := by
    have h0 : w369767 (v908891 (E.v163401 F.r F.X.w110366) F.X.V) :=
      w605544.w162601 E F.r hdvd F.X.w110366 F.X.V w023235
    let f : w778835 E.w.D (E.P ^ F.r) × w778835 E.w.D F.S.w211167 →+ (Unit → w778835 E.w.D (E.P ^ F.r)) × w778835 E.w.D F.S.w211167 :=
      { toFun := fun p => (fun _ => p.1, p.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y => ⟨(y.1 (), y.2), Prod.ext (funext fun _ => rfl) rfl⟩
    have e : (fun ω => ((fun _ : Unit => E.v163401 F.r (F.X.X 0) ω), F.X.V ω)) =
        fun ω => f (v908891 (E.v163401 F.r F.X.w110366) F.X.V ω) := by
      funext ω
      rw [hres ω]
      rfl
    rw [e]
    exact w369767.comp h0 (w904530 f hf)
  have w513829 : E.w295295 (fun _ : Unit => F.X.X 0) := by
    let g : w778835 E.w.D (F.S.N 0) →+ (Unit → w778835 E.w.D (F.S.N 0)) :=
      { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := fun y => ⟨y (), funext fun _ => rfl⟩
    exact w369767.comp w966046 (w904530 g hg)
  have w463900 : Real.log (Fintype.card (w778835 E.w.D F.S.w211167)) ≤ E.Z ^ 6 := by
    rw [← w881223 E F.X.V hV]
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (w603083 _) hVn 2
  have w313712 : (Fintype.card Unit : ℝ) ≤ E.Z ^ 6 := by
    rw [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ w081952
  have hT := h₂ E w238992 (ν := Unit) (μ := Unit) F.m (fun _ => E.w740982 F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => w778835 E.w.D F.S.w211167) (fun _ => F.X.V) (fun _ => 0) (fun _ => 1) w313712 w313712
    (fun _ => F.w988617) (fun _ => w966046) (fun _ => hV) (fun _ => w463900) (fun _ => zero_le_one) (fun _ => le_rfl)
  rw [Finset.univ_unique, w703576.w068635, w703576.w068635, w903466.zero_smul',
    one_smul, w903466.w305512] at hT
  have w683842 : v050344 F.X.V (w851296 E.w.W F.X.V) := w866599 hV.1
  have hm : (F.m : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.w206267) F.w713121
  have hr : (F.r : ℝ) ≤ E.Z ^ 3 :=
    le_trans (le_trans (by exact_mod_cast F.r_le) F.w713121) (le_self_pow₀ w081952 (by norm_num))
  have w671357 : w225675 (w851296 E.w.W F.X.V) ≤ E.Z ^ 6 := hVn.trans (pow_le_pow_right₀ w081952 (by norm_num))
  have hpr : ∀ i : Unit, v780494 (fun ω => (fun _ : Unit => E.v163401 F.r (F.X.X 0)) i ω ≠
      E.v163401 F.r ((fun _ : Unit => F.X.X 0) i) ω) ≤ E.sc.τ / 8 := fun _ => by
    have h0 : (fun ω => E.v163401 F.r (F.X.X 0) ω ≠ E.v163401 F.r (F.X.X 0) ω) = fun _ => False :=
      funext fun ω => by simp
    show v780494 (fun ω => E.v163401 F.r (F.X.X 0) ω ≠ E.v163401 F.r (F.X.X 0) ω) ≤ E.sc.τ / 8
    rw [h0]
    have hp0 : v780494 (fun _ : w131897 => False) = 0 := by simp [v780494]
    rw [hp0]
    exact div_nonneg E.sc.w282656.le (by norm_num)
  have h := h₁ E w400209 (ν := Unit) F.m F.r (fun _ => E.w740982 F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0)
    (fun _ => E.v163401 F.r (F.X.X 0)) F.X.V (w851296 E.w.W F.X.V) w313712 hm hr (fun _ => F.w988617) (fun _ => hR)
    (fun _ => F.side 0 (Nat.zero_le _)) w513829 w736808 hpr hT w671357 w683842
  have hs : E.w158919 (fun _ : Unit => E.w740982 F.v) (fun _ => F.S.N 0) (fun _ => F.X.X 0) = F.B := by
    unfold w541013.w158919
    rw [Finset.univ_unique, w703576.w068635]
    rfl
  rwa [hs] at h

end w920300.w541013.w595988.w986353

end
