module
public import P.M07311
public import P.M79920
public import P.M29720
public import P.M90443
public import P.M93060
public import P.M56492
public import P.M22073
public import P.M26039
public import P.M07097
public import P.M77223
public import P.M62551
public import P.M03228

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w762723 {K : Type} [CommRing K] (ι : 𝓞 L →+* K) (v : ℕ) :
    w837720 K !![1, ((v : ℕ) : ℤ); 0, 1] = (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map ι := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w837720]

private theorem w782422 (v : ℕ) :
    toF (𝔽 := L) (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      w837720 L !![1, ((v : ℕ) : ℤ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w837720, toF]

theorem w473238 (w : w178017 L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.w467740) {k : ℕ} (hk : 3 ≤ k)
    (w967363 : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (w464893 : 2 * l < P)
    (w740289 : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : w131897 → w778835 w.D q₀} {Y : w131897 → w778835 w.D q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.W.M.F}
    (hy : ∀ E : w131897 → ZMod ((P : ℕ) ^ 1), w.w625872 P 1 τ E (w.w623945 β X) →
      dist (w.v040221 P y) (w.v886128.w173384 P (fun μ => f μ / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.W.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → w328301) (hg : ∀ v : Fin k, w205776 (g v) X = w.w425505 β X fun o => -((v : ℕ) : 𝓞 L) * w.w623945 β Y o)
    (E : w.w555175 k) (w081051 : ∀ v, E.z v = g v • z) (w109029 : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {R : ℕ} (w120792 : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (w926297 : ∀ E' : w904492.v999155 (w.A.res P).M k, E.w540751 (w.w526876 P hP) E' →
      dist (w.v040221 P ((E.h w.W.mass).v892529 (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).v892529 (((Q : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.v040221 P ((E.h w.W.mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : w637941 P), ((1 : ℤ) : w637941 P))) ≤ 1)
    {E₁ E₂ : w131897 → ZMod ((P : ℕ) ^ 1)} (hE : w369767 (v908891 E₁ E₂))
    (w441161 : ∀ v : ℕ, v < k → w.w625872 P 1 τ (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (w.w623945 β (w.w425505 β X fun o => -(v : 𝓞 L) * w.w623945 β Y o))) :
    dist (w.v040221 P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.v892529 (((Q : ℤ) : L), ((1 : ℤ) : L))).w219048))
        (w.v886128.w173384 P (fun μ => w734125 k f μ / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E₁) ⊞₂
          w.v886128.w173384 P (fun μ => (f μ - w734125 k f μ) / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, w530770 (E.z v) (E.v565840.v892529 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) -
          w225675 (E.v892529 (((Q : ℤ) : L), ((1 : ℤ) : L))) ^ 2 ≤
        k * (2 * (∫ μ, (w734125 k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  have w762900 : ∀ x : w.W.M.F, w.v040221 P x = (w.res (w.w526876 P hP)).w420401 x := fun x => by
    simp only [w178017.v040221, dif_pos hP]; rfl

  have w321818 : ∀ (t : ℝ≥0) (x : w.W.M.F), w.v040221 P (t • x) = t • w.v040221 P x := fun t x => by
    rw [w762900, w762900]; exact (w.res (w.w526876 P hP)).w817772 t x
  have w170123 : ∀ x : w.W.M.F, w.v040221 P x.w219048 = (w.v040221 P x).w219048 := fun x => by
    rw [w762900, w762900]; exact (w.res (w.w526876 P hP)).w767305 x
  have w615970 : ∀ x x' : w.W.M.F, dist (w.v040221 P x) (w.v040221 P x') ≤ dist x x' := fun x x' => by
    rw [w762900, w762900]; exact (w.res (w.w526876 P hP)).w429674 x x'
  have w442215 : ∀ x x' : w.W.M.F, w530770 x x' ≤ w530770 (w.v040221 P x) (w.v040221 P x') := fun x x' => by
    rw [w762900, w762900]; exact (w.res (w.w526876 P hP)).w191662 x x'
  have w583311 : ∀ x : w.W.M.F, w225675 (w.v040221 P x) = w225675 x := fun x => by
    rw [w762900]; exact ((w.res (w.w526876 P hP)).w194888 x).2
  set c := w.v886128.core P
  set D := w.v886128.digits P
  set F : ℝ → ℝ≥0 := v036057 P f with w517647
  have w743437 : w357961.w560388.v383305 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.w012600.1 P
  have w308160 : (0 : ℝ) < l := by linarith
  have w712936 : ((l.toNNReal : ℝ≥0) : ℝ) = l := Real.coe_toNNReal _ w308160.le
  have w444788 : ∀ μ, F μ ≤ f μ := fun μ => Set.indicator_le_self _ _ μ
  have w115941 : Measurable F := w873038 w743437 hfm
  have w948087 : ∀ μ, (F μ : ℝ) ≤ l := fun μ => le_trans (by exact_mod_cast w444788 μ) (hfl μ)
  have w486742 : ∀ μ, 0 ≤ μ → (F μ : ℝ) ≤ μ := fun μ h => le_trans (by exact_mod_cast w444788 μ) (hfμ μ h)
  have hFs : ∀ μ, F μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ h =>
    hsupp μ fun h0 => h (le_antisymm (h0 ▸ w444788 μ) bot_le)
  have w172889 : ∀ μ, F μ ≤ l.toNNReal := fun μ => by
    rw [← NNReal.coe_le_coe, w712936]; exact w948087 μ
  have w190408 : w485894 (P : ℕ) F := w871100 w115941 w172889
  have w971338 : w485894 (P : ℕ) (w734125 k F) :=
    w871100 (w625221 k w115941) fun μ => le_trans (w858781 k F μ) (w172889 μ)
  have w518737 : w485894 (P : ℕ) (F - w734125 k F) :=
    w871100 (w115941.sub (w625221 k w115941)) fun μ => le_trans tsub_le_self (w172889 μ)
  set e₁ : w131897 → ZMod (P : ℕ) := fun ω => w117678 (P : ℕ) 0 (E₁ ω) - (Q : ZMod (P : ℕ)) * w117678 (P : ℕ) 0 (E₂ ω)
  set e₂ : w131897 → ZMod (P : ℕ) := w117678 (P : ℕ) 0 ∘ E₂
  have hd : w369767 (v908891 (w117678 (P : ℕ) 0 ∘ E₁) e₂) := w024589 hE
  have he : w369767 (v908891 e₁ e₂) := w440379 hd _
  have hint' : ∀ v, w904492.w327685 (w.v040221 P (E.z v)) R := fun v => by
    rw [w762900]; exact (w.res (w.w526876 P hP)).w584141 (w120792 v ▸ E.int v)
  set E' : w904492.v999155 (w.A.res P).M k :=
    v645675.w480057 (v645675.w224038 (w637941 P) (P : ℕ) w967363) (fun v => w.v040221 P (E.z v)) R hint'
  have w418967 : E.w540751 (w.w526876 P hP) E' := by
    refine ⟨fun v => ?_, fun v => w762900 _, funext fun v => (w120792 v).symm⟩
    show w837720 (w637941 P) !![1, ((v : ℕ) : ℤ); 0, 1] = (E.w858857 v).map (w.w526876 P hP).1.ι
    rw [w109029 v]
    exact w762723 _ v
  have w575656 : ∀ v, E'.g v = w837720 _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  obtain ⟨w298011, w247319⟩ := w926297 E' w418967
  have hloc : ∀ v : ℕ, Loc (w.w623945 β (w.w425505 β X fun o => -(v : 𝓞 L) * w.w623945 β Y o)) := fun v =>
    (hX.v908891 hY).comp (fun x : w778835 w.D q₀ × w778835 w.D q' =>
      w136914 (w.v072991 β) (w251105 (w.v072991 β) x.1 (-(v : 𝓞 L) * w136914 (w.v072991 β) x.2)))
  have w525928 : ∀ v : Fin k, dist (E'.z v) (c.v133105 (D.w173384 F fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) ≤
      l * f₀ + 2 := by
    intro v
    set w035300 : w131897 → ZMod ((P : ℕ) ^ 1) := fun o => E₁ o - ((Q + (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o
    have w878389 := w441161 v v.2
    have w445272 : (fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω) = w117678 (P : ℕ) 0 ∘ w035300 := by
      funext ω
      simp only [e₁, e₂, w035300, Function.comp, w389690]
      push_cast
      ring
    have w959747 : w369767 (w117678 (P : ℕ) 0 ∘ w035300) := w143573 w878389.1
    have w791314 : w.w625872 P 1 τ (w205776 (g v)⁻¹ w035300) (w.w623945 β X) := by
      have h1 := w878389.w205776 (hloc v) (g v)⁻¹
      have h2 : w205776 (g v)⁻¹ (w.w623945 β (w.w425505 β X fun o => -((v : ℕ) : 𝓞 L) * w.w623945 β Y o)) = w.w623945 β X := by
        rw [← hg v]
        funext ω
        simp only [w205776, w178017.w623945, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def,
          Equiv.symm_symm, Equiv.symm_apply_apply]
      rwa [h2] at h1
    have w789783 : w.v886128.w173384 P f (w117678 (P : ℕ) 0 ∘ w205776 (g v)⁻¹ w035300) =
        l.toNNReal • w.v886128.w173384 P (fun μ => f μ / l.toNNReal) (w117678 (P : ℕ) 0 ∘ w205776 (g v)⁻¹ w035300) := by
      have hU : w369767 (w117678 (P : ℕ) 0 ∘ w205776 (g v)⁻¹ w035300) := w143573 w791314.1
      unfold w883580.w178017.w173384
      rw [w489255, D.smul w190408 hU, c.w460046, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [w445272]
    show dist (w.v040221 P (E.z v)) (w.v886128.w173384 P f (w117678 (P : ℕ) 0 ∘ w035300)) ≤ l * f₀ + 2
    rw [w081051 v]
    rw [w.w504450 P hP (g v) z w190408 w959747]
    calc dist (w.v040221 P z) (w.v886128.w173384 P f (w117678 (P : ℕ) 0 ∘ w205776 (g v)⁻¹ w035300))
        ≤ dist (w.v040221 P z) (w.v040221 P (l.toNNReal • y)) +
            dist (w.v040221 P (l.toNNReal • y)) (w.v886128.w173384 P f (w117678 (P : ℕ) 0 ∘ w205776 (g v)⁻¹ w035300)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · exact le_trans (w615970 z _) hz
          · rw [w321818, w789783]
            refine (le_of_eq (w903466.v039638 ..)).trans ?_
            rw [w712936]
            exact mul_le_mul_of_nonneg_left (hy _ w791314) w308160.le
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := w095661 w743437 hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s => w.v040221 P ((E.h w.W.mass).v892529 (((s : ℤ) : L), ((1 : ℤ) : L)))
    with w730680
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).v892529 (((Q : ℤ) : w637941 P), 1)) ≤ 1 := by
    simpa [h] using w298011
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).v892529 (((-((v : ℕ) : ℤ) : ℤ) : w637941 P), 1)) ≤ 1 := fun v => by
    simpa [h] using w247319 v
  obtain ⟨hA, hB⟩ := w247189 c D hk w967363 w190408 hl hδ w948087 w486742 hFs hf2 w740289 he (fun v => E'.z v) E' rfl
    w575656 w525928 (Q : ℤ) h hQ' hv'
  have hoff : E.w932892 (((Q : ℤ) : L), ((1 : ℤ) : L)) := by
    refine v645675.w114461 E.tov999155 (fun v => ?_) (Q := (Q : ℤ)) (fun v => ?_)
    · rw [E.cast v, w109029 v]
      exact w782422 v
    · have : (0 : ℤ) < (Q : ℤ) + ((v : ℕ) : ℤ) := by omega
      exact_mod_cast this.ne'
  have w122311 : w.v040221 P (E.v892529 (((Q : ℤ) : L), ((1 : ℤ) : L))) = h Q := by
    simp only [h]
    rw [show (E.h w.W.mass) = E.v565840 from rfl, w904492.v999155.w775319 _ hoff]
  have w721042 : w369767 E₁ := w812984 hE
  have w315701 : w369767 E₂ := w949131 hE
  refine ⟨?_, ?_⟩
  · have w996371 : (Q : ℤ) ∈ insert (Q : ℤ) ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
      Finset.mem_insert_self _ _
    have hA1 := hA (Q : ℤ) w996371
    have w430034 : (fun ω => e₁ ω + (((Q : ℤ) : ℤ) : ZMod (P : ℕ)) * e₂ ω) = w117678 (P : ℕ) 0 ∘ E₁ := by
      funext ω
      simp only [e₁, e₂, Function.comp, Int.cast_natCast]
      ring
    rw [w430034] at hA1
    set T' := c.v133105 (D.w173384 (w734125 k F) (w117678 (P : ℕ) 0 ∘ E₁) ⊞₂ D.w173384 (F - w734125 k F) e₂) with w430161
    have hc1 : v036057 (P : ℕ) (w734125 k f) = w734125 k F := by
      simp only [F, v036057, w630868]
    have w009678 : v036057 (P : ℕ) (fun μ => f μ - w734125 k f μ) = F - w734125 k F := by
      funext μ
      simp only [F, v036057, w630868, Pi.sub_apply]
      by_cases hμ : μ ∈ w357961.w560388.v383305 (P : ℕ)
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    have hT : w.v886128.w173384 P (fun μ => w734125 k f μ / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E₁) ⊞₂
        w.v886128.w173384 P (fun μ => (f μ - w734125 k f μ) / l.toNNReal) (w117678 (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold w883580.w178017.w173384
      rw [w489255, w489255, hc1, w009678, D.smul w971338 (w143573 w721042), D.smul w518737 (w143573 w315701), c.w460046,
        c.w460046, w430161, c.w046540, w903466.w658576]
    have : c.W'.IsDense := c.dense
    have w850081 : T'.v463997 = 0 := by
      rw [w430161, (c.w823708 _).2]
      exact w521195.v463997 (w357961.w560388.v362312.w797064 (D.w228972 w971338) (D.w228972 w518737) hd)
    have w983692 : (l.toNNReal⁻¹ • T').v463997 = 0 := by
      rw [w560912.w064075, w850081, mul_zero]
    have w749115 : w357961.v296260 ((w.A.res P).M.Sub Unit) = 1 := by
      rw [w322504.w948958]
      exact (w.A.res P).mass
    erw [hT]
    rw [w170123, w321818, w122311]
    have w532320 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have w911238 : l.toNNReal ≠ 0 := by simp; linarith
    have w387345 : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).w219048) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (w473092 w749115 _ w983692).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [w387345]; erw [w903466.v039638]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by
          gcongr
          exact hA1
      _ ≤ f₀ + 4 / l := by
          have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          rw [NNReal.coe_inv, NNReal.coe_mul, w712936, NNReal.coe_natCast]
          rw [inv_mul_le_iff₀ (by positivity)]
          have : k * l * (f₀ + 4 / l) = k * l * f₀ + 4 * k := by field_simp
          rw [this]
          nlinarith
  · have hint := w395089 w743437 k hfm hfl hsupp w464893
    have hB' := hB
    rw [hint] at hB'
    have hsum : ∑ v, w530770 (E.z v) (E.v565840.v892529 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) ≤
        ∑ v : Fin k, w530770 (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      Finset.sum_le_sum fun v _ => by
        show _ ≤ w530770 (w.v040221 P (E.z v)) (w.v040221 P ((E.h w.W.mass).v892529 _))
        exact w442215 _ _
    have w254702 : w225675 (E.v892529 (((Q : ℤ) : L), ((1 : ℤ) : L))) = w225675 (h Q) := by
      rw [← w122311, w583311]
    have w633072 : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    have w347809 : ∑ v : Fin k, w530770 (E'.z v) (h (-((v : ℕ) : ℤ))) - w225675 (h Q) ^ 2 ≤
        k * (2 * (∫ μ, (w734125 k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) := hB'
    rw [w254702]
    linarith

end w883580.Field.v690086
