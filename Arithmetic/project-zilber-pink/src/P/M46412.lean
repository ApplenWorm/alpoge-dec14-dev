module
public import P.M20245
public import P.M94501
public import P.M63388
public import P.M43611
public import P.M31442
public import P.M68529
public import P.M87397
public import P.M80470

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w837589
variable {w : w178017 L} {sc : w816080} {g : w566519} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]

def v388482 {c c₁ : ℕ} (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) (hcc : c₁ ≤ c) (hY : 0 ≤ sc.Y)
    (w813904 : 1 ≤ g.β * sc.T) (hT : 1 ≤ sc.T) : w646399 w sc g c₁ σ₀ σ₁ w743383 w700772 N w340002 :=
  { w696289 with
    w725041 := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 hcc) (pow_nonneg hY _))
      (w696289.w725041 γ).1, (w696289.w725041 γ).2⟩
    w868008 := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hcc) (Nat.cast_nonneg _)) w696289.w868008.1,
      w696289.w868008.2⟩ }

def v310850 {c c₁ : ℕ} {w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002} {hcc : c₁ ≤ c} {hY : 0 ≤ sc.Y}
    {w813904 : 1 ≤ g.β * sc.T} {hT : 1 ≤ sc.T} {F : Finset (𝓞 L)} (w250134 : w124944 (v388482 w696289 hcc hY w813904 hT) F) :
    w124944 w696289 F :=
  { w250134 with }

end w837589

theorem w381272 (hH : w416668 L) : w555471 L := by
  classical
  obtain ⟨c₁, hc₁⟩ := w222373 hH
  refine ⟨max c₁ 1000, ?_⟩
  intro w sc g w080981 σ₀ σ₁ _ _ _ _ w743383 w700772 _ _ _ _ N _ w340002 _ w696289 p hpT lo hi w691213 hlh w785646 w502249 w054873 u u' hu hu'
    w382363 w319582 V₀ V₀' w846249 w276190 w036344 w932815 x x' hx hx'
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w971392 : sc.T ^ (max c₁ 1000) ≤ g.β := w080981.1.2.2.2.1
  have w369552 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ w857782 (by omega)) w971392
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w971392
  have w320978 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w597482 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := v052466.w987056 sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.w694196 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  obtain ⟨w253246⟩ := hc₁ w sc g (w178017.w451918.mono w (le_max_left _ _) w080981) σ₀ σ₁ w743383 w700772 N w340002
    (w837589.v388482 w696289 (le_max_left _ _) w597482 w320978 w857782) {w696289.τ • u, w696289.τ • u'} Finset.card_le_two
  let w250134 : w124944 w696289 {w696289.τ • u, w696289.τ • u'} := w837589.v310850 w253246
  clear hc₁ hH
  have w056032 : sc.T ^ 60 ≤ (w250134.k : ℝ) := by rw [w250134.hk]; exact Nat.le_ceil _
  have w053627 : 2 ≤ w250134.k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ w857782 (by norm_num)
    have : (2 : ℝ) ≤ w250134.k := by linarith
    exact_mod_cast this
  have w210116 : ∀ v, w696289.τ • u ≠ ((w250134.cN v : ℤ) : 𝓞 L) := fun v h => w250134.w937919 v (h ▸ by simp)
  have w131549 : ∀ v, w696289.τ • u' ≠ ((w250134.cN v : ℤ) : 𝓞 L) := fun v h => w250134.w937919 v (h ▸ by simp)
  have w154330 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w110546 := w250134.w414014 u w210116 (w382363.trans w154330) V₀ w846249 w036344 x hx
  have w469865 := w250134.w414014 u' w131549 (w319582.trans w154330) V₀' w276190 w932815 x' hx'
  have w479898 : ∀ a : 𝓞 L, (∀ v, a ≠ ((w250134.cN v : ℤ) : 𝓞 L)) → w250134.D.w932892 (algebraMap (𝓞 L) L a, 1) := by
    intro a ha
    refine ⟨by simp [Prod.ext_iff], fun v w573381 => ha v ?_⟩
    have w783849 : w250134.D.g v 0 0 = 1 := by rw [w250134.hg]; simp [toF, w025540]
    have w254759 : w250134.D.g v 0 1 = -algebraMap (𝓞 L) L ((w250134.cN v : ℤ) : 𝓞 L) := by rw [w250134.hg]; simp [toF, w025540]
    simp only [w904492.v999155.v957874] at w573381
    rw [w783849, w254759] at w573381
    have h2 : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L ((w250134.cN v : ℤ) : 𝓞 L) := by linear_combination w573381
    exact FaithfulSMul.algebraMap_injective (𝓞 L) L h2
  have w391890 : w696289.τ • u - w696289.τ • u' ∈ p.1.v113605 := by
    rw [Pair.v113605, RingHom.mem_ker, map_sub, hu, hu', sub_zero]
  obtain ⟨w914363, w102215⟩ : ∃ w914363 : ℕ, w914363 = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have w967713 : 1 ≤ g.β / sc.T ^ 10 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ w857782 (by norm_num)) w369552
  have w075476 : g.β / sc.T ^ 10 ≤ w914363 := w102215 ▸ Nat.le_ceil _
  have w936469 : (w914363 : ℝ) ≤ g.β / sc.T ^ 10 + 1 := w102215 ▸ (Nat.ceil_lt_add_one (by linarith only [w967713])).le
  have w146431 : 1 ≤ w914363 := by
    have : (1 : ℝ) ≤ w914363 := by linarith only [w075476, w967713]
    exact_mod_cast this
  have w596599 := v640539.w299969 (w.w683382 p) (w.res p) w250134.D w053627 (R₀ := w696289.R₀) (fun v => (w250134.hR v).le) w146431 w391890
    (w479898 _ w210116) (w479898 _ w131549)
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.prop.ne_zero⟩
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.prop⟩
  have w482482 : ∀ n : ℤ, w696289.τ • (n : 𝓞 L) = n := fun n =>
    map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) w696289.τ) n
  have w436637 : ∀ n : ℤ, p.1.ι (n : 𝓞 L) = n := fun n => map_intCast _ _
  let ul : ZMod (p.1.P : ℕ) → 𝓞 L := fun v => (((v.val : ℕ) : ℤ) : 𝓞 L)
  have hul : Function.Injective fun v => p.1.ι (w696289.τ • ul v) := by
    intro v v' h
    simp only [ul] at h
    rw [w482482, w482482, w436637, w436637] at h
    push_cast at h
    have h' : algebraMap (ZMod (p.1.P : ℕ)) (w637941 p.1.P) v = algebraMap (ZMod (p.1.P : ℕ)) (w637941 p.1.P) v' := by
      rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val v', map_natCast, map_natCast]
      exact h
    exact (algebraMap (ZMod (p.1.P : ℕ)) (w637941 p.1.P)).injective h'
  have w705782 : ∀ v v', w696289.τ • ul v ≠ ((w250134.cN v' : ℤ) : 𝓞 L) := by
    intro v v' h
    rw [w482482] at h
    have h2 : (((v.val : ℕ) : ℤ) : L) = ((w250134.cN v' : ℤ) : L) := by
      have := congrArg (algebraMap (𝓞 L) L) h
      rwa [map_intCast, map_intCast] at this
    have h3 : ((v.val : ℕ) : ℤ) = w250134.cN v' := by exact_mod_cast h2
    have := (w250134.w802241 v').2
    omega
  have w328393 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
    intro v
    have h2 : (v.val : ℝ) ≤ sc.T := le_trans (by exact_mod_cast (ZMod.val_lt v).le) hpT
    have h3 : sc.T ≤ sc.T ^ 62 := le_self_pow₀ w857782 (by norm_num)
    show NumberField.house ((((v.val : ℕ) : ℤ) : 𝓞 L) : L) ≤ _
    generalize v.val = m at h2 ⊢
    rw [show ((((m : ℕ) : ℤ) : 𝓞 L) : L) = (((m : ℕ) : ℤ) : L) from map_intCast (algebraMap (𝓞 L) L) _,
      NumberField.house_intCast]
    calc _ = (m : ℝ) := by simp
      _ ≤ sc.T ^ 62 := h2.trans h3
  have w069565 : ∀ v, v780494 (fun o => w.w623945 1 (w.w425505 1 w696289.X (fun o => ul v * w.w623945 1 (w696289.U (.inr w696289.j)) o)) o ≠
      w.w623945 1 w696289.X o + ul v * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤ (sc.T ^ 901)⁻¹ :=
    fun v => w837589.w574418 w696289 (le_max_right _ _) hpT (ZMod.val_lt v).le
  have hC : (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) ≤ sc.T := by rw [ZMod.card]; exact hpT
  have w759996 : hi / lo ≤ (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) * (1 - 1 / sc.T) := by
    rw [ZMod.card]; exact w502249
  have w230038 := w885772 w250134 (le_max_right _ _) w080981 p hC ul hul w705782 w328393 w069565 w691213 hlh w785646 w054873 w759996 0 w914363
  have w167635 : (p.1.ι (w696289.τ • ul 0) : OnePoint (w637941 p.1.P)) = (p.1.ι (w696289.τ • u) : OnePoint (w637941 p.1.P)) := by
    rw [hu]; simp [ul, w482482, w436637]
  rw [w167635] at w230038
  have w546219 : (w696289.R₀ : ℝ) ≤ 3 * g.β * sc.T ^ 6 := by
    have w847779 : 0 ≤ w696289.w056814 := le_trans (by linarith) w696289.w163821
    have h0 : 0 ≤ 2 * w696289.w056814 * sc.T ^ 4 := by positivity
    have h1 : (w696289.R₀ : ℝ) ≤ 2 * w696289.w056814 * sc.T ^ 4 + 5 := by
      unfold w646399.R₀
      push_cast
      have := Nat.ceil_lt_add_one h0
      linarith
    have h2 : 2 * w696289.w056814 * sc.T ^ 4 ≤ 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 := by
      gcongr
      exact w696289.w288613
    have h3 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ w857782 (by norm_num)
    have h4 : sc.T ^ 6 ≤ g.β * sc.T ^ 6 := le_mul_of_one_le_left (by positivity) w195375
    have h5 : 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 = 2 * (g.β * sc.T ^ 6) := by ring
    linarith
  have hnum := w837589.w139149 hT w369552 w056032 w075476 w936469 (Nat.cast_nonneg _) w546219
    ((w.res p).w914768 _ _ _) w230038
  have w546082 : dist ((w.v485645 p).v885041 ((w250134.k : ℝ≥0)⁻¹ • (w250134.D.v565840.v892529 (((w696289.τ • u : 𝓞 L) : L), 1)).w219048))
      ((w.v485645 p).v885041 ((w250134.k : ℝ≥0)⁻¹ • (w250134.D.v565840.v892529 (((w696289.τ • u' : 𝓞 L) : L), 1)).w219048)) ≤
      √(4 * (8 * w914363 * w696289.R₀ + 4 * (w696289.R₀ + 1) *
        (w.res p).v166931 w250134.D.v565840 (p.1.ι (w696289.τ • u) : OnePoint (w637941 p.1.P)) w914363 / (w914363 * w250134.k) + 20 * (w696289.R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt w596599)
  have e1 : dist ((w.v485645 p).v885041 (w696289.w056814.toNNReal • x))
      ((w.v485645 p).v885041 ((w250134.k : ℝ≥0)⁻¹ • (w250134.D.v565840.v892529 (((w696289.τ • u : 𝓞 L) : L), 1)).w219048)) ≤ g.β / sc.T ^ 9 :=
    (w357961.w877358.w995829 (w.v485645 p) _ _).trans ((dist_comm _ _).le.trans w110546)
  have e2 : dist ((w.v485645 p).v885041 ((w250134.k : ℝ≥0)⁻¹ • (w250134.D.v565840.v892529 (((w696289.τ • u' : 𝓞 L) : L), 1)).w219048))
      ((w.v485645 p).v885041 (w696289.w056814.toNNReal • x')) ≤ g.β / sc.T ^ 9 :=
    (w357961.w877358.w995829 (w.v485645 p) _ _).trans w469865
  calc dist ((w.v485645 p).v885041 (w696289.w056814.toNNReal • x)) ((w.v485645 p).v885041 (w696289.w056814.toNNReal • x'))
      ≤ dist ((w.v485645 p).v885041 (w696289.w056814.toNNReal • x))
          ((w.v485645 p).v885041 ((w250134.k : ℝ≥0)⁻¹ • (w250134.D.v565840.v892529 (((w696289.τ • u : 𝓞 L) : L), 1)).w219048)) +
        dist ((w.v485645 p).v885041 ((w250134.k : ℝ≥0)⁻¹ • (w250134.D.v565840.v892529 (((w696289.τ • u : 𝓞 L) : L), 1)).w219048))
          ((w.v485645 p).v885041 ((w250134.k : ℝ≥0)⁻¹ • (w250134.D.v565840.v892529 (((w696289.τ • u' : 𝓞 L) : L), 1)).w219048)) +
        dist ((w.v485645 p).v885041 ((w250134.k : ℝ≥0)⁻¹ • (w250134.D.v565840.v892529 (((w696289.τ • u' : 𝓞 L) : L), 1)).w219048))
          ((w.v485645 p).v885041 (w696289.w056814.toNNReal • x')) := dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by linarith

end w883580.Field.v690086
