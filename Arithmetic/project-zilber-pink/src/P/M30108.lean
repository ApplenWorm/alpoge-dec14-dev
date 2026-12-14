module
public import P.M64671
public import P.M98421
import P.M59993
import P.M43906
import P.M87564
import P.M92071
import P.M78575
import P.M25131
import P.M91008
import P.M00286
import P.M95894

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w019716
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {ω : v052466} {n : ℕ} {T w139207 w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {w501155 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L}
  {cN : Fin k → ℤ} {D : w904492.v999155 w.W.M k}

open Classical in
theorem w523516 (hI : w450954 w ω n T w139207 w838590 τ w453407 ε e₁ R B j w501155 b k V cN D) (h3 : 3 * τ ≤ w453407)
    {P : Nat.Primes} (w572634 : P ∈ ω.S) (w730869 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (w515585 : w.w356504 P n τ w730869 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (w580464 : ∀ v, dist (w.v040221 P (D.z v)) (w.v886128.v896483 P n b
      (w026286 w730869 (none, w501155) (some (.inr j), w501155) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : 𝓞 L) (hu : ∀ v, w.w293067 P 1 (w501155 • u - ((cN v : ℤ) : 𝓞 L)) ≠ 0)
    {t : ℝ} (w038255 : 1 ≤ t) (ht : t ≤ w139207) {Θ : Type} [Fintype Θ] (Z : w131897 → Θ) (w512847 : w369767 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : v780494 (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ w453407 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (w257781 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, w704569 (V (some γ)) Z)
    (E₁ : w.w555175 (k + 1)) (w806276 : ∀ v : Fin k, E₁.w858857 v.castSucc = w025540 ((cN v : ℤ) : 𝓞 L))
    (w833849 : E₁.w858857 (Fin.last k) = w025540 (w501155 • u)) (w967998 : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.v040221 P (E₁.z (Fin.last k))) (t.toNNReal • w851296 (w.A.res P) Z) ≤ 3)
    (w800715 : ∀ hP : P ∈ w.w467740, ∀ nd : Fin (k + 1) → OnePoint (w637941 P), Function.Injective nd →
      (∀ v, w546321 (w.ι P hP) (E₁.w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ (z : OnePoint (w637941 P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.v040221 P (E₁.z v)) → ∀ (s : OnePoint (w637941 P)) (p : L × L), p ≠ 0 →
        w225675 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ w225675 ((E₁.h w.W.mass).v892529 p) ^ 2 + 1) :
    2 * k * w609311 n b j w501155 A₀ t - w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      w225675 ((E₁.h w.W.mass).v892529 (0, 1)) ^ 2 - w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P w572634
  have hP : P ∈ w.w467740 := hI.hω (Finset.mem_coe.2 w572634)
  have hk := hI.hk
  have hT := hI.hT
  have w532320 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w551961 := hI.hτ
  have w727537 := hI.w727537
  have w354103 : 0 ≤ w139207 := by linarith only [hI.w342570]
  have w404670 : 0 ≤ T := by linarith only [hT]
  have w515693 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have w869689 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have w906234 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [w869689, mul_comm]
    exact hI.hcard
  have w045394 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.w884369 P w572634)⟩
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (w580464 ⟨0, by omega⟩)
  obtain ⟨κ', hκ'⟩ : ∃ κ' : σ₀ ⊕ σ₁ → Θ → 𝓞 L, ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ' γ (Z o) :=
    ⟨fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0, fun γ hγ o => by
      have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
      simp only [dif_pos h]
      exact hA γ hγ _ _ h.choose_spec.symm⟩
  obtain ⟨s, hs, E', w374251, -, -, w322763, w876472, w949861, w671926⟩ :=
    w882915 w hP h7 n j w501155 b hI.heq hI.hb V w730869 w515585 u Z κ (τ' := w453407 / 3) hκ A₀ κ' hκ'
  obtain ⟨w114542, w515400, w910025⟩ : ∃ w114542 : ℤ, ((w114542 : ℤ) : ZMod ((P : ℕ) ^ 1)) = w.w293067 P 1 (w501155 • u) ∧
      v780494 (fun o => w798301 E' ((none : Option (σ₀ ⊕ σ₁)), w501155) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)
        (some w114542) o ≠ w.w293067 P n (w501155 • κ (Z o))) ≤ 2 * τ + w453407 / 3 := by
    rcases Nat.eq_zero_or_pos n with w143865 | hn1
    · subst w143865
      refine ⟨((w.w293067 P 1 (w501155 • u)).val : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · have hsub : Subsingleton (ZMod ((P : ℕ) ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
        have hz : ∀ o, ¬ (w798301 E' ((none : Option (σ₀ ⊕ σ₁)), w501155) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)
            (some (((w.w293067 P 1 (w501155 • u)).val : ℕ) : ℤ)) o ≠ w.w293067 P 0 (w501155 • κ (Z o))) :=
          fun o h => h (Subsingleton.elim _ _)
        have h0 : v780494 (fun o => w798301 E' ((none : Option (σ₀ ⊕ σ₁)), w501155)
            ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) (some (((w.w293067 P 1 (w501155 • u)).val : ℕ) : ℤ)) o ≠
              w.w293067 P 0 (w501155 • κ (Z o))) = 0 := by
          unfold v780494
          simp only [hz, Set.setOf_false, MeasureTheory.measureReal_empty]
        rw [h0]
        linarith only [w551961, w727537]
    · refine ⟨s, ?_, w876472⟩
      rw [← w.w680422 hP (j := 1) (n := n) hn1 (w501155 • u), ← hs, map_intCast]
  have w401429 : ∀ v, ((w114542 : ℤ) : ZMod (P : ℕ)) ≠ ((cN v : ℤ) : ZMod (P : ℕ)) := by
    intro v h
    apply hu v
    rw [map_sub, ← w515400, w.w061684 hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (w114542 - cN v) (P : ℕ)).1 (by push_cast; rw [h, sub_self])
  set w982008 : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with w070265
  have w376249 : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : w982008.card = k := by
    rw [w070265, Finset.card_image_of_injective _ w376249]
    simp
  have w814082 : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ w982008 := by simp [w070265]
  have w007240 : w702647 (P : ℕ) (some w114542) = ((w114542 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := rfl
  have w287571 : ∀ v, ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ≠ w702647 (P : ℕ) (some w114542) := by
    intro v h
    rw [w007240] at h
    exact w401429 v (OnePoint.coe_injective h).symm
  have w279405 : w702647 (P : ℕ) (some w114542) ∉ w982008 := by
    rw [w070265, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact w287571 v h
  have w050955 : ((none : Option (σ₀ ⊕ σ₁)), w501155) ∉ w999247 A₀ w501155 := by simp [w999247]
  have w500573 : ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) ∉ w999247 A₀ w501155 := by simp [w999247, w257781]
  have w501310 : 2 * τ + w453407 / 3 ≤ w453407 := by linarith only [h3]
  have w916862 : ∀ α ∈ w999247 A₀ w501155, v780494 (fun o => E' α o ≠ (fun (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ =>
      α.1.elim (w.w293067 P n (α.2 • κ θ)) fun γ => w.w293067 P n (α.2 • κ' γ θ)) α (Z o)) ≤ w453407 := by
    rintro ⟨w317976, w321127⟩ hα
    simp only [w999247, Finset.mem_union, Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨τ'', w813094, rfl, rfl⟩
    · exact (w671926 γ hγ w321127).trans w727537
    · exact (w949861 τ'' w813094).trans w501310
  obtain ⟨hcong, hnorm, -, -⟩ := w970150 (w.sys P h7) b w982008 (i := ((none : Option (σ₀ ⊕ σ₁)), w501155))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)) w.w012600 (by linarith only [hT]) (hI.hn P w572634)
    (by simp) w906234 hI.hb hI.w536209 w045394 hI.hint w814082 (by rw [hNcard]; exact hk)
    (by rw [hNcard]; exact hI.w328243) (by linarith only [hI.w342570]) E' w374251
  set x := w839212 (w.sys P h7) n b E' ((none : Option (σ₀ ⊕ σ₁)), w501155)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) with w099048
  have w541321 := w079727 (w.sys P h7) b w982008 (i := ((none : Option (σ₀ ⊕ σ₁)), w501155))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)) w.w012600 (by linarith only [hT]) (hI.hn P w572634) (by simp) w906234
    hI.hb hI.w536209 w045394 hI.hint w814082 (by rw [hNcard]; exact hk) (by rw [hNcard]; exact hI.w328243)
    (le_trans w551961 w727537) hI.w052836 E' w374251 (some w114542) w279405 Z w512847 hΘ (w999247 A₀ w501155) w050955 w500573
    (fun θ => w.w293067 P n (w501155 • κ θ)) (fun α θ => α.1.elim (w.w293067 P n (α.2 • κ θ)) fun γ => w.w293067 P n (α.2 • κ' γ θ))
    (w910025.trans w501310) w916862 t.toNNReal (by rw [Real.coe_toNNReal _ (by linarith only [w038255])]; exact ht)
  have w814908 := w541321 OnePoint.infty
  rw [hNcard, w270952 w.w012600 b j w501155 hI.hb w045394 hI.heq (fun m μ => (hI.hint m μ).1) A₀
    (by linarith only [w038255] : (0 : ℝ) ≤ t)] at w814908
  have hx0 : w225675 (x 0) ≤ w139207 * T := by
    have hF : (fun o α => w026286 E' ((none : Option (σ₀ ⊕ σ₁)), w501155)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => E' α o := by
      funext o α
      simp [w026286]
    have h1 := Cone.w555798 (w.sys P h7) hI.hb (ϱ := w139207.toNNReal) (F := fun o α => E' α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le w354103).2 (hI.w536209 α 0 μ)) w374251
    have w961844 : x 0 = Cone.v896483 (w.sys P h7) n b fun o α => E' α o := by
      rw [w099048, w839212, hF]
    rw [w961844]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ w354103]
    refine mul_le_mul_of_nonneg_left ?_ w354103
    have w011886 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul w906234 (hI.hn P w572634) w011886 w404670
      _ = T := Real.sqrt_mul_self w404670
  have hxs : ∀ s, w225675 (x s) ≤ w139207 * T := by
    intro s
    have e : w225675 (x s) = w225675 (x 0) :=
      (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have w471654 : ∀ u, w225675 (w072395 x u) ≤ w139207 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [w072395, OnePoint.elim_infty]; rw [w225675, dist_self]; positivity
    | coe a => exact hxs _
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (w637941 P) := w357961.w080701.v343061 (P : ℕ)
  let nd : Fin k → OnePoint (w637941 P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  let w994582 : Fin (k + 1) → OnePoint (w637941 P) := fun v => Fin.lastCases (ρ (w702647 (P : ℕ) (some w114542))) nd v
  have hnd : Function.Injective nd := ρ.injective.comp w376249
  have w218794 : ∀ v, nd v ≠ ρ (w702647 (P : ℕ) (some w114542)) := fun v h => w287571 v (ρ.injective h)
  have w131948 : Function.Injective w994582 := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [w994582, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (w218794 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [w994582, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (w218794 u)
      | cast u' => simp only [w994582, Fin.lastCases_castSucc] at h; rw [hnd h]
  have hN : Finset.univ.image nd = w982008.map ρ := by
    rw [w070265, Finset.map_eq_image, Finset.image_image]
    rfl
  have w986768 : Finset.univ.image w994582 = (insert (w702647 (P : ℕ) (some w114542)) w982008).map ρ := by
    rw [Finset.map_insert, ← hN]
    ext r
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', w994582,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    tauto
  have w872460 : ∀ c : ℤ, w546321 (w.ι P hP) (w025540 ((c : ℤ) : 𝓞 L))
      (w904492.v749107 (ρ ((c : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) = 0 := by
    intro c
    simp [ρ, w357961.w080701.v343061, w546321, w904492.v749107, w025540]
  have hPK : ((P : ℕ) : w637941 P) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (P : ℕ)) (w637941 P)), ZMod.natCast_self, map_zero]
  have hι : w.ι P hP (w501155 • u) = ((w114542 : ℤ) : w637941 P) := by
    rw [w.w850014 P hP, ← w.w191849 hP 1 (w501155 • u), ← w515400, ← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]
    push_cast
    simp [hPK]
  have w394177 : w546321 (w.ι P hP) (w025540 (w501155 • u)) (w904492.v749107 (ρ (w702647 (P : ℕ) (some w114542)))) = 0 := by
    simp [ρ, w357961.w080701.v343061, w546321, w904492.v749107, w025540, w702647, hι]
  set w873567 := w156064.w270636 w cN D hI.hg hI.hfin (by omega) with w815441
  have w091229 : ∀ v, w546321 (w.ι P hP) (w873567.w858857 v) (w904492.v749107 (nd v)) = 0 := fun v => w872460 (cN v)
  have w342630 : ∀ v, w546321 (w.ι P hP) (E₁.w858857 v) (w904492.v749107 (w994582 v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [w833849]; simp only [w994582, Fin.lastCases_last]; exact w394177
    | cast v => rw [w806276 v]; simp only [w994582, Fin.lastCases_castSucc]; exact w872460 (cN v)
  let w595411 : OnePoint (w637941 P) → (w.A.res P).M.F := Function.extend nd (fun v => w.v040221 P (D.z v)) 0
  have w201816 : ∀ v, w595411 (nd v) = w.v040221 P (w873567.z v) := fun v => hnd.extend_apply _ _ _
  let w111714 : OnePoint (w637941 P) → (w.A.res P).M.F := Function.extend w994582 (fun v => w.v040221 P (E₁.z v)) 0
  have w332046 : ∀ v, w111714 (w994582 v) = w.v040221 P (E₁.z v) := fun v => w131948.extend_apply _ _ _
  have w663368 : w225675 (D.v565840.v892529 (0, 1)) ^ 2 ≤ w225675 (w926984 (P : ℕ) (Finset.univ.image nd) w595411 (ρ OnePoint.infty)) ^ 2 :=
    (w232938 w ω hI.hω w873567).1 P hP nd hnd w091229 w595411 w201816 (ρ OnePoint.infty) (0, 1) (by simp)
  have w192683 := w800715 hP w994582 w131948 w342630 w111714 w332046 (ρ OnePoint.infty) (0, 1) (by simp)
  set F₁ := t.toNNReal • w851296 (w.core P).W' Z with w573513
  let w665339 : OnePoint (w637941 P) → (w.A.res P).M.F := fun r => (w.core P).v133105 (w072395 x (Function.invFun ρ r))
  let w650887 : OnePoint (w637941 P) → (w.A.res P).M.F := fun r =>
    (w.core P).v133105 (Function.update (w072395 x) (w702647 (P : ℕ) (some w114542)) F₁ (Function.invFun ρ r))
  have w166765 : ∀ v, w665339 (nd v) = (w.core P).v133105 (x (cN v)) := by
    intro v
    simp only [w665339, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).v133105 (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have w980400 : ∀ v, dist (w.v040221 P (D.z v)) (w665339 (nd v)) ≤ e₁ := by
    intro v
    have e : (w.core P).v133105 (x (cN v)) = w.v886128.v896483 P n b (w026286 E' ((none : Option (σ₀ ⊕ σ₁)), w501155)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) (cN v : ZMod ((P : ℕ) ^ n))) := by
      rw [w883580.w178017.w220655 w.v886128 P h7]
      rfl
    rw [w166765, e, w322763]
    exact w580464 v
  have w997178 : ∀ v, w650887 (w994582 v.castSucc) = w665339 (nd v) := by
    intro v
    simp only [w650887, w665339, w994582, Fin.lastCases_castSucc, nd]
    rw [Function.leftInverse_invFun ρ.injective, Function.update_of_ne (w287571 v)]
  have hF₁ : (w.core P).v133105 F₁ = t.toNNReal • w851296 (w.A.res P) Z := by
    rw [w573513, Core.w460046, Core.w740514 _ w512847.1]
  have w600512 : dist (w926984 (P : ℕ) (Finset.univ.image nd) w595411 (ρ OnePoint.infty))
      (w926984 (P : ℕ) (Finset.univ.image nd) w665339 (ρ OnePoint.infty)) ≤ k * e₁ := by
    refine (w228926 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hnd h]
    calc ∑ v, dist (w595411 (nd v)) (w665339 (nd v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [w201816]; exact w980400 v
      _ = k * e₁ := by simp
  have w143579 : dist (w926984 (P : ℕ) (Finset.univ.image w994582) w111714 (ρ OnePoint.infty))
      (w926984 (P : ℕ) (Finset.univ.image w994582) w650887 (ρ OnePoint.infty)) ≤ k * e₁ + 3 := by
    refine (w228926 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => w131948 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (w111714 (w994582 v.castSucc)) (w650887 (w994582 v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [w332046, w997178, w967998]; exact w980400 v
        _ = k * e₁ := by simp
    · rw [w332046]
      simp only [w650887, w994582, Fin.lastCases_last]
      rw [Function.leftInverse_invFun ρ.injective, Function.update_self, hF₁]
      exact hy
  have w979556 : w225675 (v812354 (P : ℕ) w982008 (w072395 x) OnePoint.infty) =
      w225675 (w926984 (P : ℕ) (Finset.univ.image nd) w665339 (ρ OnePoint.infty)) := by
    rw [hN]
    have hhom : w926984 (P : ℕ) (w982008.map ρ) w665339 (ρ OnePoint.infty) = (w.core P).v133105
        (w926984 (P : ℕ) (w982008.map ρ) (fun r => w072395 x (Function.invFun ρ r)) (ρ OnePoint.infty)) :=
      w761758 (P : ℕ) (w982008.map ρ) _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).w553964 Unit)
    rw [hhom, ((w.core P).w870966 _ 0).2]
    rfl
  have w505694 : w225675 (v812354 (P : ℕ) (insert (w702647 (P : ℕ) (some w114542)) w982008)
      (Function.update (w072395 x) (w702647 (P : ℕ) (some w114542)) F₁) OnePoint.infty) =
      w225675 (w926984 (P : ℕ) (Finset.univ.image w994582) w650887 (ρ OnePoint.infty)) := by
    rw [w986768]
    have hhom : w926984 (P : ℕ) ((insert (w702647 (P : ℕ) (some w114542)) w982008).map ρ) w650887 (ρ OnePoint.infty) =
        (w.core P).v133105 (w926984 (P : ℕ) ((insert (w702647 (P : ℕ) (some w114542)) w982008).map ρ)
          (fun r => Function.update (w072395 x) (w702647 (P : ℕ) (some w114542)) F₁ (Function.invFun ρ r))
          (ρ OnePoint.infty)) :=
      w761758 (P : ℕ) _ _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).w553964 Unit)
    rw [hhom, ((w.core P).w870966 _ 0).2]
    rfl
  have w523757 : w357961.w080701.H Z ≤ 2 * T := by
    refine (w340130 w512847.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (by exact_mod_cast h0) hΘ).trans (by rw [Real.log_exp])
  have w941848 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
  have w820503 : w225675 F₁ ≤ t * T := by
    rw [w573513, w889675, Real.coe_toNNReal _ (by linarith only [w038255])]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [w038255])
    calc w225675 (w851296 (w.core P).W' Z) = √(w225675 (w851296 (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (w603083 _)).symm
      _ = √(w357961.w080701.H Z) := by rw [w761826 w512847.1]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt w523757
      _ ≤ T := w941848
  have w659073 : w225675 (v812354 (P : ℕ) w982008 (w072395 x) OnePoint.infty) ≤ k * (w139207 * T) := by
    refine (w642899.w931272 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => w471654 u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have w643214 : w225675 (v812354 (P : ℕ) (insert (w702647 (P : ℕ) (some w114542)) w982008)
      (Function.update (w072395 x) (w702647 (P : ℕ) (some w114542)) F₁) OnePoint.infty) ≤ k * (w139207 * T) + t * T := by
    refine (w642899.w931272 _ _ _).trans ?_
    rw [Finset.sum_insert w279405, Function.update_self, add_comm]
    refine add_le_add ?_ w820503
    refine (Finset.sum_le_card_nsmul w982008 _ (w139207 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact w279405 hu)]; exact w471654 u
    · rw [hNcard, nsmul_eq_mul]
  rw [w979556, w505694] at w814908
  rw [w979556] at w659073
  rw [w505694] at w643214
  set A := w225675 (w926984 (P : ℕ) (Finset.univ.image w994582) w111714 (ρ OnePoint.infty)) with hA
  set A' := w225675 (w926984 (P : ℕ) (Finset.univ.image w994582) w650887 (ρ OnePoint.infty)) with hA'
  set B₀ := w225675 (w926984 (P : ℕ) (Finset.univ.image nd) w595411 (ρ OnePoint.infty)) with hB₀
  set B' := w225675 (w926984 (P : ℕ) (Finset.univ.image nd) w665339 (ρ OnePoint.infty)) with hB'
  have w732227 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (w926984 (P : ℕ) (Finset.univ.image w994582) w650887 (ρ OnePoint.infty))
      (w926984 (P : ℕ) (Finset.univ.image w994582) w111714 (ρ OnePoint.infty)) 0
    rw [dist_comm] at w143579
    simp only [hA, hA', w225675] at this ⊢
    linarith
  have w808111 : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (w926984 (P : ℕ) (Finset.univ.image nd) w595411 (ρ OnePoint.infty))
      (w926984 (P : ℕ) (Finset.univ.image nd) w665339 (ρ OnePoint.infty)) 0
    simp only [hB₀, hB', w225675] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by linarith only [w532320]
  have hQ : 0 ≤ w139207 * T := by positivity
  have w091560 : (k : ℝ) * (w139207 * T) + t * T ≤ 2 * k * (w139207 * T) := by
    have : t * T ≤ w139207 * T := mul_le_mul_of_nonneg_right ht w404670
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have w410885 := w642899.w219931 (w603083 _) (w603083 _) (by positivity) w732227 w643214
  have w402263 := w642899.w999189 (w603083 _) w808111 w659073 (by positivity)
  have h1 : 2 * ((k : ℝ) * (w139207 * T) + t * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (w139207 * T) := by
    have := mul_le_mul w091560 hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (w139207 * T) := by
    have w618193 : w139207 ≤ w139207 * T := by nlinarith only [hT, hI.w342570]
    have : e₁ * e₁ ≤ (e₁ + 3) * (w139207 * T) := mul_le_mul (by linarith) (hI.he₁.trans w618193) he₀ (by linarith)
    have w053627 : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this w053627]
  have w977972 : 2 * ((k : ℝ) * (w139207 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (w139207 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (w139207 * T) ≤ k ^ 2 * (e₁ + 3) * (w139207 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (w139207 * T))
      linarith only [this]
    linarith only [this]
  have w719449 : 0 ≤ 10 * w139207 ^ 2 * T := by positivity
  have w382981 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (w139207 * T) := by positivity
  unfold w522369
  linarith only [w192683, w663368, w410885, w402263, w814908, h1, h2', w977972, w719449, w382981]

end w883580.Field.v690086.w019716
