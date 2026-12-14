module
public import P.M64671
public import P.M98421
public import P.M62200
public import P.M72659
import P.M92071
import P.M78575
import P.M25131
import P.M91008
import P.M00286
import P.M62667
import P.M48652

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w651274
open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {ω : v052466} {n : ℕ} {T w139207 w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {w501155 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → w131897 → 𝓞 L}
  {cN : Fin k → ℤ} {D : w904492.v999155 w.W.M k}

open Classical in
theorem w685842 (hI : w450954 w ω n T w139207 w838590 τ w453407 ε e₁ R B j w501155 b k V cN D) (h3 : 3 * τ ≤ w453407)
    {P : Nat.Primes} (w572634 : P ∈ ω.S) (w730869 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n))
    (w515585 : w.w356504 P n τ w730869 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (w580464 : ∀ v, dist (w.v040221 P (D.z v)) (w.v886128.v896483 P n b
      (w026286 w730869 (none, w501155) (some (.inr j), w501155) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (w038255 : 1 ≤ t) (ht : t ≤ w139207) {Θ : Type} [Fintype Θ] (Z : w131897 → Θ) (w512847 : w369767 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : v780494 (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ w453407 / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (w257781 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, w704569 (V (some γ)) Z)
    (E₁ : w.w555175 (k + 1)) (w806276 : ∀ v : Fin k, E₁.w858857 v.castSucc = w025540 ((cN v : ℤ) : 𝓞 L))
    (w833849 : E₁.w858857 (Fin.last k) = w137816) (w967998 : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.v040221 P (E₁.z (Fin.last k))) (t.toNNReal • w851296 (w.A.res P) Z) ≤ 3)
    (w800715 : ∀ hP : P ∈ w.w467740, ∀ nd : Fin (k + 1) → OnePoint (w637941 P), Function.Injective nd →
      (∀ v, w546321 (w.ι P hP) (E₁.w858857 v) (w904492.v749107 (nd v)) = 0) → ∀ (z : OnePoint (w637941 P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.v040221 P (E₁.z v)) → ∀ (s : OnePoint (w637941 P)) (p : L × L), p ≠ 0 →
        w225675 (w926984 (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ w225675 ((E₁.h w.W.mass).v892529 p) ^ 2 + 1) :
    2 * k * w609311 n b j w501155 A₀ t - w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      w225675 ((E₁.h w.W.mass).v892529 (0, 1)) ^ 2 - w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have w140879 : P ∈ w.w467740 := hI.hω (Finset.mem_coe.2 w572634)
  have w134757 : 7 ≤ (P : ℕ) := ω.w899016 P w572634
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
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
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (w580464 ⟨0, by omega⟩)
  have w551961 := hI.hτ
  have w635407 : 0 ≤ w453407 := w551961.trans hI.w727537
  have w363802 : τ ≤ w453407 / 3 := by linarith only [h3]
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with w690713
  have w376249 : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have w874566 : N'.card = k := by
    rw [w690713, Finset.card_image_of_injective _ w376249]
    simp
  have w814082 : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ N' := by simp [w690713]
  have w045394 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.w884369 P w572634)⟩
  have w904687 : w369767 fun o (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => w730869 α o := by convert w515585.1
  obtain ⟨hcong, hnorm, -, -⟩ := w970150 (w.sys P w134757) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), w501155))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)) w.w012600 (by linarith only [hT]) (hI.hn P w572634)
    (by simp) w906234 hI.hb hI.w536209 w045394 hI.hint w814082 (by rw [w874566]; exact hk)
    (by rw [w874566]; exact hI.w328243) (by linarith only [hI.w342570]) w730869 w904687
  set x := w839212 (w.sys P w134757) n b w730869 ((none : Option (σ₀ ⊕ σ₁)), w501155)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) with w099048
  let f : σ₀ ⊕ σ₁ → Θ → 𝓞 L := fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0
  have hf : ∀ γ ∈ A₀, ∀ o, V (some γ) o = f γ (Z o) := by
    intro γ hγ o
    have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
    simp only [f]
    rw [dif_pos h]
    exact hA γ hγ o h.choose h.choose_spec.symm
  let w950458 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n) := fun α θ =>
    if α.1 = some (.inr j) then w.w293067 P n (α.2 • κ θ) else α.1.elim 0 fun γ => w.w293067 P n (α.2 • f γ θ)
  let w568087 : Θ → ZMod ((P : ℕ) ^ n) := fun θ => w.w293067 P n (w501155 • κ θ)
  have w550412 : ∀ τ'', v780494 (fun o => w730869 (some (.inr j), τ'') o ≠ w.w293067 P n (τ'' • κ (Z o))) ≤ w453407 := by
    intro τ''
    refine (w216057.w603546 (B := fun o => w730869 (some (.inr j), τ'') o ≠ w.w293067 P n (τ'' • V (some (.inr j)) o))
      (C := fun o => κ (Z o) ≠ V (some (.inr j)) o) ?_ (w515585.2 _ _) hκ).trans (by linarith only [w363802, w635407])
    intro o h
    by_contra hc
    push_neg at hc
    exact h (by rw [hc.1, hc.2])
  have hL : v780494 (fun o => w798301 w730869 ((none : Option (σ₀ ⊕ σ₁)), w501155) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)
      none o ≠ w568087 (Z o)) ≤ w453407 := w550412 w501155
  have w050955 := w216057.w194247 A₀ j w501155
  have w500573 := w216057.w713457 w257781 w501155
  have w916862 : ∀ α ∈ w380278 A₀ j w501155, v780494 (fun o => w730869 α o ≠ w950458 α (Z o)) ≤ w453407 := by
    rintro ⟨a, τ''⟩ hα
    rcases w216057.w018638 hα with ⟨γ, hγ, ha⟩ | ⟨ha, hl⟩
    · simp only at ha
      subst ha
      have w713276 : (some γ : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := fun he => w257781 (Option.some_injective _ he ▸ hγ)
      have w347896 : ∀ o, w950458 (some γ, τ'') (Z o) = w.w293067 P n (τ'' • V (some γ) o) := fun o => by
        simp only [w950458, if_neg w713276, Option.elim_some]
        rw [hf γ hγ o]
      refine le_trans (w883580.w612694 fun o h => ?_) ((w515585.2 (some γ) τ'').trans (by linarith only [w363802, w635407]))
      rwa [w347896 o] at h
    · simp only at ha
      subst ha
      set τ₂ := τ''
      have w347896 : ∀ o, w950458 (some (.inr j), τ₂) (Z o) = w.w293067 P n (τ₂ • κ (Z o)) := fun o => by
        simp only [w950458, if_pos rfl]
      refine le_trans (w883580.w612694 fun o h => ?_) (w550412 τ₂)
      rwa [w347896 o] at h
  have w846707 : (0 : ℝ) ≤ t := by linarith only [w038255]
  have w541321 := w079727 (w.sys P w134757) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), w501155))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)) w.w012600 (by linarith only [hT]) (hI.hn P w572634) (by simp) w906234
    hI.hb hI.w536209 w045394 hI.hint w814082 (by rw [w874566]; exact hk) (by rw [w874566]; exact hI.w328243) w635407 hI.w052836
    w730869 w904687 none (by simpa [w702647] using w814082) Z w512847 hΘ (w380278 A₀ j w501155) w050955 w500573 w568087 w950458 hL w916862 t.toNNReal
    (by rw [Real.coe_toNNReal _ w846707]; exact ht)
  have wi' := w541321 OnePoint.infty
  have hgm := w942944 w.w012600 (p := (P : ℕ)) (n := n) b j w501155 hI.hb w045394 (fun m μ => (hI.hint m μ).1) A₀ w257781
    w846707
  have hgp : w702647 (P : ℕ) none = OnePoint.infty := rfl
  have w271825 : w617411 (P : ℕ) n b ((none : Option (σ₀ ⊕ σ₁)), w501155) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155)
      (w380278 A₀ j w501155) t.toNNReal = w609311 n b j w501155 A₀ t := by
    exact hgm
  rw [w271825, w874566, hgp] at wi'
  have w057979 : ∀ v, (w.core P).v133105 (x (cN v)) = w.v886128.v896483 P n b (w026286 w730869 ((none : Option (σ₀ ⊕ σ₁)), w501155)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [w883580.w178017.w220655 w.v886128 P w134757]
    rfl
  have w771223 : ∀ v, x (((cN v : ZMod P)).val : ℤ) = x (cN v) := fun v =>
    hcong _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have w354103 : 0 ≤ w139207 := by linarith only [hI.w342570]
  have w404670 : 0 ≤ T := by linarith only [hT]
  have hx0 : w225675 (x 0) ≤ w139207 * T := by
    have hF : (fun o α => w026286 w730869 ((none : Option (σ₀ ⊕ σ₁)), w501155)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => w730869 α o := by
      funext o α
      simp [w026286]
    have h1 := Cone.w555798 (w.sys P w134757) hI.hb (ϱ := w139207.toNNReal) (F := fun o α => w730869 α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le w354103).2 (hI.w536209 α 0 μ)) (by convert w515585.1)
    have w961844 : x 0 = Cone.v896483 (w.sys P w134757) n b fun o α => w730869 α o := by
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
  have w628123 : w357961.w080701.v343061 (P : ℕ) (K := w637941 P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [w357961.w080701.v343061]
  have w522477 : ∀ v, w883580.w642899.w332670 P cN v =
      w357961.w080701.v343061 (P : ℕ) ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (w883580.w642899.w020703 P (cN v)).symm
  have w900280 : Function.Injective (w883580.w642899.w332670 P cN) := fun a a' h => by
    rw [w522477, w522477] at h
    exact w376249 ((w357961.w080701.v343061 (P : ℕ)).injective h)
  have w628194 : ∀ v, Function.invFun (w357961.w080701.v343061 (P : ℕ) (K := w637941 P)) (w883580.w642899.w332670 P cN v) =
      ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [w522477]; exact Function.leftInverse_invFun (w357961.w080701.v343061 (P : ℕ)).injective _
  have w253773 : Function.invFun (w357961.w080701.v343061 (P : ℕ) (K := w637941 P)) OnePoint.infty = OnePoint.infty := by
    rw [← w628123]; exact Function.leftInverse_invFun (w357961.w080701.v343061 (P : ℕ)).injective _
  have w035975 : N'.map (w357961.w080701.v343061 (P : ℕ)) = Finset.univ.image (w883580.w642899.w332670 P cN) := by
    rw [w690713, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (w522477 v).symm
  have w160977 : (insert OnePoint.infty N').map (w357961.w080701.v343061 (P : ℕ)) =
      Finset.univ.image (w883580.w642899.w892694 P cN) := by
    rw [Finset.map_insert, w035975]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ',
      w883580.w642899.w892694, Fin.lastCases_castSucc, Fin.lastCases_last, w628123]
    tauto
  set z : OnePoint (w637941 P) → (w.A.res P).M.F :=
    Function.extend (w883580.w642899.w332670 P cN) (fun v => w.v040221 P (D.z v)) 0 with w080598
  have hz : ∀ v, z (w883580.w642899.w332670 P cN v) = w.v040221 P (D.z v) := fun v => w900280.extend_apply _ _ v
  set w730209 := Function.update z OnePoint.infty (w.v040221 P (E₁.z (Fin.last k))) with w424206
  have w985615 : ∀ v, w883580.w642899.w332670 P cN v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, w730209 (w883580.w642899.w892694 P cN v) = w.v040221 P (E₁.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [w424206, w883580.w642899.w892694]
    | cast u => simp [w424206, w883580.w642899.w892694, Function.update_of_ne (w985615 u), hz, w967998]
  set F₁ := t.toNNReal • w851296 (w.core P).W' Z with w573513
  set w665339 : OnePoint (w637941 P) → (w.A.res P).M.F := fun s =>
    (w.core P).v133105 (w072395 x (Function.invFun (w357961.w080701.v343061 (P : ℕ)) s)) with hfw
  set w437660 : OnePoint (w637941 P) → (w.A.res P).M.F := fun s =>
    (w.core P).v133105 (Function.update (w072395 x) OnePoint.infty F₁ (Function.invFun (w357961.w080701.v343061 (P : ℕ)) s))
    with w643782
  have w385463 : ∀ v, w665339 (w883580.w642899.w332670 P cN v) = w.v886128.v896483 P n b (w026286 w730869
      ((none : Option (σ₀ ⊕ σ₁)), w501155) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), w501155) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, w628194]
    rw [← w057979, ← w771223]
    rfl
  have w923164 : ∀ v, w437660 (w883580.w642899.w892694 P cN v.castSucc) = w665339 (w883580.w642899.w332670 P cN v) := by
    intro v
    simp only [w643782, hfw, w883580.w642899.w892694, Fin.lastCases_castSucc, w628194]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have w349484 : Loc Z := w512847.1
  have w667657 : Function.Injective (w883580.w642899.w892694 P cN) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [w883580.w642899.w892694] at h; exact absurd h.symm (w985615 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [w883580.w642899.w892694] at h; exact absurd h (w985615 u)
      | cast u' => simp only [w883580.w642899.w892694, Fin.lastCases_castSucc] at h; rw [w900280 h]
  have w600512 : dist (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w332670 P cN)) z OnePoint.infty)
      (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w332670 P cN)) w665339 OnePoint.infty) ≤ k * e₁ := by
    refine (w228926 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => w900280 h]
    calc ∑ v, dist (z (w883580.w642899.w332670 P cN v)) (w665339 (w883580.w642899.w332670 P cN v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, w385463]; exact w580464 v
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).v133105 F₁ = t.toNNReal • w851296 (w.A.res P) Z := by
    rw [w573513, Core.w460046, Core.w740514 _ w349484]
  have w143579 : dist (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w892694 P cN)) w730209 OnePoint.infty)
      (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w892694 P cN)) w437660 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (w228926 _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => w667657 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (w730209 (w883580.w642899.w892694 P cN v.castSucc))
            (w437660 (w883580.w642899.w892694 P cN v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, w923164, w967998, w385463]; exact w580464 v
        _ = k * e₁ := by simp
    · rw [hzI]
      simp only [w643782, w883580.w642899.w892694, Fin.lastCases_last, w253773, Function.update_self]
      rw [hF₁]; exact hy
  have w471654 : ∀ u, w225675 (w072395 x u) ≤ w139207 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [w072395, OnePoint.elim_infty]; rw [w225675, dist_self]; positivity
    | coe a => exact hxs _
  have w523757 : w357961.w080701.H Z ≤ 2 * T := by
    refine (w340130 w349484).trans ?_
    rcases eq_or_ne (Fintype.card Θ : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) hΘ).trans (by rw [Real.log_exp])
  have w820503 : w225675 F₁ ≤ t * √(2 * T) := by
    rw [w573513, w889675, Real.coe_toNNReal _ w846707]
    refine mul_le_mul_of_nonneg_left ?_ w846707
    calc w225675 (w851296 (w.core P).W' Z) = √(w225675 (w851296 (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (w603083 _)).symm
      _ = √(w357961.w080701.H Z) := by rw [w761826 w349484]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt w523757
  have w659073 : w225675 (v812354 (P : ℕ) N' (w072395 x) OnePoint.infty) ≤ k * (w139207 * T) := by
    refine (w883580.w642899.w931272 _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => w471654 u).trans ?_
    rw [w874566, nsmul_eq_mul]
  have w643214 : w225675 (v812354 (P : ℕ) (insert OnePoint.infty N') (Function.update (w072395 x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (w139207 * T) + t * √(2 * T) := by
    refine (w883580.w642899.w931272 _ _ _).trans ?_
    rw [Finset.sum_insert w814082, Function.update_self, add_comm]
    refine add_le_add ?_ w820503
    refine (Finset.sum_le_card_nsmul N' _ (w139207 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact w814082 hu)]; exact w471654 u
    · rw [w874566, nsmul_eq_mul]
  have w979556 : w225675 (v812354 (P : ℕ) N' (w072395 x) OnePoint.infty) =
      w225675 (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w332670 P cN)) w665339 OnePoint.infty) := by
    rw [w216057.w651669 w P, w035975, w628123]
  have w505694 : w225675 (v812354 (P : ℕ) (insert OnePoint.infty N') (Function.update (w072395 x) OnePoint.infty F₁)
      OnePoint.infty) = w225675 (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w892694 P cN)) w437660 OnePoint.infty) := by
    rw [w216057.w651669 w P, w160977, w628123]
  rw [w979556, w505694] at wi'
  rw [w979556] at w659073
  rw [w505694] at w643214
  set E := w216057.w270636 w cN D hI.hg hI.hfin (by omega) with w730890
  have w908846 : ∀ v, w546321 (w.ι P w140879) (E.w858857 v) (w904492.v749107 (w883580.w642899.w332670 P cN v)) = 0 := by
    intro v
    simp [w730890, w216057.w270636, w883580.w642899.w332670, w546321, w904492.v749107, w025540]
  have w142854 : ∀ v, w546321 (w.ι P w140879) (E₁.w858857 v) (w904492.v749107 (w883580.w642899.w892694 P cN v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [w833849]; simp [w883580.w642899.w892694, w546321, w904492.v749107, w137816]
    | cast u => rw [w806276]; simp [w883580.w642899.w892694, w883580.w642899.w332670, w546321, w904492.v749107, w025540]
  have w663368 : w225675 (D.v565840.v892529 (0, 1)) ^ 2 ≤
      w225675 (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w332670 P cN)) z OnePoint.infty) ^ 2 :=
    (w232938 w ω hI.hω E).1 P w140879 (w883580.w642899.w332670 P cN) w900280 w908846 z hz OnePoint.infty (0, 1)
      (by simp)
  have w192683 := w800715 w140879 (w883580.w642899.w892694 P cN) w667657 w142854 w730209 hzI OnePoint.infty (0, 1) (by simp)
  set n746359 := w225675 (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w892694 P cN)) w730209 OnePoint.infty)
  set w022538 := w225675 (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w892694 P cN)) w437660 OnePoint.infty)
  set w523663 := w225675 (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w332670 P cN)) z OnePoint.infty)
  set w386597 := w225675 (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w332670 P cN)) w665339 OnePoint.infty)
  have w732227 : w022538 - (k * e₁ + 3) ≤ n746359 := by
    have := dist_triangle (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w892694 P cN)) w437660 OnePoint.infty)
      (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w892694 P cN)) w730209 OnePoint.infty) 0
    rw [dist_comm] at w143579
    simp only [n746359, w022538, w225675] at this ⊢
    linarith
  have w808111 : w523663 ≤ w386597 + k * e₁ := by
    have := dist_triangle (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w332670 P cN)) z OnePoint.infty)
      (w926984 (P : ℕ) (Finset.univ.image (w883580.w642899.w332670 P cN)) w665339 OnePoint.infty) 0
    simp only [w523663, w386597, w225675] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ w139207 * T := by positivity
  have w941848 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left w404670]; nlinarith only [hT]
  have w091560 : (k : ℝ) * (w139207 * T) + t * √(2 * T) ≤ 2 * k * (w139207 * T) := by
    have : t * √(2 * T) ≤ w139207 * T := mul_le_mul ht w941848 (Real.sqrt_nonneg _) w354103
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have w410885 := w883580.w642899.w219931 (w603083 _) (w603083 _) (by positivity) w732227 w643214
  have w402263 := w883580.w642899.w999189 (w603083 _) w808111 w659073 (by positivity)
  have h1 : 2 * ((k : ℝ) * (w139207 * T) + t * √(2 * T)) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (w139207 * T) := by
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
  linarith only [w192683, w663368, w410885, w402263, wi', h1, h2', w977972, w719449, w382981]

end w883580.Field.v690086.w651274
