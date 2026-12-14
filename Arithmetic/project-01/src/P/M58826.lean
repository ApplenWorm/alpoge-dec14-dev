import P.M32608
import P.M83412
import P.M75435
import P.M94764
import P.M50803

set_option autoImplicit false
namespace w803620.w695254
open IntermediateField Set Filter
open w740347.w196953 (w727035 w452652 w398963 w878349)
open w740347.w821864 (w682062 w696482 v035323)
open w740347.w821864.w961996
open w848704 (w687479)

theorem w711833 {K : Type} [Field K] [Algebra w687479 K] (h : v021549 w687479 K) : w682062 w687479 K :=
  { w684624 w687479 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

section
variable {K K' ι : Type} [Field K] [Field K'] [Algebra K K'] {O : ValuationSubring K} {O' : ValuationSubring K'} [w878349 O O'] [Fintype ι]
  {f : ι → K'} (h : ∀ i, f i ∈ O') (l : LinearIndependent (w452652 O) (w398963 O' ∘ f))
include h
theorem w428410 (a : ι → O) : w398963 O' (∑ i, (O.subtype ∘ a) i • f i) = ∑ i, w156232 O (a i) • w398963 O' (f i) :=
  (w427647 (W := O) Finset.univ h fun i => (a i).2).2.trans (Finset.sum_congr rfl fun i _ => congrArg (· • w398963 O' (f i)) (w155066 (a i)))
include l
theorem w629876 {a : ι → K} (z : w398963 O' (∑ i, a i • f i) ≠ 0) (i : ι) : a i ∈ O :=
  (co h l (by_contra fun n => z (w942665 n))).1 i
theorem w219121 {a : ι → K} (z : w398963 O' (∑ i, a i • f i) ≠ 0) : w955610.w874281 O a = 1 := by
  have m := w629876 h l z
  refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (m i)) (not_lt.1 fun c => z ?_)
  rw [(w427647 (W := O) Finset.univ h m).2]
  exact Finset.sum_eq_zero fun i _ => by rw [(w397593 (m i)).2 ((w975473 O a i).trans_lt c), zero_smul]
end

theorem v791119 {W : w696482 w687479} (hW : v035323 W) {U : Filter ℕ} [U.NeBot] (hU : U ≤ w727035) {Ω R L Λ ρ ν : Type} [Field Ω] [Field R] [Field L] [Algebra w687479 Ω]
    [Algebra Ω R] [Algebra Ω L] [Algebra w687479 L] [IsScalarTower w687479 Ω L] [w682062 w687479 w687479] [w682062 w687479 Ω] [w682062 w687479 L] [Fintype Λ] [DecidableEq Λ]
    [Fintype ρ] [DecidableEq ρ] [Fintype ν] (ψ : ν → R) (ι : Λ × ρ → R →ₐ[Ω] L) (li : LinearIndependent Ω (v504839 fun i j => ι i (ψ j)))
    {F : ℕ → Set R} (hF : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g) {B : ∀ p, ρ → ν → w452652 (W Ω p)}
    (hB : ∀ᶠ p in U, (∀ x, B p x ∈ v040221 (w156232 (W Ω p)) ψ (F p)) ∧ v040221 (w156232 (W Ω p)) ψ (F p) ⊆ Submodule.span (w452652 (W Ω p)) (range (B p)) ∧
      LinearIndependent (w452652 (W Ω p)) (B p)) {M : Submodule w687479 L} (fg : M.FG) (hM : ∀ g ∈ M, ∃ a, g = ev Ω (fun i j => ι i (ψ j)) a)
    (h : ∀ᶠ p in U, ∀ [w878349 (W Ω p) (W L p)] (T : Submodule (w452652 (W Ω p)) (w452652 (W L p))),
      T = Submodule.span _ {a | ∃ g : Λ × ρ → R, (∀ i, g i ∈ F p) ∧ a = w398963 _ (∏ i, ι i (g i))} →
        T ≤ Submodule.span _ {a | a ∈ T ∧ a ∈ w398963 (W L p) '' M}) :
    ∃ (n : ℕ) (w : Fin n → (Λ × ρ → ν) → Ω) (T : ℕ → Fin n → w687479), LinearIndependent w687479 w ∧
      (∀ i, ∃ a, ev Ω (fun i j => ι i (ψ j)) a ∈ M ∧ v365672 a = w i) ∧ ∀ᶠ p in U, w955610.w874281 (W w687479 p) (T p) = 1 ∧
        ∃ (a : (Λ × ρ → ν) → W Ω p) (c : w452652 (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧ w156232 (W Ω p) ∘ a = fun J => c * w681149 (B p) J := by
  obtain ⟨n, w, lw, hw, w169351⟩ := w969694 li fg
  have main : ∀ᶠ p in U, ∃ T : Fin n → w687479, w955610.w874281 (W w687479 p) T = 1 ∧
      ∃ (a : (Λ × ρ → ν) → W Ω p) (c : w452652 (W Ω p)), ∑ i, T i • w i = (W Ω p).subtype ∘ a ∧ w156232 (W Ω p) ∘ a = fun J => c * w681149 (B p) J := by
    filter_upwards [hF, hB, h, hU (w628036 hW Ω L), hU (w628036 hW w687479 L), hU (w086263 hW (v504839 fun i j => ι i (ψ j))),
      hU (w086263 hW fun i => ev Ω (fun i j => ι i (ψ j)) (w i)), hU (hW.ind Ω L _ _ li), hU (hW.ind w687479 L _ _ lw)]
      with p hF hB h w802905 w538570 m1 w066881 l1 w079641
    obtain ⟨w802905⟩ := w802905
    obtain ⟨w538570⟩ := w538570
    obtain ⟨a, a', c, w243174, z, e1, e2⟩ := w348959 (w156232 (W Ω p)) ψ ι hF hB.1 hB.2.1 hB.2.2 (w398963 (W L p)) l1
      (fun a => by rw [w606511]; exact w428410 m1 a) (fun a z => by rw [w606511] at z; exact w629876 m1 l1 z) hM h
    obtain ⟨T, hT⟩ := w169351 a w243174
    refine ⟨T, w219121 w066881 w079641 ?_, a', c, hT.trans e1, e2⟩
    rw [← hT, map_sum] at z
    simpa only [LinearMap.map_smul_of_tower] using z
  obtain ⟨T, hT⟩ := main.choice
  exact ⟨n, w, T, LinearIndependent.of_comp ((ev Ω fun i j => ι i (ψ j)).restrictScalars w687479) lw, hw, hT⟩

theorem w451891 : w803620.w175945 := by
  intro w676138 _ pow w632206 w395834 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb hD w281695 gt
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := w740347.w821864.v144078 (k := w687479)
  obtain ⟨m, m1, c, l, b, E, V, F, w249025, e0, w537404, top, -, hF, hM⟩ := w395834 Ω R τ κ t y D w442252 tb hD w281695 gt W hW
  have := w684624 w687479 Ω
  have : w682062 w687479 w687479 := w711833 (fg_top_iff.2 inferInstance)
  have := w711833 w442252
  have := w711833 (w442252.trans hD.fg)
  obtain ⟨ν, ψ, li, rfl⟩ := w002935 w249025
  obtain ⟨U, hU, hm⟩ := w304660 m m1
  replace hU : (U : Filter ℕ) ≤ w727035 := hU
  obtain ⟨r, B, hB⟩ := w200465 U (fun p => w452652 (W Ω p)) fun p => v040221 (w156232 (W Ω p)) ψ (F p)
  have hF' : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g := by
    filter_upwards [hU (w628036 hW Ω R), hU (w086263 hW ψ), hU (hW.ind Ω R _ _ li)] with p o m1 l1 g hg
    obtain ⟨o⟩ := o
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 ((hF p g).2 hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 ((hF p _).2 hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → w687479), LinearIndependent w687479 w ∧
      (∀ (s : Fin n → w687479) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), w225957 w687479 Ω R I fun _ _ _ _ _ ι =>
        w767388 w687479 t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, w955610.w874281 (W w687479 p) (T p) = 1 ∧
        ∃ (a : (Fin N × Fin r → Fin ν) → W Ω p) (c : w452652 (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧
          w156232 (W Ω p) ∘ a = fun J => c * w681149 (B p) J := by
    intro N
    obtain ⟨L, _, _, ι, w857491⟩ := pow.1 Ω R hD.fg (Fin N × Fin r)
    let _ : Algebra w687479 L := ((algebraMap Ω L).comp (algebraMap w687479 Ω)).toAlgebra
    have : IsScalarTower w687479 Ω L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨fL, -, -, w951282, lL, -, mp⟩ := pow.2 Ω R hD.fg w281695 L _ ι w857491
    have := w711833 (w442252.trans fL)
    obtain ⟨M, w524152, w285131, sM⟩ := hM _ L ι w857491
    obtain ⟨n, w, T, lw, hw, hT⟩ := v791119 hW hU ψ ι (lL _ ψ li) hF' hB w524152 (fun g hg => v492965 ψ ι (w285131 g hg).2)
      (by
        filter_upwards [hU sM, hm] with p h1 h2
        intro _ T e
        exact h1 h2 T e)
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' w144581 => w228733.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, w891728]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding w144581
    have g1 := w923894 w676138 (t := t) (y := y) ((Equiv.prodCongrRight π).trans e) α hα (w442252.trans fL) (w398686 tb (w951282 κ y hD.tb)) (w285131 _ ha).1
    rw [w465004] at g1
    simp only [hα] at g1
    exact w228733.2 g1
  choose n w T lw w942977 hT using all
  obtain ⟨T', n0, H⟩ := w632206 W hW U hU n (fun p v => T v.1 p v.2) fun N => (hT N).mono fun p h => h.1
  have s0 : ∀ N, ∑ i, T' ⟨N, i⟩ • w N i ≠ 0 := fun N z =>
    (n0 N).elim fun i h => h (Fintype.linearIndependent_iff.1 (lw N) (fun i => T' ⟨N, i⟩) z i)
  obtain ⟨J₁, w513829⟩ := Function.ne_iff.1 (s0 1)
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : Fin r → Fin ν, J₁ = J₀ ∘ Prod.snd :=
    ⟨fun x => J₁ (0, x), funext fun p => congrArg J₁ (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨r1, r2⟩ := pass (κ := fun p => w452652 (W Ω p)) (O := fun p => W Ω p) (fun p => w156232 (W Ω p))
    (fun p a z => (w397593 a.2).1 ((w155066 a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, w012213⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => w513829 ((congrFun w012213 J₀).trans z)
  rw [w012213] at r1 r2
  have pr := fun N => v870094 u0 (s0 N) (r1 N)
  have w968083 := v255836 li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine w513829 ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, w681149, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨w575353, top'⟩ := w546738 w968083 e0 (fun g hg => by
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (w537404 hg)
    refine w635653 ψ u0 (r2 e ?_)
    filter_upwards [hB, hU (w086263 hW e), hU (hW.mem R (∑ j, e j • ψ j))] with p hB m1 w066881
    exact ⟨fun j => ⟨e j, m1 j⟩, rfl, hB.2.1 ⟨fun j => ⟨e j, m1 j⟩, (hF p _).1 hg w066881, rfl⟩⟩) top
  refine ⟨m, by omega, c, l, r, b, _, ⟨w575353, w968083, top'⟩, fun Λ _ _ => ?_⟩
  obtain ⟨g, w586492, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, w586492, fun L _ _ _ _ ι w857491 => ?_⟩
  have g1 := w942977 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι w857491
  beta_reduce at g1
  rw [e, map_smul, w752149] at g1
  have e2 : w059037 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [w059037, map_sum, map_smul]
  show w767388 w687479 t y ι m c b (g • w059037 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

end w803620.w695254
