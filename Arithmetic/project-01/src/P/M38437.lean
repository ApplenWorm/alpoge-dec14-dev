import P.M56085
import P.M58826
import P.M92380

set_option autoImplicit false
noncomputable section
namespace w803620.w695254
open IntermediateField Set Filter
open w740347.w196953 (w727035 w452652 w398963 w878349)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)

section
open w740347.w196953.J
variable {k Ω R L L' τ κ I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field L'] [Algebra Ω R] [Algebra Ω L] [Algebra k L]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] {μ : w236054 Ω R} {t : τ → Ω} {y : κ → R}
  {ι : I → R →ₐ[Ω] L} {m c l : ℕ} {b : Fin l → Ω} {g : L}

variable (k μ t y ι m c b) in
def w650155 : Submodule k L where
  carrier := {g | w122644 k μ t y ι m c b g}
  add_mem' p q D hD O hO π hπ := by
    rw [add_mul]
    exact (p D hD O hO π hπ).add (q D hD O hO π hπ)
  zero_mem' D _ O hO π _ := by
    rw [zero_mul]
    exact (w404386 D m _ k hO.2).zero_mem
  smul_mem' a g p D hD O hO π hπ := by
    rw [smul_mul_assoc]
    exact (w404386 D m _ k hO.2).smul_mem a (p D hD O hO π hπ)
theorem w444726 : g ∈ w650155 k μ t y ι m c b ↔ w122644 k μ t y ι m c b g := Iff.rfl

theorem w711736 (w676138 : w803620.w846000) [CharZero k] [Algebra k Ω] [Algebra Ω L'] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype I'] [DecidableEq I'] {D₀ : κ → Derivation Ω R R} (w419095 : w911996 k μ t y D₀) {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (w857491 : v499093 ι) (w144581 : v499093 ι') (fg : v021549 k L) (tb : IsTranscendenceBasis k (Z t y ι))
    (h : w122644 k μ t y ι m c b g) : w122644 k μ t y ι' m c b (α g) := by
  intro D' hD' O hO π' hπ
  have le : ⨆ i, (ι' i).fieldRange ≤ α.fieldRange := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact ⟨ι (e.symm i) a, (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))⟩
  have sj : Function.Surjective α := fun x => le (w144581.1.ge mem_top)
  have em := w419095.inv I I' L L' ι e.symm (AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩) O w857491
  have w070244 : (fun i => ((AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩ : L ≃ₐ[Ω] L') : L →ₐ[Ω] L').comp (ι (e.symm i))) = ι' :=
    funext fun i => AlgHom.ext fun a => (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))
  rw [w070244] at em
  replace em : μ I' L' ι' O = μ I L ι (O.comap (α : L →+* L')) := em
  obtain ⟨π, rfl⟩ := sj π'
  have eqv : (O.valuation.comap (α : L →+* L')).IsEquiv (O.comap (α : L →+* L')).valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {a} => (O.valuation_le_one_iff _).trans ((O.comap (α : L →+* L')).valuation_le_one_iff a).symm
  have un : w369767 (O.comap (α : L →+* L')) π := ⟨fun z => hπ.1 (by rw [z, map_zero]), eqv.lt_one_iff_lt_one.1 hπ.2.1,
    fun a p => (eqv a π).1 (hπ.2.2 _ (eqv.lt_one_iff_lt_one.2 p))⟩
  have o := (w271831 O hO.1 (α : L →+* L')).resolve_left fun a => by
    have p : O.valuation (α π⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (a π⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hπ.1)] at p
    exact p.not_gt hπ.2.1
  obtain ⟨D, hD, -⟩ := (w676138 k L fg _ _ tb).1
  have := hD.v709014
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, w707046 D' (fun a => α (u (ε.symm a))) = α (w707046 D u) := by
    intro u
    have e1 : w707046 (D' ∘ ε) (α.restrictScalars k ∘ u) = w707046 D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : w707046 (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := w091098 fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, w375084 (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
    show α.restrictScalars k (algebraMap k L a) ∈ O
    rw [AlgHom.commutes]
    exact hO.2 a⟩ π un
  obtain ⟨β, hβ, -, eβ⟩ := w549013 (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
  beta_reduce at l
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
  obtain ⟨⟨a, ha⟩, w986238⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
  replace w986238 : a * (β ^ c * w707046 D u ^ m) = g * π ^ (m - m ⌈/⌉ μ I L ι (O.comap (α : L →+* L'))) := w986238
  rw [em, ← map_pow α, ← map_mul α, ← w986238]
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact w017923 _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (w647261 (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end

open Submodule w803620.w417437.w043171 in
theorem w368393 (pow : w803620.w896348) (w395834 : w803620.w568173) : w803620.w909973 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ w442252 tb w357546 w281695 gt
  obtain ⟨W, hW⟩ := w740347.w821864.v144078 (k := w687479)
  obtain ⟨m, m1, c, l, b, E, V, F, w249025, w465394, w537404, -, w113447, hF, h⟩ := w395834 Ω R τ κ t y D μ w442252 tb w357546 w281695 gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := v072991 w249025
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => w113447 _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, w524152, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := w711833 w442252
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R w357546.fg w281695 L (Fin n) ι hι
  have r2 : w682062 w687479 R := w711833 (w442252.trans w357546.fg)
  have w080042 : w682062 w687479 L := w711833 (w442252.trans fL)
  obtain ⟨e, w038366, e0⟩ := (Submodule.ne_bot_iff E).1 w465394
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨w456038, -, w303567, w824431⟩ := w740347.w821864.w537204 W hW Ω L
    have fr : ∃ᶠ p in w727035, p % m = 1 := w473136 m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, w042049, w182631, w682313, w734003⟩ := (fr.and_eventually (w456038.and ((w303567 _ (finite_singleton (∏ i, ι i e))).and
      ((w824431 _ _ (fg_span (finite_singleton (∏ i, ι i e))) (w077518 w524152)).1.and ((hW.mem R e).and ev))))).exists
    refine w182631.2.2 ?_ (mem_span_singleton_self _)
    rw [w042049.1, image_singleton, span_singleton_le_iff_mem]
    have := w734003 p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 w038366 w682313, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, w285131, rfl⟩
    exact ⟨g, subset_span w285131, rfl⟩
  obtain ⟨a, w243174, a0⟩ := v233583 ψ ι (ind _ ψ li) (w537404 w038366) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ w243174).1, a0⟩


open w740347.w821864.w961996 in
theorem w854761 (w676138 : w803620.w846000) (pow : w803620.w896348) (w632206 : w803620.w868753) (w395834 : w803620.w568173) : w803620.w700156 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ w442252 tb hD w281695 gt
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := w740347.w821864.v144078 (k := w687479)
  obtain ⟨m, m1, c, l, b, E, V, F, w249025, e0, w537404, top, w113447, hF, hM⟩ := w395834 Ω R τ κ t y D μ w442252 tb hD w281695 gt W hW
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
        w122644 w687479 μ t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, w955610.w874281 (W w687479 p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' w144581 => w444726.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, w891728]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding w144581
    have g1 := w711736 w676138 gt ((Equiv.prodCongrRight π).trans e) α hα w857491 w144581 (w442252.trans fL) (w398686 tb (w951282 κ y hD.tb)) (w285131 _ ha).1
    rw [w465004] at g1
    simp only [hα] at g1
    exact w444726.2 g1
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
  refine ⟨m, by omega, c, l, r, b, _, ⟨w575353, w968083, top'⟩, fun i => w113447 _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)),
    fun Λ _ _ => ?_⟩
  obtain ⟨g, w586492, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, w586492, fun L _ _ _ _ ι w857491 => ?_⟩
  have g1 := w942977 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι w857491
  beta_reduce at g1
  rw [e, map_smul, w752149] at g1
  have e2 : w059037 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [w059037, map_sum, map_smul]
  show w122644 w687479 μ t y ι m c b (g • w059037 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1


theorem w510896 : w803620.w767296 := fun w676138 _ pow _ w632206 w395834 => ⟨w854761 w676138 pow w632206 w395834, w368393 pow w395834⟩

end w803620.w695254
