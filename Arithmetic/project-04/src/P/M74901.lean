import P.M67406
import P.M32806
import P.M58826
import P.M57694

set_option autoImplicit false
set_option linter.all false
namespace w258468.w795754.V
open IntermediateField Set Filter w803620 w803620.w695254 w740347.w196953.J w232442.w654792
open w740347.w196953 (w727035 w452652 w398963 w878349)
open w740347.w821864 (w682062 w696482 v035323)
open w740347.w821864.w961996
open w848704 (w687479)

theorem v537254 (w676138 : w803620.w846000) (pow : w803620.w896348) (w632206 : w803620.w868753) {Ω R τ κ κ' : Type} [Field Ω] [Field R] [Algebra w687479 Ω] [Algebra Ω R]
    [Algebra w687479 R] [IsScalarTower w687479 Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {t : τ → Ω} {y : κ → R} {D : κ → Derivation Ω R R} (w442252 : v021549 w687479 Ω) (tb : IsTranscendenceBasis w687479 t) (hD : w387038 y D)
    (w281695 : v775441 Ω R) {W : w696482 w687479} (hW : v035323 W) {m m' c' l' : ℕ} {b' : Fin l' → Ω} {V : Submodule Ω R} (w249025 : V.FG) {x₀ : κ' → R}
    (m1 : 1 < m) {F : ℕ → Set R} (hF : ∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p)
    (hh : ∀ᶠ p in w727035, p % m = 1 → ∃ h ∈ F p, w398963 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, w398963 (W R p) g = w398963 _ h * w398963 _ (x₀ i))
    (hM : ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 w687479 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule w687479 L, M.FG ∧
      (∀ g ∈ M, w767388 w687479 t y ι m' c' b' g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in w727035, p % m = 1 → w591806 W ι p (F p) M) :
    ∃ (r : ℕ) (ψ : Fin r → R) (h : R), LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧
      (∀ c ∈ insert 1 (range x₀), h * c ∈ w803620.v657442 Ω ψ) ∧ ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω),
        w225957 w687479 Ω R (Λ × Fin r) fun _ _ _ _ _ ι => w767388 w687479 t y ι m' c' b' (g • w059037 ψ ι) := by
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
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hF p g hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 (hF p _ hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → w687479), LinearIndependent w687479 w ∧
      (∀ (c : Fin n → w687479) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), w225957 w687479 Ω R I fun _ _ _ _ _ ι =>
        w767388 w687479 t y ι m' c' b' (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, c i • w i))) ∧ ∀ᶠ p in U, w955610.w874281 (W w687479 p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun c I _ _ e L' _ _ _ _ ι' w144581 => w228733.1 ?_, hT⟩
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
  obtain ⟨r1, -⟩ := pass (κ := fun p => w452652 (W Ω p)) (O := fun p => W Ω p) (fun p => w156232 (W Ω p))
    (fun p a z => (w397593 a.2).1 ((w155066 a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, w012213⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => w513829 ((congrFun w012213 J₀).trans z)
  rw [w012213] at r1
  have pr := fun N => v870094 u0 (s0 N) (r1 N)
  have w968083 := v255836 li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine w513829 ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, w681149, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨μ, φ, c, w144922, hc⟩ := v956908 (Ω := Ω) ψ x₀
  obtain ⟨q, hq, eq⟩ := v957874 (Q := w687479) (n := n) 1 (w 1)
  obtain ⟨a, a0, w617143, w020316⟩ := w699035 (κ := fun p => w452652 (W Ω p)) (O := fun p => W Ω p) (fun p => w156232 (W Ω p))
    (fun p a z => (w397593 a.2).1 ((w155066 a).trans z)) (H Ω) (fun _ => w547036) (fun J : Fin r → Fin ν => q (J ∘ Prod.snd)) (fun _ => hq _) c J₀
    (fun J => (eq T' _).trans (congrFun w012213 J)) u0 (by
      filter_upwards [hT 1, hB, hF', hU hh, hm, hU (w628036 hW Ω R), hU (w086263 hW ψ), hU (w086263 hW φ), hU (w086263 hW x₀), hU (hW.ind Ω R _ _ w144922),
        hU (w086263 hW (Function.uncurry c))] with p hT hB hF' hh hm o m1 w066881 w894543 w079641 w258653
      obtain ⟨o⟩ := o
      have w743280 : ∀ x y, c x y ∈ W Ω p := fun x y => w258653 (x, y)
      obtain ⟨-, u, d, e1, e2⟩ := hT
      obtain ⟨h, h1, h0, hg⟩ := hh hm
      choose g g1 g2 using hg
      have ex : ∀ o : Option κ', ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = o.elim h g ∧ o.elim h g ∈ F p := fun o => by
        cases o with
        | none => exact (hF' h h1).imp fun _ e => ⟨e, h1⟩
        | some i => exact (hF' _ (g1 i)).imp fun _ e => ⟨e, g1 i⟩
      choose a w986238 fa using ex
      refine ⟨fun J => u (J ∘ Prod.snd), fun x y => ⟨c x y, w743280 x y⟩, fun x => w156232 _ (a x.1 x.2),
        fun J => (eq (fun v => T v.1 p v.2) _).trans (congrFun e1 _), fun _ _ => rfl, fun z => h0 ?_, fun y' => ?_, fun o j => ?_⟩
      · refine (congrArg (w398963 (W R p)) (w986238 none).symm).trans ((w428410 m1 (a none)).trans (Finset.sum_eq_zero fun j _ => ?_))
        exact (congrArg (· • w398963 (W R p) (ψ j)) (congrFun z (none, j))).trans (zero_smul _ _)
      · obtain ⟨i, l⟩ := y'
        have w694113 : ∑ l, (∑ x : Option κ' × Fin ν, (a x.1 x.2 : Ω) * c x (i, l)) • φ l = g i - h * x₀ i :=
          (hc (fun x => a x.1 x.2) i).trans (congrArg₂ (fun s t => s - t * x₀ i) (w986238 (some i)) (w986238 none))
        have w674330 := (hF p _ (g1 i)).2
        have w399631 := mul_mem (hF p _ h1).2 (w894543 i)
        have w033666 := (co w066881 w079641 (w694113 ▸ sub_mem w674330 w399631)).2 (by rw [w694113, w332196 w674330 w399631, w485818 (hF p _ h1).2 (w894543 i), g2, sub_self]) l
        rw [w463196 _ fun x => mul_mem (a x.1 x.2).2 (w743280 x (i, l))] at w033666
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) w033666
        exact ((w485818 (a x.1 x.2).2 (w743280 x (i, l))).trans (congrArg₂ (· * ·) (w155066 (a x.1 x.2)) (w579117 (w743280 x (i, l))))).symm
      · have w694113 : ∀ J : Fin r → Fin ν, w156232 (W Ω p) (u (J ∘ Prod.snd)) = d * m768693 (B p) J := fun J =>
          (congrFun e2 _).trans (congrArg (d * ·) (Fin.prod_univ_one _))
        simp only [w694113]
        exact w662930 d (B p) (e := w156232 (W Ω p) ∘ a o) (hB.2.1 ⟨a o, (w986238 o).symm ▸ fa o, rfl⟩) J₀ j)
  have w445233 : ∀ i, ∑ j, a (some i, j) • ψ j = (∑ j, a (none, j) • ψ j) * x₀ i := fun i =>
    sub_eq_zero.1 ((hc a i).symm.trans (Finset.sum_eq_zero fun l _ => by rw [w617143, zero_smul]))
  have sp := fun o => w635653 ψ u0 (e := fun j => a (o, j)) (w020316 o)
  refine ⟨r, _, ∑ j, a (none, j) • ψ j, w968083, fun i => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
    fun z => a0 (funext fun x => ?_), ?_, fun Λ _ _ => ?_⟩
  · rcases x with ⟨_ | i, j⟩
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (none, j)) z j
    · exact Fintype.linearIndependent_iff.1 li (fun j => a (some i, j)) ((w445233 i).trans (by rw [z, zero_mul])) j
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [mul_one]
      exact sp none
    · rw [← w445233]
      exact sp (some i)
  obtain ⟨g, w586492, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, w586492, fun L _ _ _ _ ι w857491 => ?_⟩
  have g1 := w942977 _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι w857491
  beta_reduce at g1
  rw [e, map_smul, w752149] at g1
  have e2 : w059037 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [w059037, map_sum, map_smul]
  show w767388 w687479 t y ι m' c' b' (g • w059037 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

theorem v675756 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {n m : ℕ} (e : Fin n ≃ σ)
    {D : σ → Derivation k K K} {g : K} (h : GT.v703907 (D ∘ e) m g) : g ∈ w392597 D m := w106561.2 fun O o => by
  obtain ⟨a, u, rfl⟩ := h O o.1 o.2
  refine ⟨fun i => u (e.symm i), fun i => (u _).2, ?_⟩
  have e1 : (Matrix.of fun i j => (D ∘ e) i (u j : K)).det = w707046 D fun i => (u (e.symm i) : K) := by
    refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self e _)
    ext a b
    exact congrArg (fun x => D (e a) (u x : K)) (e.symm_apply_apply b).symm
  rw [e1, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _

end w258468.w795754.V
