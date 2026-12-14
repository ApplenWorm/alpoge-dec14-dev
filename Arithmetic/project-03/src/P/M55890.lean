module

public import P.M36190
public import P.M18535
public import P.M84355
public import P.M79960
public import P.M82347
public import P.M82996
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w827218

open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype

namespace w183419

theorem w628063 {τ K L : Type} [CommRing K] [CommRing L] [Algebra K L] {y : τ → K} {x : K}
    {g : ℕ} (Z : L) (hx : w854558 g y x) :
    w854558 g (fun o : Option τ => o.elim Z fun i => algebraMap K L (y i)) (algebraMap K L x) := by
  obtain ⟨H, hH, hb, w573381⟩ := hx
  refine ⟨rename (Option.map some) H, fun h => hH ?_, (w951798 _ _ g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective (Option.some_injective _)) (by simpa using h)
  · rw [aeval_rename]
    have hc : ((fun o : Option (Option τ) => o.elim (algebraMap K L x) fun o =>
        o.elim Z fun i => algebraMap K L (y i)) ∘ Option.map some) =
        (algebraMap K L) ∘ (fun o : Option τ => o.elim x y) := by
      funext o; cases o <;> rfl
    rw [hc]
    have h1 := MvPolynomial.eval₂_comp_left (algebraMap K L) (algebraMap ℤ K) (fun o : Option τ => o.elim x y) H
    have h2 : (algebraMap K L).comp (algebraMap ℤ K) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [h2] at h1
    change eval₂ (algebraMap ℤ L) _ H = 0
    rw [← h1]
    change algebraMap K L (aeval (fun o : Option τ => o.elim x y) H) = 0
    rw [w573381, map_zero]

theorem w638455 {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L)
    (W : Polynomial (MvPolynomial (Fin r) ℤ)) (hW : W.Monic) (z : L) (hz : W.eval₂ (aeval t).toRingHom z = 0) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) z := by
  let S := Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)
  let φ : MvPolynomial (Fin r) ℤ →+* S :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S)).toRingHom
  have hφ : (algebraMap S L).comp φ = (aeval t).toRingHom := MvPolynomial.ringHom_ext (fun _ => by simp)
    (fun j => by simp [φ])
  refine ⟨W.map φ, hW.map φ, ?_⟩
  rw [Polynomial.eval₂_map, hφ, hz]

theorem w722959 {G : ℕ → ℕ} (w890316 : v074912.v801307 G) (E : w198150) {ι : Type} (v : ι → E.K) {g : ℕ}
    (w573381 : ∀ o, w854558 g E.y (v o)) (p : MvPolynomial ι ℤ) (hp : v992012 g p) :
    w854558 (G g) E.y (aeval v p) := by
  refine (w890316 E g ι).1 v _ w573381 ⟨p, 1, hp, ?_, by simp, by simp⟩
  simpa using w961192 (σ := ι) (g := g) 1 (by simp [Nat.one_le_two_pow])

theorem w582989 (hA : w752532) (hB : w556880) (hC : w034100)
    (hD : w612677) {G : ℕ → ℕ} (hG : w767388 G) (hT : w439130.w611278.w960669.v483322 G) (E : w198150) (s ρ : ℕ)
    {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι)
    (T : E.τ → α) (hw : E.w889322 s w) (hcard : card α + card β + ρ ≤ s) (w437934 : w ∘ θ ∘ T = E.y)
    (w313712 : ∃ a, w (θ a) = 1) (hu : w ∘ u ≠ 0) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (Z : L)
    (w512847 : Transcendental E.K Z) : ∃ n, Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u Z n) := by
  classical
  obtain ⟨a₀, ha₀⟩ := w313712
  obtain ⟨⟨⟨-, w890316, -, w886360, w362630, -, -, -, -, -, hInt, -⟩, -⟩, -, -, w790653, hPL, -⟩ := id hT
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨hind, hbasis⟩ := hA E L Z w512847
  let E' : w198150 := w198150.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i)) hind
  set lt : Option ι → L := w223371 Z w with hlt
  have hs1 : 1 ≤ s := by have := Fintype.card_pos_iff.mpr ⟨a₀⟩; omega
  have w984976 : ∀ o, w854558 s E'.y (lt o) := by
    rintro (_ | l)
    · exact w968506 hs1 (w385598 E'.y none)
    · exact w628063 Z (hw.2.2 l)
  have hX1 : ∀ o : Option ι, v992012 1 (X o : MvPolynomial (Option ι) ℤ) := fun o =>
    (w951798 (Option ι) (Option ι) 1 1 0 0).2.2.1 o
  have w817876 : ∀ g : ℕ, v992012 g (1 : MvPolynomial (Option ι) ℤ) := fun g => by
    simpa using w961192 (σ := Option ι) (g := g) 1 (by simp [Nat.one_le_two_pow])
  set pr : β × α × α → L := w335257 ρ θ u lt with hpr
  set sp : β × α × α → MvPolynomial (Option ι) ℤ := w335257 ρ θ u (X : Option ι → MvPolynomial (Option ι) ℤ)
    with w304222
  have w217862 : ∀ q, v992012 (s + 3) (sp q) := fun q =>
    w175792 (by omega) (w558296 (w558296 (w558296 (hX1 _) (hX1 _))
      (w018077 (hX1 _) ρ)) (hX1 _))
  have w863943 : ∀ q, aeval lt (sp q) = pr q := fun q => by simp [w304222, hpr, w335257]
  set w555256 : Option ι → MvPolynomial (Option ι) ℤ := fun o => o.elim (X none) fun l => X none * X (some l)
    with w878802
  have w304468 : ∀ o, v992012 (s + 3) (w555256 o) := by
    rintro (_ | l)
    · exact w175792 (by omega) (hX1 none)
    · exact w175792 (by omega) (w558296 (hX1 none) (hX1 (some l)))
  set c : Option ι → E.K := fun o => o.elim 1 w with w215133
  set xs : Option ι → L := fun o => Z * algebraMap E.K (L) (c o) with w511502
  have w776896 : ∀ o, aeval lt (w555256 o) = xs o := by
    rintro (_ | l) <;> simp [w878802, w511502, w215133, hlt, w223371]
  have w624364 : ∀ o, w854558 (s + 3) E'.y (lt o) := fun o => w968506 (by omega) (w984976 o)
  have hquot : ∀ (p : MvPolynomial (Option ι) ℤ), v992012 (s + 3) p → w854558 (G (s + 3)) E'.y (aeval lt p) :=
    fun p hp => w722959 w890316 E' lt w624364 p hp
  set g1 := G^[4] s with hg1
  have w260104 : G (s + 3) ≤ g1 := w767388.v073861 hG (i := 3) (w767388.w877084 hG 3 s)
  have w917250 : s ≤ g1 := w767388.w016201 hG 4 s
  have w346044 : Fintype.card E'.τ ≤ g1 := by
    change Fintype.card (Option E.τ) ≤ g1
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.1).trans ((w767388.w877084 hG 1 s).trans (w767388.w324033 hG (by norm_num) le_rfl))
  have w216844 : Fintype.card (β × α × α) ≤ g1 := by
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    have h1 : Fintype.card β * Fintype.card α ≤ G^[1] s :=
      w767388.v904578 hG (i := 0) (by simp; omega) (by simp; omega)
    have h2 : Fintype.card β * Fintype.card α * Fintype.card α ≤ G^[2] s :=
      w767388.v904578 hG h1 (by have := w767388.w016201 hG 1 s; omega)
    exact h2.trans (w767388.w324033 hG (by norm_num) le_rfl)
  have w349006 : Fintype.card (Option ι) ≤ g1 := by
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.2.1).trans ((w767388.w877084 hG 1 s).trans (w767388.w324033 hG (by norm_num) le_rfl))
  have w787003 : E'.w889322 g1 pr := ⟨w346044, w216844, fun q => w968506 w260104 (by rw [← w863943]; exact hquot _ (w217862 q))⟩
  have w809008 : ∀ k, g1 ≤ k → E'.w889322 k xs := fun k hk => ⟨w346044.trans hk, w349006.trans hk, fun o =>
    w968506 (w260104.trans hk) (by rw [← w776896]; exact hquot _ (w304468 o))⟩
  obtain ⟨r, ℓ, hℓ, w261015, w255583, w373333⟩ := w790653 E' g1 Empty (β × α × α) Empty.elim pr
    ⟨w346044, by simp, fun e => e.elim⟩ w787003
  set t : Fin r → L := fun k => ∑ q, (ℓ k q : L) * pr q with ht
  have w932184 : AlgebraicIndependent ℚ t := w003836 w255583
  have w774699 : pr (i₀, a₀, a₀) = Z * algebraMap E.K (L) (w (u i₀)) := by
    simp [hpr, w335257, hlt, w223371, ha₀]
  have w582792 : ∀ i, pr (i₀, a₀, T i) =
      Z * algebraMap E.K (L) (w (u i₀)) * algebraMap E.K (L) (E.y i) := by
    intro i
    have h : w (θ (T i)) = E.y i := congrFun w437934 i
    simp [hpr, w335257, hlt, w223371, ha₀, h]
  obtain ⟨w367731, w880232, w996302⟩ := hbasis s ι w (u i₀) r t (fun l => hw.2.2 l) hi₀ w932184
    (by rw [← w774699]; exact w373333 _) (fun i => by rw [← w582792]; exact w373333 _)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  set a : Fin (n + 2) → E.K := fun j => ∑ q, (ℓ j q : E.K) * (w (u q.1) * w (θ q.2.1) ^ ρ * w (θ q.2.2))
    with w112074
  have w630299 : t = fun j => Z * algebraMap E.K L (a j) := by
    funext j
    simp only [ht, w112074, hpr, w335257, hlt, w223371, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Option.elim]
    ring
  have w644179 : AlgebraicIndependent ℚ (fun j => Z * algebraMap E.K L (a j)) := w630299 ▸ w932184
  have w183303 : ∀ o, IsAlgebraic (gen t) (xs o) := by
    rintro (_ | l)
    · simpa [w511502, w215133] using w880232
    · exact w996302 l
  have w098827 : ∀ o, ∃ (e : ℕ) (h : MvPolynomial (Fin (n + 2)) ℤ) (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      e ≤ G (G g1) ∧ h.IsHomogeneous e ∧ v992012 (G (G g1)) h ∧ aeval t h ≠ 0 ∧ W.Monic ∧
        w596923 ((G (G g1) + 1) ^ 2) W ∧ W.eval₂ (aeval t).toRingHom (aeval t h * xs o) = 0 := by
    intro o
    have hnot : ¬ AlgebraicIndependent (gen t) fun _ : Unit => xs o := by
      rw [algebraicIndependent_unique_type_iff]
      exact fun h => h (w183303 o)
    obtain ⟨P, hPb, hP0, i, hPi⟩ := w886360 E' (G g1) (Fin (n + 2)) Unit t (fun _ => xs o) w261015
      ⟨w261015.1, by rw [Fintype.card_unit]; have := w767388.v269580 hG g1; omega, fun _ => ((w809008 (G g1) (w767388.v269580 hG g1).le).2.2 o)⟩ hnot
    cases i
    rw [w630299] at hP0 hPi ⊢
    exact hB E.K L Z w512847 (n + 2) (G (G g1)) a (c o) P w644179 hPb hP0 hPi
  choose e h W he hhom w513270 w767044 w939007 w703229 hWr using w098827
  set d : MvPolynomial (Fin (n + 2)) ℤ := ∏ o, h o with w760176
  set w644468 : ℕ := ∑ o, e o with w986876
  have w361484 : d.IsHomogeneous w644468 := IsHomogeneous.prod _ _ _ fun o _ => hhom o
  have w579870 : aeval t d ≠ 0 := by
    rw [w760176, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun o _ => w767044 o
  set cof : Option ι → MvPolynomial (Fin (n + 2)) ℤ := fun o => ∏ o' ∈ Finset.univ.erase o, h o' with w473490
  have w596826 : ∀ o, d = cof o * h o := fun o => (Finset.prod_erase_mul _ _ (Finset.mem_univ o)).symm
  set x' : Option ι → L := fun o => aeval t d * xs o with hx'
  have hQ : ∀ o, ((W o).scaleRoots (cof o)).Monic ∧
      ((W o).scaleRoots (cof o)).eval₂ (aeval t).toRingHom (x' o) = 0 := by
    intro o
    refine ⟨(Polynomial.monic_scaleRoots_iff _).2 (w939007 o), ?_⟩
    have h1 := Polynomial.scaleRoots_eval₂_mul (p := W o) (aeval t).toRingHom (aeval t (h o) * xs o) (cof o)
    rw [hWr o, mul_zero] at h1
    have h2 : x' o = (aeval t).toRingHom (cof o) * (aeval t (h o) * xs o) := by
      simp only [hx', AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [w596826 o, map_mul, mul_assoc]
    rw [h2, h1]
  obtain ⟨nn, hnn, hprim⟩ := hPL E' (G g1) (Fin (n + 2)) (Option ι) t xs w261015
    (w809008 (G g1) (w767388.v269580 hG g1).le) w183303
  obtain ⟨F, w115941, w487962⟩ := v633926 w932184 x' nn (fun o => (W o).scaleRoots (cof o))
    (fun o => (hQ o).1) (fun o => (hQ o).2)
  set y : L := ∑ o, (nn o : L) * x' o with hy
  have w634568 : y = aeval t d * ∑ o, (nn o : L) * xs o := by
    rw [hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_; simp only [hx']; ring
  set b : E.K := aeval a d * ∑ o, (nn o : E.K) * c o with hb
  have hyb : y = Z ^ (w644468 + 1) * algebraMap E.K L b := by
    rw [w634568, w630299, w556880.w306198 w361484 Z a, hb, map_mul, map_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [w511502, map_mul, map_intCast]
    ring
  have w196020 := hC E.K L Z w512847 (n + 2) (w644468 + 1) a b F w115941 (by intro P; rw [← hyb, ← w630299]; exact w487962 P)
  obtain ⟨N, w353565, w595136, w729679, w106157⟩ := w231377 hG hInt w362630 E' (G g1) (n + 2) t w261015 pr
    (w216844.trans (w767388.v269580 hG g1).le) (fun q => w968506 (w767388.v269580 hG g1).le (w787003.2.2 q)) w373333
  set w548667 : Fin (n + 2) → MvPolynomial (Option ι) ℤ := fun j => ∑ q, C (ℓ j q) * sp q with hfp
  have w114693 : ∀ j, aeval lt (w548667 j) = t j := fun j => by simp [hfp, ht, w863943, map_sum]
  set Y : MvPolynomial (Option ι) ℤ := aeval w548667 d * ∑ o, C (nn o : ℤ) * w555256 o with hY
  have hcomp : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval lt (aeval w548667 p) = aeval t p := fun p => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun i => aeval lt (w548667 i)) = t from funext w114693]
  have w082042 : aeval lt Y = y := by
    rw [hY, map_mul, hcomp, w634568, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [map_mul, w776896]
    simp
  have hgen : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval t p ∈ gen t := fun p => by
    induction p using MvPolynomial.induction_on with
    | C m => simpa using intCast_mem (gen t) m
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
  have w982720 : ∀ o, lt o ∈ IntermediateField.adjoin (gen t) {y} := by
    have hdm : aeval t d ∈ IntermediateField.adjoin (gen t) {y} :=
      IntermediateField.algebraMap_mem _ (⟨aeval t d, hgen d⟩ : gen t)
    have w370961 : ∑ o, (nn o : L) * xs o ∈ IntermediateField.adjoin (gen t) {y} := by
      have : ∑ o, (nn o : L) * xs o = y / aeval t d := by rw [w634568]; field_simp
      rw [this]
      exact div_mem (IntermediateField.mem_adjoin_simple_self _ _) hdm
    have hle := (IntermediateField.adjoin_simple_le_iff).2 w370961
    have w716988 : ∀ o, xs o ∈ IntermediateField.adjoin (gen t) {y} := fun o => hle (hprim o)
    rintro (_ | l)
    · simpa [w511502, w215133, hlt, w223371] using w716988 none
    · have : lt (some l) = xs (some l) / xs none := by
        simp only [w511502, w215133, hlt, w223371, Option.elim, map_one, mul_one]
        field_simp [w512847.ne_zero]
      rw [this]
      exact div_mem (w716988 _) (w716988 _)
  have it : ∀ k, G (G^[k] s) = G^[k + 1] s := fun k => (Function.iterate_succ_apply' G k s).symm
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun hx hij => w767388.up hG hx hij
  have w130187 : ∀ k, s ≤ G^[k] s := fun k => w767388.w016201 hG k s
  have w624511 : s + 3 ≤ G^[3] s := w767388.w877084 hG 3 s
  have w417284 : G g1 = G^[5] s := it 4
  have w688451 : G (G g1) = G^[6] s := by rw [w417284, it]
  have w938446 : ∀ j, v992012 (G^[7] s) (w548667 j) := fun j => by
    have w220495 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), v992012 (G^[5] s + (s + 3)) (C (ℓ j q) * sp q) :=
      fun q _ => w558296 (w961192 _ ((hℓ j q).trans (by rw [w417284]; exact Nat.lt_two_pow_self.le))) (w217862 q)
    refine w175792 ?_ (w589133 Finset.univ _ w220495).1
    rw [Finset.card_univ]
    exact w767388.v707039 hG (w767388.v707039 hG (i := 5) le_rfl (up w624511 (by norm_num))) (up w216844 (by norm_num))
  have hdb : v992012 (G^[7] s) d := by
    refine w175792 ?_ (w589133 Finset.univ h fun o _ => w513270 o).2
    rw [Finset.card_univ, w688451]
    exact w767388.v904578 hG (up w349006 (by norm_num)) le_rfl
  have w042158 : v992012 (G^[9] s) (aeval w548667 d) := by
    refine w175792 ?_ ((w951798 (Fin (n + 2)) (Option ι) (G^[7] s) (G^[7] s) d 0).2.2.2.2.2.2.2.2.2.2.2.1
      hdb w548667 w938446)
    exact w767388.v707039 hG (i := 8) (up le_rfl (by norm_num)) (w767388.v904578 hG le_rfl le_rfl)
  have w718680 : v992012 (G^[8] s) (∑ o, C (nn o : ℤ) * w555256 o) := by
    have w220495 : ∀ o ∈ (Finset.univ : Finset (Option ι)), v992012 (G^[6] s + (s + 3)) (C (nn o : ℤ) * w555256 o) :=
      fun o _ => w558296 (w961192 _ ((hnn o).trans (by rw [w688451]; exact Nat.lt_two_pow_self.le))) (w304468 o)
    refine w175792 ?_ (w589133 Finset.univ _ w220495).1
    rw [Finset.card_univ]
    exact w767388.v707039 hG (w767388.v707039 hG (i := 6) le_rfl (up w624511 (by norm_num))) (up w349006 (by norm_num))
  have w099323 : v992012 (G^[10] s) Y :=
    w175792 (w767388.v707039 hG (i := 9) le_rfl (up le_rfl (by norm_num))) (w558296 w042158 w718680)
  have w387280 : w854558 (G^[11] s) E'.y y := by
    rw [← w082042, ← it]
    exact w722959 w890316 E' lt (fun o => w968506 (w130187 10) (w984976 o)) Y w099323
  have w162272 : E'.w889322 (G^[11] s) t := w198150.w889322.mono' w261015 (by rw [w417284]; exact up le_rfl (by norm_num))
  have w110784 := w638455 t F w115941 y ((w487962 F).2 dvd_rfl)
  have w172889 : w596923 (G^[51] s) F := by
    have := hD G hG hT E' (G^[11] s) (n + 2) t y w162272 w932184 w387280 w110784 F w115941 w487962
    rwa [← Function.iterate_add_apply] at this
  have hn : n + 2 ≤ G^[5] s := by have := w261015.2.1; simp only [Fintype.card_fin] at this; rwa [w417284] at this
  have hed : w644468 + 1 ≤ G^[8] s := by
    have h1 : w644468 ≤ Fintype.card (Option ι) * G^[6] s := by
      rw [w986876, ← w688451]
      simpa [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ e _ fun o _ => he o
    exact w767388.v707039 hG (h1.trans (w767388.v904578 hG (up w349006 (by norm_num)) le_rfl))
      (up (hs1.trans (w130187 0)) (by norm_num))
  have hN : N ≤ G^[14] s := by have := w729679; rwa [w417284, ← Function.iterate_add_apply] at this
  have w631782 : ∀ q, w596923 (G^[14] s) (w353565 q) := fun q => by
    have := (w106157 q).2.1; rwa [w417284, ← Function.iterate_add_apply] at this
  have toS : ∀ {x k : ℕ}, x ≤ G^[k] s → k ≤ 99 ^ 2 → x ≤ G^[99 ^ 2] s := fun hx hk => up hx hk
  have hsize : n + (w644468 + 1) + N ≤ G^[99 ^ 2] s :=
    toS (w767388.v707039 hG (i := 14) (w767388.v707039 hG (i := 13) (up (i := 5) (by omega) (by norm_num))
      (up hed (by norm_num))) hN) (by norm_num)
  refine ⟨n, ⟨⟨w644468 + 1, F, ℓ, N, y, Y, 1,
    ⟨hsize, w979175 (toS le_rfl (by norm_num)) w172889,
      fun j q => (hℓ j q).trans (toS (le_of_eq w417284) (by norm_num)),
      w175792 (toS le_rfl (by norm_num)) w099323, w961192 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)⟩,
    ⟨Nat.succ_pos _, w595136, by rw [map_one]; exact one_ne_zero⟩, w115941, w196020, w932184, w487962,
    fun q => ⟨w353565 q, (w106157 q).1, w979175 (toS le_rfl (by norm_num)) (w631782 q), (w106157 q).2.2⟩,
    ⟨by rw [map_one, map_one, one_mul]; exact w082042.symm, w982720⟩⟩⟩⟩

public theorem w887866 (hA : w752532) (hB : w556880) (hC : w034100)
    (hD : w612677) : w183419 := by
  intro G hG hT E s ρ ι α β _ _ _ _ w θ u T hw hcard w437934 w313712 hu
  obtain ⟨n, hn⟩ := w582989 hA hB hC hD hG hT E s ρ w θ u T hw hcard w437934 w313712 hu
    (RatFunc E.K) RatFunc.X RatFunc.transcendental_X
  exact ⟨RatFunc E.K, inferInstance, inferInstance, inferInstance, RatFunc.X, n, RatFunc.transcendental_X, hn⟩


end w183419

open w183419 in
public theorem w843051 : w183419 :=
  w887866 w682649 w891275 w322050 w279332

end w439130.w611278.w960669.w827218
