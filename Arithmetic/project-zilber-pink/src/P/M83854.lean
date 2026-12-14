import Mathlib
import P.M83831
import P.M62595
import P.M22590
import P.M90807
import P.M40863
import P.M11879
import P.M03001
import P.M78230

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.Z.w798481

open w099071 (w528275 w974330 w687955)
open Classical

theorem w454679 {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : w733392.w386165 A B) (w755951 : w982839)
    (w686731 : w211692.w578116) (hK2 : v952115) (w053404 : w513889) (w156710 : w961996) (n : ℕ) (ih : ∀ n' < n, w847755 n') :
    w470925 n := by
  intro K0 hK0 x r w359813 halg
  by_cases hrn : r < n
  · obtain ⟨x', T, w145145, a, w413139, -, w796950, hrk, hT, w391614, w000881⟩ :=
      hK2 A B hA hU w755951 n K0 hK0 x r hrn w359813 halg
    rw [← hrk]
    refine w156710 w686731 n ih K0 hK0 x' r w796950 T w145145 a w413139 hT w391614 ?_
    filter_upwards [w000881] with m hm
    obtain ⟨w800729, g, z, w691869, w333658⟩ := hm
    exact ⟨w800729, g, z, w691869, w333658, w053404 w686731 n K0 hK0 T w145145 a (w754429 w413139) g z (x' m) w800729 w691869 w333658⟩
  · have h1 : (n : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast (not_lt.mp hrn)
    exact le_trans h1 le_self_add

theorem w118541 {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : w733392.w386165 A B) (w755951 : w982839)
    (w686731 : w211692.w578116) (hK1 : v575289) (hK2 : v952115) (w053404 : w513889) (w156710 : w961996) : ∀ n, w847755 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact hK1 n (w454679 hA hU w755951 w686731 hK2 w053404 w156710 n ih)

theorem w037328 : w923414 := by
  intro w686731 hK1 hK2 w053404 w156710 A B hA hU w755951 n
  exact w118541 hA hU w755951 w686731 hK1 hK2 w053404 w156710 n

theorem w660418 (z : ℂ) : w528275 1 z z := by
  obtain ⟨τ, hτ⟩ := w099071.J.w124687 z
  exact ⟨τ, τ, by simp, hτ.symm, hτ.symm⟩

theorem w556940 {n : ℕ} (Y : Set (Fin n → ℂ)) : w211692.w497635 Y n :=
  ⟨Finset.univ, by simp, fun i =>
    Or.inr ⟨i, Finset.mem_univ i, 1, fun x _ => w660418 (x i)⟩⟩

theorem w718033 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : w211692.w455328 q ≤ n := by
  unfold w211692.w455328
  have h1 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q) ≤
      Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ q) Ideal.Quotient.mk_surjective
  have h2 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  rw [h2] at h1
  have h3 := Cardinal.toNat_le_toNat h1 Cardinal.natCast_lt_aleph0
  simpa using h3

theorem w000328 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) :
    -(n : ℤ) ≤ w211692.w316019 q ∧ w211692.w316019 q ≤ n := by
  unfold w211692.w316019
  have h1 : sInf {r : ℕ | w211692.w497635 (w687955 q) r} ≤ n := Nat.sInf_le (w556940 _)
  have h2 := w718033 q
  generalize sInf {r : ℕ | w211692.w497635 (w687955 q) r} = s at h1 ⊢
  generalize w211692.w455328 q = d at h2 ⊢
  constructor <;> omega

theorem w649080 : w211692.Z.w306342 := by
  intro w512847 n p hp
  choose Qs hQs hcov using fun e : ℤ => w512847 n p hp e
  refine Set.Finite.subset ((Finset.Icc (-(n : ℤ) + 1) (n + 1)).finite_toSet.biUnion
    fun e _ => (Qs e).finite_toSet) ?_
  rintro q ⟨hq, hpq, w808703⟩
  have hb := w000328 q
  obtain ⟨q', w826017, w402867⟩ := hcov (w211692.w316019 q + 1) q hq hpq (by omega)
  have w943400 : q' = q := by
    by_contra w713276
    have hlt : q' < q := lt_of_le_of_ne w402867 w713276
    have h1 := w808703 q' (hQs _ q' w826017).1 (hQs _ q' w826017).2.1 hlt
    have h2 := (hQs _ q' w826017).2.2
    omega
  rw [w943400] at w826017
  exact Set.mem_biUnion (x := w211692.w316019 q + 1)
    (by rw [Finset.coe_Icc, Set.mem_Icc]; constructor <;> omega) (Finset.mem_coe.mpr w826017)


theorem w808587 {N M : ℕ} {x y w : ℂ} (h1 : w528275 N x y) (h2 : w528275 M y w) :
    ∃ K : ℕ, w528275 K x w :=
  w099071.J.w491538 N M x y w h1 h2

theorem w802896 {N : ℕ} {x y : ℂ} (h : w528275 N x y) (hx : w974330 x) : w974330 y :=
  (w099071.J.w546346 N x y h).1 hx

theorem w979180 {N : ℕ} {x : ℂ} (hN : 2 ≤ N) (h : w528275 N x x) : w974330 x :=
  (w099071.J.w128835 x).2 ⟨N, hN, h⟩

theorem w709853 {x : ℂ} (hx : w974330 x) : x ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨N, hN, h⟩ := (w099071.J.w128835 x).1 hx
  exact w099071.C.w340488 N hN x h

theorem w712734 (s : Finset ℂ) :
    Countable (IntermediateField.adjoin ℚ (s : Set ℂ)) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le (F := ℚ) (s : Set ℂ)).trans ?_
  exact sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl

theorem w940105 (s : Finset ℂ) : (IntermediateField.adjoin ℚ (s : Set ℂ)).FG := ⟨s, rfl⟩

theorem w417590 {n : ℕ} (x : Fin n → ℂ) (r : ℕ) :
    w608633 x r ↔ ∃ T : Finset (Fin n), T.card ≤ r ∧
      ∀ i, w974330 (x i) ∨ ∃ a ∈ T, ∃ N : ℕ, w528275 N (x a) (x i) := by
  unfold w608633 w211692.w497635
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with ⟨c, hc, hcx⟩ | ⟨a, ha, N, hN⟩
    · left
      rw [hcx x (Set.mem_singleton x)]
      exact hc
    · exact Or.inr ⟨a, ha, N, hN x (Set.mem_singleton x)⟩
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with hc | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨x i, hc, fun y hy => by rw [Set.mem_singleton_iff.mp hy]⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hN⟩

theorem w652806 {n : ℕ} (w740703 : w921263) (w117862 : w293061) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : p.IsPrime) (T' : Finset (Fin n)) (hT' : w507715 p T') :
    ∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ w687955 p, w099071.v667774 N y i k := by
  intro i hi k hk N w264725
  obtain ⟨x, hxV, -, hxg⟩ := w740703 n p hp _ (w712734 ∅)
  have w217862 := (w117862 n p hp x hxV hxg).2
  have hrel := w264725 x hxV
  have hle : w608633 x (T'.card - 1) := by
    rw [w417590]
    by_cases hik : i = k
    · rw [← hik] at hrel
      have w672386 : w974330 (x i) := w979180 (hrel.2 rfl) hrel.1
      refine ⟨T'.erase i, by rw [Finset.card_erase_of_mem hi], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hai : a = i
        · rw [hai] at haM
          exact Or.inl (w802896 (haM x hxV) w672386)
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hai, ha⟩, M, haM x hxV⟩
    · refine ⟨T'.erase k, by rw [Finset.card_erase_of_mem hk], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hak : a = k
        · rw [hak] at haM
          obtain ⟨K, hK⟩ := w808587 hrel.1 (haM x hxV)
          exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩, K, hK⟩
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hak, ha⟩, M, haM x hxV⟩
  have h1 : w211692.w497635 (w687955 p) (T'.card - 1) := (w217862 _).mpr hle
  have h2 := Nat.sInf_le (show T'.card - 1 ∈ {r : ℕ | w211692.w497635 (w687955 p) r} from h1)
  rw [← hT'.2] at h2
  have h3 : 0 < T'.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

noncomputable def v625225 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) : Fin T'.card → ℂ :=
  fun a => u (T'.equivFin.symm a)

theorem w189956 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) (ht : t ∈ T') :
    v625225 T' u (T'.equivFin ⟨t, ht⟩) = u t := by
  simp [v625225]

noncomputable def w883529 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    Finset (Fin T'.card) :=
  if h : t ∈ T' then {T'.equivFin ⟨t, h⟩}
  else if h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, w528275 M (u b) (u t) then
    {T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩}
  else ∅

theorem w102550 {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    (w883529 T' u t).card ≤ 1 := by
  unfold w883529
  split_ifs <;> simp

theorem w276130 {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : w419732 (w687955 p) T') {u : Fin n → ℂ} (hu : u ∈ w687955 p) {r : ℕ} (hr : w608633 u r) :
    w608633 (v625225 T' u) r := by
  rw [w417590] at hr ⊢
  obtain ⟨w193074, hTm, w217862⟩ := hr
  refine ⟨w193074.biUnion (w883529 T' u), ?_, fun j => ?_⟩
  · refine le_trans Finset.card_biUnion_le (le_trans ?_ hTm)
    calc ∑ t ∈ w193074, (w883529 T' u t).card ≤ ∑ _t ∈ w193074, 1 :=
          Finset.sum_le_sum fun t _ => w102550 T' u t
      _ = w193074.card := by simp
  · rcases w217862 (T'.equivFin.symm j) with w672386 | ⟨t, ht, N, hN⟩
    · exact Or.inl w672386
    · by_cases htT : t ∈ T'
      · refine Or.inr ⟨T'.equivFin ⟨t, htT⟩, Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, N, ?_⟩
        · unfold w883529
          rw [dif_pos htT]
          exact Finset.mem_singleton_self _
        · rw [w189956]
          exact hN
      · by_cases h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, w528275 M (u b) (u t)
        · obtain ⟨K, hK⟩ := w808587 h2.choose_spec.2.choose_spec hN
          refine Or.inr ⟨T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩,
            Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, K, ?_⟩
          · unfold w883529
            rw [dif_neg htT, dif_pos h2]
            exact Finset.mem_singleton_self _
          · rw [w189956]
            exact hK
        · rcases hT t with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
          · rw [hcx u hu] at hN
            exact Or.inl (w802896 hN hc)
          · exact absurd ⟨a, ha, M, haM u hu⟩ h2

theorem w763076 {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ]
    (S1 : IntermediateField K1 ℂ) (w649985 : IntermediateField K2 ℂ) (h : ∀ z ∈ S1, z ∈ w649985) {y : ℂ}
    (hy : IsAlgebraic S1 y) : IsAlgebraic w649985 y := by
  let i : S1 →+* w649985 :=
    { toFun := fun a => ⟨a.1, h a.1 a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  obtain ⟨P, hP, w595624⟩ := hy
  refine ⟨P.map i, (Polynomial.map_ne_zero_iff i.injective).mpr hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at w595624
  have hc : (algebraMap w649985 ℂ).comp i = algebraMap S1 ℂ := RingHom.ext fun _ => rfl
  rw [hc]
  exact w595624

theorem w408641 {n : ℕ} (w240912 : w811975) {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : w419732 (w687955 p) T') {u : Fin n → ℂ} (hu : u ∈ w687955 p) (K0 : IntermediateField ℚ ℂ) :
    ∀ z ∈ Set.range u, IsAlgebraic (IntermediateField.adjoin K0 (Set.range (v625225 T' u))) z := by
  set E := IntermediateField.adjoin K0 (Set.range (v625225 T' u)) with hE
  let w725258 : IntermediateField E ℂ := algebraicClosure E ℂ
  have w475601 : ∀ z ∈ E, z ∈ w725258 := fun z hz => by
    have h1 : IsAlgebraic E (algebraMap E ℂ ⟨z, hz⟩) := isAlgebraic_algebraMap _
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr h1
  have hqb : ∀ z ∈ algebraicClosure ℚ ℂ, z ∈ w725258 := fun z hz => by
    have h1 : IsAlgebraic ℚ z := (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).mp hz
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr (h1.tower_top E)
  have w148147 : ∀ y : ℂ, IsAlgebraic w725258 y → IsAlgebraic E y := fun y hy => hy.restrictScalars (R := E)
  let w835679 : IntermediateField w099071.w340002 ℂ :=
    { carrier := (w725258 : Set ℂ)
      mul_mem' := fun ha hb => w725258.mul_mem ha hb
      one_mem' := w725258.one_mem
      add_mem' := fun ha hb => w725258.add_mem ha hb
      zero_mem' := w725258.zero_mem
      algebraMap_mem' := fun z => hqb z z.2
      inv_mem' := fun x hx => w725258.inv_mem hx }
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ T'
  · have h1 : u j ∈ E := by
      apply IntermediateField.subset_adjoin
      exact ⟨T'.equivFin ⟨j, hj⟩, w189956 T' u j hj⟩
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (w475601 _ h1)
  · rcases hT j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
    · rw [← hcx u hu] at hc
      exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (hqb _ (w709853 hc))
    · have h1 := w240912 M (u a) (u j) (haM u hu)
      have hua : u a ∈ w725258 := w475601 _ (IntermediateField.subset_adjoin _ _
        ⟨T'.equivFin ⟨a, ha⟩, w189956 T' u a ha⟩)
      have hle : IntermediateField.adjoin w099071.w340002 {u a} ≤ w835679 :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hua)
      exact w148147 _ (w763076 _ w725258 (fun z hz => hle hz) h1)

theorem w242810 {n : ℕ} (w182633 : w211692.S.w268760) (w240912 : w811975) {p : Ideal (MvPolynomial (Fin n) ℂ)}
    {T' : Finset (Fin n)} (hT : w419732 (w687955 p) T') {u : Fin n → ℂ} (hu : u ∈ w687955 p)
    (K0 : IntermediateField ℚ ℂ) :
    w211692.v857391 K0 (Set.range u) ≤ w211692.v857391 K0 (Set.range (v625225 T' u)) := by
  have h := w182633 K0 ℂ (Set.range u) (Set.range (v625225 T' u)) (w408641 w240912 hT hu K0)
  rw [← h]
  exact Matroid.eRk_mono _ Set.subset_union_left

theorem w256977 {K0 : Type} [Field K0] [Algebra K0 ℂ] [Algebra K0 (v895175 ℂ)]
    (h0 : ∀ a : K0, algebraMap K0 (v895175 ℂ) a =
      (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ a) : v895175 ℂ))
    {σ : Type} (v : σ → ℕ → ℂ) (F : MvPolynomial σ K0) :
    MvPolynomial.aeval (fun a => (Filter.Germ.ofFun (v a) : v895175 ℂ)) F =
      (Filter.Germ.ofFun (fun m => MvPolynomial.aeval (fun a => v a m) F) : v895175 ℂ) := by
  induction F using MvPolynomial.induction_on
  next a =>
    simp only [MvPolynomial.aeval_C, h0]
  next f g hf hg =>
    simp only [map_add, hf, hg]
    rfl
  next f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, hf]
    rfl

theorem w029102 {K L : Type} [Field K] [Field L] [Algebra K L] {ι : Type} (v : ι → L)
    (d : ℕ) (w578199 : ∀ S : Finset ι, S.card = d + 1 → ¬ AlgebraicIndependent K (fun a : S => v a)) :
    (AlgebraicIndependent.matroid K L).eRk (Set.range v) ≤ d := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid K L).exists_isBasis' (Set.range v)
  have hIc := hI.encard_eq_eRk
  have hk : ((d + 1 : ℕ) : ℕ∞) ≤ I.encard := by
    rw [hIc]
    push_cast
    exact Order.add_one_le_of_lt hlt
  obtain ⟨J, hJI, w380577⟩ := Set.exists_subset_encard_eq hk
  have w435797 : AlgebraicIndependent K (fun z : J => (z : L)) := hI.indep.subset hJI
  have w353089 : J ⊆ Set.range v := hJI.trans hI.subset
  have w621630 : J.Finite := Set.finite_of_encard_eq_coe w380577
  have w173942 : J.Nonempty := Set.nonempty_of_encard_ne_zero (by rw [w380577]; simp)
  obtain ⟨z0, w333658⟩ := w173942
  obtain ⟨i0, -⟩ := w353089 w333658
  have : Nonempty ι := ⟨i0⟩
  have hg : ∀ z ∈ J, v (Function.invFun v z) = z := fun z hz => Function.invFun_eq (w353089 hz)
  let S : Finset ι := w621630.toFinset.image (Function.invFun v)
  have hinj : Set.InjOn (Function.invFun v) J := fun z hz z' hz' h => by
    rw [← hg z hz, ← hg z' hz', h]
  have hS : S.card = d + 1 := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj)]
    have h1 := w621630.encard_eq_coe_toFinset_card
    rw [w380577] at h1
    exact_mod_cast h1.symm
  apply w578199 S hS
  have hS' : ∀ a ∈ S, v a ∈ J ∧ Function.invFun v (v a) = a := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    have hzJ : z ∈ J := (Set.Finite.mem_toFinset w621630).mp hz
    rw [hg z hzJ]
    exact ⟨hzJ, rfl⟩
  let φ : S → J := fun a => ⟨v a, (hS' a.1 a.2).1⟩
  have hφ : Function.Injective φ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h1 : v a = v b := congrArg Subtype.val h
    apply Subtype.ext
    change a = b
    rw [← (hS' a ha).2, ← (hS' b hb).2, h1]
  exact w435797.comp φ hφ

theorem w568063 {K0 : IntermediateField ℚ ℂ} {m : ℕ} (x : ℕ → Fin m → ℂ) (d : ℕ)
    (w578199 : ∀ S : Finset (Fin m), S.card = d + 1 → ∃ F : MvPolynomial S K0, F ≠ 0 ∧
      ∀ k, MvPolynomial.aeval (fun a : S => x k a) F = 0) :
    w981450 K0 (Set.range (w141639 x)) ≤ d := by
  letI : Algebra K0 (v895175 ℂ) := (w260469.comp (algebraMap K0 ℂ)).toAlgebra
  refine w029102 (K := K0) (w141639 x) d ?_
  intro S hS hind
  obtain ⟨F, hF, w164261⟩ := w578199 S hS
  apply hF
  refine (algebraicIndependent_iff.mp hind) F ?_
  have h1 := w256977 (K0 := K0) (fun _ => rfl) (fun (a : S) (k : ℕ) => x k a) F
  have h2 : (fun a : S => w141639 x a) =
      (fun a : S => (Filter.Germ.ofFun (fun k => x k a) : v895175 ℂ)) := rfl
  rw [h2, h1]
  simp only [w164261]
  rfl

theorem w547718 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) {m : ℕ} (e : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : S.card = w211692.w455328 p + 1) :
    ∃ G : MvPolynomial S ℂ, G ≠ 0 ∧ MvPolynomial.rename (fun a : S => e a) G ∈ p := by
  by_contra hcon
  have w533221 : ∀ G : MvPolynomial S ℂ, G ≠ 0 → MvPolynomial.rename (fun a : S => e a) G ∉ p :=
    fun G hG hmem => hcon ⟨G, hG, hmem⟩
  have key : ∀ G : MvPolynomial S ℂ,
      MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G =
        Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
    intro G
    calc MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G
        = MvPolynomial.aeval ((fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i)) ∘
            fun a : S => e a) G := rfl
      _ = MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i))
            (MvPolynomial.rename (fun a : S => e a) G) := (MvPolynomial.aeval_rename _ _ _).symm
      _ = Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
          rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply]
  have hind : AlgebraicIndependent ℂ
      (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) := by
    rw [algebraicIndependent_iff]
    intro G hG
    by_contra w713276
    apply w533221 G w713276
    rw [key, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hG
    exact hG
  have h1 := hind.cardinalMk_le_trdeg
  have w592256 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤ n := by
    have h3 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤
        Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
      trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ p) Ideal.Quotient.mk_surjective
    have h4 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    rwa [h4] at h3
  rw [Cardinal.mk_coe_finset] at h1
  have h5 := Cardinal.toNat_le_toNat h1 (lt_of_le_of_lt w592256 Cardinal.natCast_lt_aleph0)
  rw [Cardinal.toNat_natCast] at h5
  unfold w211692.w455328 at hS
  omega

theorem w177671 {n : ℕ} {p q : Ideal (MvPolynomial (Fin n) ℂ)} (h : p ≤ q) {y : Fin n → ℂ}
    (hy : y ∈ w687955 q) : y ∈ w687955 p := fun F hF => hy F (h hF)

theorem w176554 {n : ℕ} (w740703 : w921263) (w117862 : w293061) (w240912 : w811975) (w182633 : w211692.S.w268760) (w702545 : w637994)
    (hC : ∀ n : ℕ, w847755 n) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (T' : Finset (Fin n)) (hT' : w507715 p T') (q : ℕ → Ideal (MvPolynomial (Fin n) ℂ))
    (hq : ∀ m, (q m).IsPrime) (hpq : ∀ m, p ≤ q m)
    (w877104 : ∀ m, w211692.w316019 (q m) < w211692.w316019 p)
    (hno : ∀ m : ℕ, ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ m, ¬ ∀ y ∈ w687955 (q m), w099071.v667774 N y i k) : False := by
  have hG : ∀ S : Finset (Fin T'.card), ∃ G : MvPolynomial S ℂ, S.card = w211692.w455328 p + 1 →
      G ≠ 0 ∧ MvPolynomial.rename (fun a : S => (T'.equivFin.symm a : Fin n)) G ∈ p := by
    intro S
    by_cases hS : S.card = w211692.w455328 p + 1
    · obtain ⟨G, h1, h2⟩ := w547718 p (fun a => (T'.equivFin.symm a : Fin n)) S hS
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose G hG using hG
  let w779472 : Finset ℂ := Finset.univ.biUnion (fun S => (G S).coeffs)
  let K0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (w779472 : Set ℂ)
  have w056709 : Countable K0 := w712734 w779472
  have w441858 : K0.FG := w940105 w779472
  have hx := fun m => w740703 n (q m) (hq m) K0 w056709
  choose x hxV w978447 hxg using hx
  have hxp : ∀ m, x m ∈ w687955 p := fun m => w177671 (hpq m) (hxV m)
  have w227885 : ∀ m, sInf {r : ℕ | w211692.w497635 (w687955 (q m)) r} < n + 1 := fun m =>
    Nat.lt_succ_of_le (Nat.sInf_le (w556940 _))
  have hww : ∀ m, w211692.w455328 (q m) < n + 1 := fun m => Nat.lt_succ_of_le (w718033 (q m))
  obtain ⟨⟨w744003, w821038⟩, hrw⟩ := w702545 (Fin (n + 1) × Fin (n + 1))
    (fun m => (⟨sInf {r : ℕ | w211692.w497635 (w687955 (q m)) r}, w227885 m⟩, ⟨w211692.w455328 (q m), hww m⟩))
  have w033942 : ∀ᶠ m in hyp, sInf {r : ℕ | w211692.w497635 (w687955 (q m)) r} = w744003.val ∧
      w211692.w455328 (q m) = w821038.val := by
    filter_upwards [hrw] with m hm
    rw [Prod.mk.injEq] at hm
    exact ⟨congrArg Fin.val hm.1, congrArg Fin.val hm.2⟩
  let x' : ℕ → Fin T'.card → ℂ := fun m => v625225 T' (x m)
  have w359813 : w981562 K0 x' w744003.val w821038.val := by
    refine ⟨?_, ?_⟩
    · filter_upwards [w033942] with m hm
      refine ⟨?_, ?_⟩
      · have w713276 : {r : ℕ | w211692.w497635 (w687955 (q m)) r}.Nonempty := ⟨n, w556940 _⟩
        have h1 := Nat.sInf_mem w713276
        rw [hm.1] at h1
        have h2 := ((w117862 n (q m) (hq m) (x m) (hxV m) (hxg m)).2 w744003.val).mp h1
        exact w276130 hT'.1 (hxp m) h2
      · rw [← hm.2]
        exact (w978447 m).trans (w242810 w182633 w240912 hT'.1 (hxp m) K0)
    · intro N a b hab
      have w000881 : ∀ᶠ m in hyp, N ≤ m :=
        Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite
          (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop N)
      filter_upwards [w000881] with m hm w245098
      refine hno m _ (T'.equivFin.symm a).2 _ (T'.equivFin.symm b).2 N hm fun y hy => ⟨?_, ?_⟩
      · exact (w117862 n (q m) (hq m) (x m) (hxV m) (hxg m)).1 N _ _ w245098 y hy
      · intro hab'
        have w249268 : a = b := T'.equivFin.symm.injective (Subtype.ext hab')
        rcases hab with h | h
        · exact absurd w249268 h
        · exact h
  have hC' := hC T'.card K0 w441858 x' w744003.val w821038.val w359813
  have hrk : w981450 K0 (Set.range (w141639 x')) ≤ w211692.w455328 p := by
    refine w568063 x' (w211692.w455328 p) fun S hS => ?_
    obtain ⟨h1, h2⟩ := hG S hS
    have hsub : ((G S).coeffs : Set ℂ) ⊆ Set.range (algebraMap K0 ℂ) := fun c hc =>
      ⟨⟨c, IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, hc⟩))⟩, rfl⟩
    obtain ⟨F, hF⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hsub
    refine ⟨F, fun hF0 => ?_, fun k => ?_⟩
    · rw [hF0, map_zero] at hF
      exact h1 hF.symm
    · rw [← MvPolynomial.aeval_map_algebraMap (A := ℂ), hF]
      have h3 : (fun a : S => x' k a) = (x k ∘ fun a : S => (T'.equivFin.symm a : Fin n)) := rfl
      rw [h3, ← MvPolynomial.aeval_rename]
      exact hxV k _ (hpq k h2)
  obtain ⟨m, hm⟩ := w033942.exists
  have h1 := w877104 m
  unfold w211692.w316019 at h1
  rw [hm.1, hm.2, ← hT'.2] at h1
  have h2 : ((T'.card + w821038.val : ℕ) : ℕ∞) ≤ ((w744003.val + w211692.w455328 p : ℕ) : ℕ∞) := by
    push_cast
    exact hC'.trans (add_le_add le_rfl hrk)
  have h3 : T'.card + w821038.val ≤ w744003.val + w211692.w455328 p := by exact_mod_cast h2
  omega

theorem w752273 (w740703 : w921263) (w117862 : w293061) (w240912 : w811975) (w182633 : w211692.S.w268760) (w702545 : w637994) : w254642 := by
  intro hC n p hp T' hT'
  refine ⟨w652806 w740703 w117862 p hp T' hT', ?_⟩
  by_contra hcon
  have hq : ∀ X : ℕ, ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ p ≤ q ∧
      w211692.w316019 q < w211692.w316019 p ∧
        ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ X, ¬ ∀ y ∈ w687955 q, w099071.v667774 N y i k := by
    intro X
    by_contra h'
    apply hcon
    refine ⟨X, fun q hq hpq w877104 => ?_⟩
    by_contra h''
    exact h' ⟨q, hq, hpq, w877104, fun i hi k hk N hN w264725 => h'' ⟨i, hi, k, hk, N, hN, w264725⟩⟩
  choose q hqp hpq w877104 hno using hq
  exact w176554 w740703 w117862 w240912 w182633 w702545 hC p T' hT' q hqp hpq w877104 hno

noncomputable def w470190 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) :
    MvPolynomial (Fin n) ℂ :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i))
    (MvPolynomial.X k) Φ

theorem w935218 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) (y : Fin n → ℂ) :
    MvPolynomial.eval y (w470190 Φ i k) = Polynomial.evalEval (y i) (y k) Φ := by
  unfold w470190
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval y).comp
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)) =
        Polynomial.evalRingHom (y i) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  rw [hc]
  induction Φ using Polynomial.induction_on with
  | C a => simp [Polynomial.evalEval]
  | add f g hf hg => simp only [Polynomial.eval₂_add, hf, hg, Polynomial.evalEval_add]
  | monomial k a _ => simp [Polynomial.evalEval]

theorem w264826 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime)
    (F : MvPolynomial (Fin n) ℂ) (hF : ∀ y ∈ w687955 q, MvPolynomial.eval y F = 0) : F ∈ q := by
  have h := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) q
  rw [hq.radical] at h
  rw [← h, MvPolynomial.mem_vanishingIdeal_iff]
  intro y hy
  simpa [MvPolynomial.coe_aeval_eq_eval] using hF y hy

theorem w866586 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) :
    (w687955 q).Nonempty := by
  by_contra w713276
  rw [Set.not_nonempty_iff_eq_empty] at w713276
  have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ q :=
    w264826 hq 1 (fun y hy => by rw [w713276] at hy; exact absurd hy (Set.notMem_empty y))
  exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)

theorem w981380 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : ∃ T', w507715 p T' := by
  have w713276 : {r : ℕ | w211692.w497635 (w687955 p) r}.Nonempty := ⟨n, w556940 _⟩
  obtain ⟨T, hT, w217862⟩ := Nat.sInf_mem w713276
  exact ⟨T, w217862, le_antisymm hT (Nat.sInf_le ⟨T, le_rfl, w217862⟩)⟩

theorem w324123 {n : ℕ} (w594065 : w810207) (e : ℤ) (p : Ideal (MvPolynomial (Fin n) ℂ)) :
    p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ w211692.w316019 q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → w211692.w316019 q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
  induction p using WellFoundedGT.induction with
  | _ p ih =>
  intro hp
  by_cases hd : w211692.w316019 p < e
  · refine ⟨{p}, ?_, fun q _ hpq _ => ⟨p, Finset.mem_singleton_self p, hpq⟩⟩
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    exact ⟨hp, le_rfl, hd⟩
  rw [not_lt] at hd
  obtain ⟨T', hT'⟩ := w981380 p
  obtain ⟨hno, X, hX⟩ := w594065 n p hp T' hT'
  let S : Finset (Fin n × Fin n × ℕ) :=
    (T' ×ˢ T' ×ˢ Finset.Icc 1 X).filter (fun a => a.1 = a.2.1 → 2 ≤ a.2.2)
  have key : ∀ a ∈ S, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ w211692.w316019 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → w211692.w316019 q < e →
          (∀ y ∈ w687955 q, w099071.v667774 a.2.2 y a.1 a.2.1) → ∃ q' ∈ Qs, q' ≤ q := by
    rintro ⟨i, k, N⟩ ha
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha
    obtain ⟨⟨hi, hk, hN1, -⟩, w500537⟩ := ha
    obtain ⟨Φ, -, hΦ⟩ := w099071.J.w697772 N hN1
    let I : Ideal (MvPolynomial (Fin n) ℂ) := p ⊔ Ideal.span {w470190 Φ i k}
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    have hnot : w470190 Φ i k ∉ p := by
      intro hmem
      refine hno i hi k hk N fun y hy => ⟨?_, w500537⟩
      have h0 := hy _ hmem
      rw [← hΦ, ← w935218]
      simpa [MvPolynomial.coe_aeval_eq_eval] using h0
    have w362322 : ∀ P ∈ hfin.toFinset, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ w211692.w316019 q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → P ≤ q → w211692.w316019 q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
      intro P hP
      rw [Set.Finite.mem_toFinset] at hP
      have hPprime : P.IsPrime := hP.1.1
      have hIP : I ≤ P := hP.1.2
      have hpP : p ≤ P := le_trans le_sup_left hIP
      have w217865 : w470190 Φ i k ∈ P :=
        hIP (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      have hlt : p < P := lt_of_le_of_ne hpP (fun h => hnot (h ▸ w217865))
      obtain ⟨Qs, h1, h2⟩ := ih P hlt hPprime
      exact ⟨Qs, fun q hq => ⟨(h1 q hq).1, hlt.le.trans (h1 q hq).2.1, (h1 q hq).2.2⟩, h2⟩
    choose f hf1 hf2 using w362322
    refine ⟨hfin.toFinset.attach.biUnion (fun P => f P.1 P.2), ?_, ?_⟩
    · intro q hq
      rw [Finset.mem_biUnion] at hq
      obtain ⟨P, -, w681560⟩ := hq
      exact hf1 P.1 P.2 q w681560
    · intro q hq hpq w877104 hrel
      have w810897 : w470190 Φ i k ∈ q := by
        refine w264826 hq _ fun y hy => ?_
        rw [w935218, hΦ]
        exact (hrel y hy).1
      have hIq : I ≤ q := sup_le hpq (by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact w810897)
      obtain ⟨P, w083501, w158248⟩ := Ideal.exists_minimalPrimes_le hIq
      have w224487 : P ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr w083501
      obtain ⟨q', w604528, w402867⟩ := hf2 P w224487 q hq w158248 w877104
      exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨P, w224487⟩, Finset.mem_attach _ _, w604528⟩, w402867⟩
  choose g hg1 hg2 using key
  refine ⟨S.attach.biUnion (fun a => g a.1 a.2), ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨a, -, hqa⟩ := hq
    exact hg1 a.1 a.2 q hqa
  · intro q hq hpq w877104
    obtain ⟨i, hi, k, hk, N, hNX, hrel⟩ := hX q hq hpq (lt_of_lt_of_le w877104 hd)
    obtain ⟨w253539, hy0⟩ := w866586 hq
    have hN1 : 1 ≤ N := (hrel w253539 hy0).v207317
    have hmem : ((i, k, N) : Fin n × Fin n × ℕ) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hi, hk, hN1, hNX⟩, (hrel w253539 hy0).2⟩
    obtain ⟨q', w799664, w402867⟩ := hg2 _ hmem q hq hpq w877104 hrel
    exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, w799664⟩, w402867⟩

theorem w356610 : w211692.Z.w130405 := fun w594065 _ p hp e => w324123 w594065 e p hp

noncomputable def w382937 {n : ℕ} (x : Fin n → ℂ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (MvPolynomial.eval x)

theorem w600640 {n : ℕ} (x : Fin n → ℂ) : (w382937 x).IsPrime := RingHom.ker_isPrime _

theorem w614246 {n : ℕ} {x y : Fin n → ℂ} (hy : y ∈ w687955 (w382937 x)) : y = x := by
  funext i
  have h := hy (MvPolynomial.X i - MvPolynomial.C (x i)) (by simp [w382937, RingHom.mem_ker])
  simpa [sub_eq_zero] using h

theorem w461148 {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ} (hx : x ∈ w687955 p) :
    p ≤ w382937 x := by
  intro F hF
  have h := hx F hF
  simpa [w382937, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h

theorem w586122 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ}
    (h : q ≤ w382937 x) : x ∈ w687955 q := by
  intro F hF
  have h' := h hF
  simpa [w382937, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h'

theorem w088620 {n : ℕ} {x : Fin n → ℂ} (w672386 : ∀ i, w974330 (x i)) :
    w211692.w316019 (w382937 x) ≤ 0 := by
  have h0 : w211692.w497635 (w687955 (w382937 x)) 0 :=
    ⟨∅, by simp, fun i => Or.inl ⟨x i, w672386 i, fun y hy => by rw [w614246 hy]⟩⟩
  have hs : sInf {r : ℕ | w211692.w497635 (w687955 (w382937 x)) r} = 0 := Nat.sInf_eq_zero.2 (Or.inl h0)
  unfold w211692.w316019
  rw [hs]
  simp

theorem w988463 : w211692.Z.w434440 := by
  intro w512847 A B hA hU n p hp
  obtain ⟨Qs, hQs, hcov⟩ := w512847 A B hA hU n p hp 1
  refine ⟨Qs, fun q hq => ⟨(hQs q hq).1, (hQs q hq).2.1, ?_⟩, ?_⟩
  · have := (hQs q hq).2.2
    omega
  · intro x hx w672386
    obtain ⟨q', hq', hle⟩ := hcov (w382937 x) (w600640 x) (w461148 hx)
      (lt_of_le_of_lt (w088620 w672386) one_pos)
    exact ⟨q', hq', w586122 hle⟩

theorem w996041 : w211692.Z.w355976 := by
  intro w000191 w686731 w717890 hK1 hK2 w053404 w156710 w594065 w087399 A B hA hU
  exact w087399 (w594065 (w118541 hA hU (w717890 w000191) w686731 hK1 hK2 w053404 w156710))

theorem w436839 : w211692.Z.w283421 := by
  intro w000191 w686731 w717890 hK1 hK2 w053404 w156710 w594065 w087399 w499744 A B hA hU
  exact w499744 (w087399 (w594065 (w118541 hA hU (w717890 w000191) w686731 hK1 hK2 w053404 w156710)))

theorem w323450 : w211692.Z.w995057 := by
  intro w000191 w686731 w717890 hK1 hK2 w053404 w156710 w594065 w087399 w287946
  exact w287946 (w996041 w000191 w686731 w717890 hK1 hK2 w053404 w156710 w594065 w087399)

end w211692.Z.w798481
