module
public import P.M70841
public import P.M02264
public import P.M17331
public import P.M27269
public import Mathlib.Algebra.DirectSum.Module

public section

noncomputable section

universe u

namespace w439130.w611278.v100749

open MvPolynomial w768258

variable {ι B : Type u} [CommRing B]

private lemma w598955 {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (w663971 ι B p).coeff.support) : ∃ e ∈ p.support, w277173 ι e = a := by
  classical
  simpa [w663971] using Finsupp.mapDomain_support ha

private lemma w656454 (J : Finset ι) (p : MvPolynomial ι B) :
    w964890 J (w663971 ι B p) := by
  intro a ha i _
  obtain ⟨e, -, rfl⟩ := w598955 ha
  simp [w277173]

private lemma w584440 (J : Finset ι) : w964890 J (0 : w529999 ι B) := by
  intro a ha
  simp at ha

private lemma w517768 [Fintype ι] (d : ℤ) :
    w257541 d (0 : w529999 ι B) := by
  intro a ha
  simp at ha

private lemma w140979 : Function.Injective (w277173 ι) := by
  intro e e' h
  ext i
  simpa [w277173] using congrFun h i

private lemma w646340 : Function.Injective (w663971 ι B) :=
  AddMonoidAlgebra.mapDomain_injective w140979

private lemma w318976 [Finite ι] {g : w529999 ι B} (hg : w964890 ∅ g) :
    ∃ p, w663971 ι B p = g := by
  refine ⟨AddMonoidAlgebra.comapDomain _ w140979 g,
    AddMonoidAlgebra.mapDomain_comapDomain ?_ _⟩
  intro a ha
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [w277173, hg a ha i (Finset.notMem_empty i)]

private lemma w357439 [Fintype ι] (p : MvPolynomial ι B) (d : ℤ) :
    w257541 d (w663971 ι B p) ↔
      p ∈ if 0 ≤ d then homogeneousSubmodule ι B d.toNat else ⊥ := by
  classical
  have hsupp : (w663971 ι B p).coeff.support = p.support.image (w277173 ι) :=
    Finsupp.mapDomain_support_of_injective w140979 _
  have hsum (e : ι →₀ ℕ) : ∑ i, w277173 ι e i = (e.degree : ℤ) := by
    simp [w277173, Finsupp.degree_eq_sum]
  have w795580 (e : ι →₀ ℕ) : e.degree = Finsupp.weight 1 e := by
    rw [Finsupp.degree_eq_weight_one]
    rfl
  simp only [w257541, hsupp, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hsum]
  split_ifs with hd
  · rw [mem_homogeneousSubmodule]
    refine ⟨fun h e he => ?_, fun h e he => ?_⟩
    · have := h e (mem_support_iff.2 he)
      rw [← w795580]
      omega
    · have := h (mem_support_iff.1 he)
      rw [← w795580] at this
      omega
  · rw [Submodule.mem_bot]
    refine ⟨fun h => ?_, fun h e he => ?_⟩
    · by_contra hp
      obtain ⟨e, he⟩ := support_nonempty.2 hp
      have := h e he
      omega
    · simp [h] at he

private def w203281 (κ : Type*) : (κ → MvPolynomial ι B) →ₗ[B] κ → w529999 ι B :=
  LinearMap.pi fun l =>
    AddMonoidAlgebra.mapDomainLinearMap B B (w277173 ι) ∘ₗ LinearMap.proj l

private lemma w449582 {κ : Type*} (v : κ → MvPolynomial ι B) :
    w203281 κ v = fun l => w663971 ι B (v l) :=
  rfl

private lemma w465952 {κ : Type*} {n : ℕ} {c : Finset ι → κ → w529999 ι B}
    (hc : w496534 n c) {J : Finset ι} (w513829 : J.card ≠ n) : c J = 0 :=
  by_contra fun h => w513829 (hc.card_eq J h)

private lemma w056835 [Fintype ι] {κ : Type*} {n : ℕ}
    {c : Finset ι → κ → w529999 ι B} (hc : w496534 n c) (hn : Fintype.card ι < n) :
    c = 0 :=
  funext fun J => w465952 hc fun h => by
    have := Finset.card_le_univ J
    omega

private def w905385 [LinearOrder ι] (M : Type*) [AddCommGroup M] [Module B M] :
    (Finset ι → M) →ₗ[B] Finset ι → M where
  toFun := w103277
  map_add' c c' := by
    ext J
    simp [w103277, Finset.sum_add_distrib]
  map_smul' b c := by
    ext J
    simp [w103277, Finset.smul_sum, smul_comm b]

private lemma w131543 [LinearOrder ι] {M : Type*} [AddCommGroup M] (w : M)
    (J : Finset ι) : w103277 (Pi.single ∅ w) J = if J.card = 1 then w else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    simp [w103277, Finset.filter_singleton]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Pi.single_eq_of_ne, smul_zero]
    intro he
    have h₁ := Finset.card_erase_of_mem hj
    have h₂ := Finset.card_pos.2 ⟨j, hj⟩
    rw [he, Finset.card_empty] at h₁
    omega

namespace w768258

variable (C : w768258 ι B)

private def w181149 : (Finset ι → Fin (C.rank 1) → w529999 ι B) →ₗ[B]
    Finset ι → Fin (C.rank 0) → w529999 ι B :=
  LinearMap.pi fun J =>
    ((Matrix.mulVecLin ((C.diff 0).map (w663971 ι B))).restrictScalars B) ∘ₗ LinearMap.proj J

private lemma w985148 (e : Finset ι → Fin (C.rank 1) → w529999 ι B) :
    C.w181149 e = C.w617093 0 e :=
  rfl

variable [Fintype ι]

private lemma w301948 {j : ℕ} {J : Finset ι} {d : ℤ}
    {v : Fin (C.rank j) → w529999 ι B} :
    v ∈ C.w078197 j J d ↔ ∀ l, w964890 J (v l) ∧ w257541 (d - C.twist j l) (v l) :=
  Iff.rfl

private def w725940 (j n : ℕ) (m : ℤ) :
    Submodule B (Finset ι → Fin (C.rank j) → w529999 ι B) :=
  Submodule.pi Set.univ fun J => if J.card = n then C.w078197 j J m else ⊥

variable {C} in
private lemma w756757 {j n : ℕ} {m : ℤ}
    {c : Finset ι → Fin (C.rank j) → w529999 ι B} :
    c ∈ C.w725940 j n m ↔ w496534 n c ∧ w614657 (C.v387757 j m) c := by
  simp only [w725940, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨⟨fun J w513829 => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;> have hc := h J <;>
      split_ifs at hc with hn
    · exact hn
    · exact absurd ((Submodule.mem_bot B).1 hc) w513829
    · exact (C.w301948.1 hc l).1
    · simpa [(Submodule.mem_bot B).1 hc] using w584440 J
    · exact (C.w301948.1 hc l).2
    · simpa [(Submodule.mem_bot B).1 hc] using w517768 _
  · rintro ⟨hc, hh⟩ J
    split_ifs with hn
    · exact fun l => ⟨hc.w658189 J l, hh J l⟩
    · exact (Submodule.mem_bot B).2 (w465952 hc hn)

private def w300483 (n : ℕ) (m : ℤ) : Submodule B (C.w725940 0 n m) :=
  ((C.w725940 1 n m).map C.w181149).comap (C.w725940 0 n m).subtype

private abbrev w400049 (n : ℕ) (m : ℤ) : Type u :=
  C.w725940 0 n m ⧸ C.w300483 n m

variable {C} in
private lemma w909501 {m : ℤ} {p : ℕ} (hp : Fintype.card ι < p) :
    Subsingleton (C.w400049 p m) := by
  have : Subsingleton (C.w725940 0 p m) := ⟨fun x y => Subtype.ext <| by
    rw [w056835 (w756757.1 x.2).1 hp,
      w056835 (w756757.1 y.2).1 hp]⟩
  exact (Submodule.mkQ_surjective _).subsingleton

private def w252018 (n : ℕ) (m : ℤ) (J : {J : Finset ι // J.card = n}) :
    C.w725940 0 n m →ₗ[B] C.w078197 0 J.1 m :=
  ((LinearMap.proj J.1).comp (C.w725940 0 n m).subtype).codRestrict _ fun c => by
    have := Submodule.mem_pi.1 c.2 J.1 (Set.mem_univ _)
    split_ifs at this with h
    · exact this
    · exact absurd J.2 h

private def w469867 (n : ℕ) (m : ℤ) :
    C.w725940 0 n m →ₗ[B] (J : {J : Finset ι // J.card = n}) → C.w717844 J.1 m :=
  LinearMap.pi fun J => (Submodule.mkQ _) ∘ₗ C.w252018 n m J

private lemma w025784 (n : ℕ) (m : ℤ) : Function.Surjective (C.w469867 n m) := by
  classical
  intro g
  choose r hr using fun J => Submodule.mkQ_surjective _ (g J)
  have hmem : (fun K => if h : K.card = n then (r ⟨K, h⟩ : Fin (C.rank 0) → w529999 ι B)
      else 0) ∈ C.w725940 0 n m := by
    refine Submodule.mem_pi.2 fun K _ => ?_
    dsimp only
    split_ifs with h
    · exact (r ⟨K, h⟩).2
    · exact zero_mem _
  refine ⟨⟨_, hmem⟩, funext fun J => ?_⟩
  rw [← hr J]
  simp only [w469867, LinearMap.pi_apply, LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  simp only [w252018, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  split_ifs with h
  · rfl
  · exact absurd J.2 h

private lemma w646336 (n : ℕ) (m : ℤ) :
    LinearMap.ker (C.w469867 n m) = C.w300483 n m := by
  classical
  ext ⟨c, hc⟩
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have w513829 : ∀ J : {J : Finset ι // J.card = n}, ∃ u ∈ C.w078197 1 J.1 m,
        ((C.diff 0).map (w663971 ι B)).mulVec u = c J.1 := by
      intro J
      have := congrFun h J
      simp only [w469867, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.mem_map] at this
      exact this
    choose u hu huc using w513829
    refine Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨fun K => if h : K.card = n then u ⟨K, h⟩ else 0, ?_, funext fun K => ?_⟩)
    · refine Submodule.mem_pi.2 fun K _ => ?_
      split_ifs with h
      · exact hu _
      · exact zero_mem _
    · rw [w985148, w617093]
      split_ifs with h
      · exact huc ⟨K, h⟩
      · simp [w465952 (w756757.1 hc).1 h]
  · intro h
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h)
    funext J
    simp only [w469867, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨e J.1, ?_, ?_⟩
    · have := Submodule.mem_pi.1 he J.1 (Set.mem_univ _)
      split_ifs at this with h'
      · exact this
      · exact absurd J.2 h'
    · exact congrFun hce J.1

variable {C}

private lemma w007559 {m : ℤ}
    (w997551 : ∀ J : Finset ι, J.Nonempty → Module.Flat B (C.w717844 J m)) {p : ℕ}
    (hp : 1 ≤ p) : Module.Flat B (C.w400049 p m) := by
  classical
  have (J : {J : Finset ι // J.card = p}) : Module.Flat B (C.w717844 J.1 m) :=
    w997551 J.1 (Finset.card_pos.1 (by rw [J.2]; omega))
  exact Module.Flat.of_linearEquiv
    (((Submodule.quotEquivOfEq _ _ (C.w646336 p m).symm).trans
      ((C.w469867 p m).quotKerEquivOfSurjective (C.w025784 p m))).trans
      (DirectSum.linearEquivFunOnFintype B _ _).symm)

variable (C)

variable [LinearOrder ι]

private lemma w204991 {j n : ℕ} {m : ℤ} {c : Finset ι → Fin (C.rank j) → w529999 ι B}
    (hc : c ∈ C.w725940 j n m) : w103277 c ∈ C.w725940 j (n + 1) m := by
  rw [w756757] at hc ⊢
  have h := w806771 ι B _ n (C.v387757 j m) c
  exact ⟨h.1 hc.1, h.2 hc.2⟩

private def w699657 (n : ℕ) (m : ℤ) :
    C.w725940 0 n m →ₗ[B] C.w725940 0 (n + 1) m :=
  (w905385 _).restrict fun _ hc => C.w204991 hc

private def w001199 (n : ℕ) (m : ℤ) : C.w400049 n m →ₗ[B] C.w400049 (n + 1) m :=
  (C.w300483 n m).mapQ (C.w300483 (n + 1) m) (C.w699657 n m) fun x hx => by
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    refine Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨w103277 e, C.w204991 he, ?_⟩)
    rw [w985148, (w320795 ι B C 0).1, ← w985148, hce]
    rfl

variable {C}

private lemma w610171 {m : ℤ} (h₀ : C.w063404 0 0 m)
    {c : Finset ι → Fin (C.rank 0) → w529999 ι B} (hc : c ∈ C.w725940 0 0 m)
    {e : Finset ι → Fin (C.rank 1) → w529999 ι B} (he : w496534 1 e)
    (hce : w103277 c = C.w617093 0 e) : c ∈ (C.w725940 1 0 m).map C.w181149 := by
  rw [w756757] at hc
  obtain ⟨b, f, -, -, hf, hfh, w934446⟩ := h₀ c e hc.1 hc.2 he hce
  refine Submodule.mem_map.2 ⟨f, w756757.2 ⟨hf, hfh⟩, funext fun J => ?_⟩
  rcases eq_or_ne J ∅ with rfl | w513829
  · rw [w934446]
    simp [w103277, w985148]
  · have hJ' : J.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 w513829)
    rw [w985148, w465952 hc.1 hJ']
    simp [w617093, w465952 hf hJ']

private lemma w029793 {m : ℤ} (h₀ : C.w063404 0 0 m) :
    Function.Injective (C.w001199 0 m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, w001199, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_comap.2
    (w610171 h₀ hc (w756757.1 he).1 hce.symm)

private lemma w799756 {m : ℤ} (hex : ∀ n ≤ Fintype.card ι, C.w063404 0 n m)
    (p : ℕ) : LinearMap.range (C.w001199 p m) = LinearMap.ker (C.w001199 (p + 1) m) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    simp only [LinearMap.mem_ker, Submodule.mkQ_apply, w001199, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have h : C.w699657 (p + 1) m (C.w699657 p m ⟨c, hc⟩) = 0 :=
      Subtype.ext (w147988 ι _ c)
    rw [h]
    exact zero_mem _
  · intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, w001199, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    have hc' := w756757.1 hc
    by_cases hp : p + 1 ≤ Fintype.card ι
    · obtain ⟨b, f, hb, w514821, hf, hfh, w934446⟩ :=
        hex (p + 1) hp c e hc'.1 hc'.2 (w756757.1 he).1 hce.symm
      refine ⟨Submodule.Quotient.mk ⟨b, w756757.2 ⟨hb, w514821⟩⟩, ?_⟩
      rw [w001199, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine Submodule.mem_comap.2 (Submodule.mem_map.2
        ⟨-f, neg_mem (w756757.2 ⟨hf, hfh⟩), ?_⟩)
      change C.w181149 (-f) = w103277 b - c
      rw [map_neg, w985148, w934446]
      abel
    · obtain rfl : c = 0 := w056835 hc'.1 (by omega)
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact zero_mem _


variable (C) in
private def w093318 (m : ℤ) : C.w189907 0 m →ₗ[B] C.w725940 0 0 m :=
  (LinearMap.single B (fun _ : Finset ι => Fin (C.rank 0) → w529999 ι B) ∅ ∘ₗ
    w203281 _ ∘ₗ (C.w189907 0 m).subtype).codRestrict _ fun v => by
    refine w756757.2 ⟨⟨fun J w513829 => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;>
      rcases eq_or_ne J ∅ with rfl | hJ'
    · rfl
    · simp [hJ'] at w513829
    · simpa [w449582] using w656454 ∅ (v.1 l)
    · simpa [hJ'] using w584440 J
    · simpa [w449582, w768258.v387757] using
        (w357439 _ _).2 (Submodule.mem_pi.1 v.2 l (Set.mem_univ _))
    · simpa [hJ'] using w517768 _

private lemma w585641 {m : ℤ} (v : C.w189907 0 m) :
    (C.w093318 m v : Finset ι → Fin (C.rank 0) → w529999 ι B) =
      Pi.single ∅ fun l => w663971 ι B (v.1 l) :=
  rfl

variable (C) in
private def w320640 (m : ℤ) : C.w189907 0 m →ₗ[B] C.w400049 0 m :=
  (C.w300483 0 m).mkQ ∘ₗ C.w093318 m

private lemma w948782 {m : ℤ} :
    Function.Surjective (C.w320640 m) := by
  intro x
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  have hc' := w756757.1 hc
  choose p hp using fun l => w318976 (hc'.1.w658189 ∅ l)
  have w573381 : p ∈ C.w189907 0 m := Submodule.mem_pi.2 fun l _ =>
    (w357439 _ _).1 (by rw [hp]; exact hc'.2 ∅ l)
  refine ⟨⟨p, w573381⟩, ?_⟩
  change (C.w300483 0 m).mkQ (C.w093318 m ⟨p, w573381⟩) = _
  congr 1
  apply Subtype.ext
  funext J
  rw [w585641]
  rcases eq_or_ne J ∅ with rfl | w513829
  · rw [Pi.single_eq_same]
    exact funext hp
  · rw [Pi.single_eq_of_ne w513829]
    exact (w465952 hc'.1
      (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 w513829))).symm

private lemma w587626 {m : ℤ} (h₀ : C.w063404 0 0 m) :
    LinearMap.ker (C.w320640 m) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.w189907 0 m).subtype := by
  ext v
  rw [LinearMap.mem_ker, w320640, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, w300483, Submodule.mem_comap, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨f, hf, hfv⟩ := Submodule.mem_map.1 h
    have hf' := w756757.1 hf
    choose u hu using fun l => w318976 (hf'.1.w658189 ∅ l)
    have hfu : f ∅ = fun l => w663971 ι B (u l) := funext fun l => (hu l).symm
    refine ⟨u, funext fun k => w646340 ?_⟩
    have := congrFun (congrFun hfv ∅) k
    rw [w585641, Pi.single_eq_same, w985148, w617093, hfu] at this
    rw [← this]
    simp [RingHom.map_mulVec, Function.comp_def]
  · rintro ⟨u, hu⟩
    refine w610171 h₀ (C.w093318 m v).2
      (e := fun J => if J.card = 1 then fun l => w663971 ι B (u l) else 0)
      ⟨fun J w513829 => ?_, fun J l => ?_⟩ ?_
    · by_contra h
      simp [h] at w513829
    · split_ifs
      · exact w656454 J (u l)
      · exact w584440 J
    · funext J
      rw [w585641, w131543, w617093]
      split_ifs
      · funext k
        rw [← hu]
        simp [RingHom.map_mulVec, Function.comp_def]
      · simp

private def w057243 {m : ℤ} (h₀ : C.w063404 0 0 m) : C.w582376 m ≃ₗ[B] C.w400049 0 m :=
  (Submodule.quotEquivOfEq _ _ (w587626 h₀).symm).trans
    ((C.w320640 m).quotKerEquivOfSurjective w948782)

end w768258

theorem w498011 : w702458 := by
  intro w947021 ι B _ _ _ _ C m hex w997551
  have h₀ := hex 0 (Nat.zero_le _)
  have : Module.Flat B (C.w400049 0 m) :=
    w947021 B (fun p => C.w400049 p m) (fun p => C.w001199 p m) (Fintype.card ι)
      (w029793 h₀) (w799756 hex)
      (fun _ hp => w909501 hp) (fun _ hp => w007559 w997551 hp)
  exact Module.Flat.of_linearEquiv (w057243 h₀)

end w439130.w611278.v100749


