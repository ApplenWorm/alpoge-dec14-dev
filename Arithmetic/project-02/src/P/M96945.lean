module
public import P.M45519
public import P.M32233
public import P.M57073
public import P.M69894
public import P.M56819
public import P.M66818

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655 w473788

namespace w023077

private theorem w649717 {τ K : Type} [CommRing K] {e : ℕ} {x : K} (y : τ → K)
    (h : w536890 e fun _ : Unit => x) : w854558 e y x := by
  obtain ⟨p, hp, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) p, fun h0 => hp ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact hz

private theorem w174639 {τ Ω : Type} [Field Ω] [CharZero Ω] {y : τ → Ω}
    (hy : AlgebraicIndependent ℚ y) {e : ℕ} {x : Ω} (hx : w854558 e y x) (halg : IsAlgebraic ℚ x)
        :
    w536890 e fun _ : Unit => x := by
  obtain ⟨p, hp, hb, hz⟩ := w607049.w618655.w052406.w103468 hy hx halg
  exact ⟨p, hp, hb, hz⟩

private theorem v149023 (S : w192698) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E
    Ω] (e : S.E) :
    IsAlgebraic ℚ (algebraMap S.E Ω e) := by
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
theorem w242294 {G G' : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (w932139 : w301977
    G G')
    (w247499 : w116109 G) (w420806 : w660701 G) (S : w192698) {g : ℕ} {θ : S.k} (hA : S.v214945 g θ)
        {n : ℕ}
    {u : S.G.v294081 S.E} {y : Fin (S.r + 1) → S.E} {b : Fin (S.r + 1)} (hn : n ≠ 0) (hng : n ≤ g)
        (w247376 : n • u = 0)
    (huy : u.v753664 y) (hyb : y b = 1) (l : Fin (S.r + 1)) : w536890 (G' g) fun _ : Unit => y l :=
        by
  classical
  have hS := hA.1
  have hR : v074912.v801307 G := hT.1.2.1
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have w840286 : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hx : S.ω.w402805 b y := ⟨hA.2.1 b, hyb, fun i => huy.v754373 S.homogeneous i⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, w763151, hξ, -, hbasis, hsize, hspec, w132038⟩ :=
    w842550.w438013 hG w932139 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k))
      (fun i => i.elim) hx (fun i => i.elim) le_rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hS' : S.w534570 m θ := hS.mono hgm
  have hy : AlgebraicIndependent ℚ fun t : T => ξ t := (S.w588566 _).1 hbasis.1
  have w511839 : m ≤ G m := (hG.v269580 m).le
  obtain ⟨P, hP⟩ : ∃ P : S.G.v294081 Ω, P.v753664 ξ :=
    v294081.w345183 (ω := S.ω) S.homogeneous hξ.2.2 ⟨b, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have w990578 : T.card ≤ m := (T.card_le_univ.trans (by simp)).trans (w840286.trans hgm)
  obtain ⟨o₁, z, -, w592232, hzs⟩ := w247499 S m θ hS' Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (n : ℤ)) (by simpa using w990578)
    hbasis.1 (fun _ => ⟨hP, by simp only [Int.natAbs_natCast]; omega, hsize⟩)
  rw [Fin.sum_univ_one, natCast_zsmul] at w592232
  obtain ⟨o₂, c, hc, hc0, hcs⟩ := S.w783457 hR hS' hy hP hP hsize hsize
  rw [sub_self] at hc0
  obtain ⟨e, he⟩ := w171196 S hc0 hc.2.1
  have : IsEmpty (∅ : Finset (Fin (S.r + 1))) := ⟨fun t => Finset.notMem_empty _ t.2⟩
  have w692249 : S.w470033 (G m) (0 : S.G.v294081 Ω) o₂ c ∅ := by
    refine ⟨hc, hc0, algebraicIndependent_empty_type, fun l => w649717 _ ?_⟩
    refine w174639 hy (hcs l) ?_
    rw [← he l]
    exact v149023 S (e l)
  have w502008 : G (G m) ≤ G^[50] m := hG.w324033 (i := 2) (by norm_num) le_rfl
  have hgen : w206673 (G (G m)) ξ T y := by
    refine w645572 hspec hbasis.1 fun H hH w713276 => ?_
    have h := w132038 (rename some H) ((hH.rename _).mono w502008) (by rw [aeval_rename]; exact w713276)
    rwa [aeval_rename] at h
  obtain ⟨q, hq, hq'⟩ := w767202 S hspec (a := X) (P := P) (p := u) (by simpa using hP)
    (by simpa using huy) n
  have hloc : n • u ∈ S.w213036 (0 : S.G.v294081 Ω) := by rw [w247376]; exact w544540 S
  have hcard : Fintype.card (Fin (S.r + 1)) ≤ G m := by simp only [Fintype.card_fin]; omega
  have h0 := w420806 S (G m) Ω Ω (0 : S.G.v294081 Ω) o₂ c ∅ (by omega) w692249 (Fin (S.r + 1)) ξ T y hcard
    hbasis.1
    hgen (n • P) (n • u) q z hq hq' w592232 hzs hloc
  have w683593 : n • P = 0 := w956022 S h0
  have halg := w216671 S hP hξ hn w683593 l
  obtain ⟨t, ht⟩ : ∃ t, algebraMap S.E Ω t = ξ l :=
    RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one S.E (ξ l)
    (IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible halg.isIntegral)))
  have w500833 : y l = t := by
    have h := hspec (X l - C t) (by rw [map_sub, aeval_X, aeval_C, ht, sub_self])
    rwa [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
  obtain ⟨p, hp, hpb, hpz⟩ :=
    w174639 hy (hsize l) (by rw [← ht]; exact v149023 S t)
  refine ⟨p, hp, hpb.mono ((hG.w016201 50 m).trans w763151), ?_⟩
  rw [w500833]
  apply (algebraMap S.E Ω).injective
  rw [map_zero, ← hpz, ← ht, ← aeval_algebraMap_apply]
  rfl

end w023077

open w023077 in
theorem w874584 : w023077 := by
  intro G G' G'' w513829 hJ' hT w932139 w247499 w420806 S g θ hA
  have hG' : w767388 G' := hJ'.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨V, hVc, hV⟩ := w919866 hG' (G' g) S.E
  have h3 : G'^[3] g ≤ G'' g := by
    have h1 : 3 ≤ G'^[99] g :=
      le_trans (by norm_num) ((hG'.w397981 g).trans (hG'.w324033 (by norm_num) le_rfl))
    exact (hG'.w519721 h1).trans (by simpa using hJ'.2 g)
  have h1 : G' g ≤ G'' g := (hG'.w324033 (i := 1) (by norm_num) le_rfl).trans h3
  refine ⟨V, ⟨hVc.trans h3, fun t ht => ((hV t).1 ht).mono h1⟩, ?_⟩
  intro n u y b hn hng w247376 huy hyb l
  exact (hV _).2 (w242294 w513829.1 hT w932139 w247499 w420806 S hA hn hng w247376 huy hyb l)

end w387988.w430892
