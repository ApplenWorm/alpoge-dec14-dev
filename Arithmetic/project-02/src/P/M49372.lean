module
public import P.M45519
public import P.M40361
public import P.M84168
public import P.M97920

@[expose] public section

noncomputable section
namespace w387988.w430892.w525055
open MvPolynomial w439130.V.w618655

private theorem w266329 {S : w192698} {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    [IsScalarTower S.k S.E M] {H : AddSubgroup (S.G.v294081 S.E)} {ι : Type} (s : Finset ι) (f : ι → S.G.v294081 M)
    {a₀ : S.G.v294081 M} (h₀ : S.w785189 (H : Set (S.G.v294081 S.E)) a₀)
    (hf : ∀ i ∈ s, S.w785189 (H : Set (S.G.v294081 S.E)) (f i)) :
    S.w785189 (H : Set (S.G.v294081 S.E)) (∑ i ∈ s, f i) := by
  have h0 : S.w785189 (H : Set (S.G.v294081 S.E)) (0 : S.G.v294081 M) := by
    simpa using w932462.w683122.w946499 S H h₀ h₀
  refine Finset.sum_induction f (fun a => S.w785189 (H : Set (S.G.v294081 S.E)) a) (fun a b ha hb => ?_) h0 hf
  simpa using w932462.w683122.w946499 S H ha
    (w932462.w683122.w946499 S H h0 hb)

theorem w686094 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (w226031 : w880061 G) (S : w192698) {g : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.v294081 K₀} {w737203 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} {T₀ : Finset (Fin (S.r + 1))}
    (w512847 : S.w470033 g Z w737203 ζ T₀) (w336062 : S.w213036 Z = Set.univ) {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.v294081 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.w470033 g δ o b T) {H : AddSubgroup (S.G.v294081 S.E)}
    (hH : S.w213036 δ = H) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Algebra K₀ Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω] :
    ∃ (n : ℕ) (Ψ : S.G.v294081 Ω) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → Ω), 0 < n ∧ n ≤ G^[5] g ∧
      S.w785189 (H : Set (S.G.v294081 S.E))
        (n • S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z - Ψ) ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.v294081 S.E), s ∈ H →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
            (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
          S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω s →
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ) ∧
      S.ω.w402805 o' y ∧ Ψ.v753664 y ∧ ∀ l, w854558 (G^[3 * n + 10] g) (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (y l) := by
  classical
  obtain ⟨_, hD, -⟩ := id hS
  have w840286 : S.r + 1 ≤ g := hD.2.2.2.1
  have w890316 : v074912.v801307 G := hT.1.2.1
  have w912555 : v074912.v047363 G := hT.1.2.2.2.2.2.2.2.2.1
  set w956156 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z
  set x : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with w099048
  have hx : w956156.v753664 x := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) w512847.2.1
  have hxo : x w737203 = 1 := by simp [w099048, w512847.1.2.1]
  have w000881 : ∀ p : MvPolynomial (Fin (S.r + 1)) ℤ, aeval x p = algebraMap K₀ Ω (aeval ζ p) := fun p =>
    (w932462.w306758 (algebraMap K₀ Ω) ζ p).symm
  obtain ⟨R, K₁, _, _, _, κ, hR, w721173⟩ := w226031 S g θ hS K₀ Z w737203 ζ T₀ w512847 w336062 L δ o b T hδ
  have hlc : ∀ l, aeval x (R l).leadingCoeff ≠ 0 := fun l => by
    rw [w000881]
    exact (map_ne_zero _).2 (hR l).2
  obtain ⟨w432456, hex⟩ := w721173 Ω w956156 x hx hxo
  have w639494 : ∀ l, (R l).map (aeval x).toRingHom ≠ 0 := fun l h0 => by
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval x).toRingHom (hlc l)
    rw [h0, Polynomial.leadingCoeff_zero] at hlm
    exact hlc l hlm.symm
  set A : Set (S.G.v294081 Ω) :=
    {η | κ.w440010 S.E η ∧ δ.w440010 S.E (w956156 - η) ∧ ∃ y, η.v753664 y ∧ y w737203 = 1}
  set U : Finset (Fin (S.r + 1) → Ω) :=
    Fintype.piFinset fun l => ((R l).map (aeval x).toRingHom).roots.toFinset with hU
  have hyU : ∀ η ∈ A, ∀ y, η.v753664 y → y w737203 = 1 → y ∈ U := by
    rintro η ⟨hκη, w843660, -⟩ y hy hyo
    rw [Fintype.mem_piFinset]
    intro l
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (w639494 l), Polynomial.IsRoot, Polynomial.eval_map]
    exact w432456 η y hκη w843660 hy hyo l
  have w734129 : ∀ η ∈ A, ∃ y, η.v753664 y ∧ y w737203 = 1 := fun η hη => hη.2.2
  choose! w093081 w924030 w321228 using w734129
  have hmaps : Set.MapsTo w093081 A U := fun η hη => hyU η hη _ (w924030 η hη) (w321228 η hη)
  have hinj : Set.InjOn w093081 A := fun η hη η' w018422 e =>
    w473788.v294081.v753664.ext (w924030 η hη) (e ▸ w924030 η' w018422)
  have w004698 : A.Finite := Set.Finite.of_injOn hmaps hinj U.finite_toSet
  set Af := w004698.toFinset
  set Ψ := ∑ η ∈ Af, η
  have w463607 : Af.card ≤ (G g) ^ (S.r + 1) := by
    calc Af.card = A.ncard := (Set.ncard_eq_toFinset_card A w004698).symm
      _ ≤ (U : Set (Fin (S.r + 1) → Ω)).ncard := Set.ncard_le_ncard_of_injOn w093081 hmaps hinj U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ (G g) ^ (S.r + 1) := by
        rw [hU, Fintype.card_piFinset]
        refine (Finset.prod_le_pow_card _ _ _ fun l _ =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (Polynomial.natDegree_map_le.trans (hR l).1.1))).trans ?_
        simp
  have w462571 : (G g) ^ (S.r + 1) ≤ G^[5] g := by
    have h1 : g ≤ G g := (hG.v269580 g).le
    calc (G g) ^ (S.r + 1) ≤ (G g + 2) ^ (G g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G g) := hG.2 _
      _ = G^[2] g := rfl
      _ ≤ G^[5] g := hG.w324033 (by norm_num) le_rfl
  obtain ⟨w009972, y₀, w336326, w522544, hy0, w142184⟩ := hex inferInstance hlc
  have w604525 : w009972 ∈ Af := w004698.mem_toFinset.2 ⟨w336326, w522544, y₀, hy0, w142184⟩
  have hn : 0 < Af.card := Finset.card_pos.2 ⟨w009972, w604525⟩
  have w999408 : ∀ η ∈ Af, S.w785189 (H : Set (S.G.v294081 S.E)) (w956156 - η) := fun η hη => by
    have h1 := (S.w223748 δ (w956156 - η)).2 (w004698.mem_toFinset.1 hη).2.1
    rwa [hH] at h1
  have w005232 : S.w785189 (H : Set (S.G.v294081 S.E)) (Af.card • w956156 - Ψ) := by
    have e : Af.card • w956156 - Ψ = ∑ η ∈ Af, (w956156 - η) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const]
    rw [e]
    exact w266329 Af _ (w999408 w009972 w604525) w999408
  have hinv : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.v294081 S.E), s ∈ H →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) w956156 = w956156 + S.const Ω s →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ s hs w504167
    set φ : Ω →ₐ[S.k] Ω := (σ : Ω →ₐ[S.E] Ω).restrictScalars S.k
    have hspec : ∀ P : S.G.v294081 Ω, P.w440010 S.E (S.G.map S.homogeneous φ P) := fun P =>
      w473788.v294081.w068481 (AlgHom.id S.E Ω) Function.injective_id (σ : Ω →ₐ[S.E] Ω) P.1.rep
        (w473788.v294081.w627354 P) (S.G.w508735 S.homogeneous φ (w473788.v294081.w627354 P))
    have hφA : ∀ η ∈ Af, S.G.map S.homogeneous φ η ∈ Af := by
      intro η hη
      obtain ⟨hκη, w843660, y, hy, hyo⟩ := w004698.mem_toFinset.1 hη
      rw [w004698.mem_toFinset]
      have w375063 : S.w785189 (H : Set (S.G.v294081 S.E)) (S.G.map S.homogeneous φ (w956156 - η)) := by
        have h1 := (S.w223748 δ _).2 (w843660.trans (hspec (w956156 - η)))
        rwa [hH] at h1
      have w147230 := w366495.w929981 S H w375063 (H.neg_mem hs)
      have e : S.G.map S.homogeneous φ (w956156 - η) + S.const Ω (-s) = w956156 - S.G.map S.homogeneous φ η := by
        rw [map_sub, w504167, map_neg]
        abel
      rw [e] at w147230
      refine ⟨hκη.trans (hspec η), (S.w223748 δ _).1 (by rw [hH]; exact w147230),
        fun l => φ (y l), S.G.w508735 S.homogeneous φ hy, by simp [hyo]⟩
    have w102701 : Af.image (S.G.map S.homogeneous φ) = Af :=
      Finset.eq_of_subset_of_card_le (fun a ha => by
          obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ha
          exact hφA η hη)
        (by rw [Finset.card_image_of_injective _ (S.G.v439727 S.homogeneous φ)])
    calc S.G.map S.homogeneous φ Ψ = ∑ η ∈ Af, S.G.map S.homogeneous φ η := map_sum _ _ _
      _ = ∑ η ∈ Af.image (S.G.map S.homogeneous φ), η :=
          (Finset.sum_image (f := fun a => a) fun a _ a' _ e => S.G.v439727 S.homogeneous φ e).symm
      _ = Ψ := by rw [w102701]
  set w915658 : T₀ → Ω := fun t => algebraMap K₀ Ω (ζ t)
  have hind : AlgebraicIndependent ℚ w915658 := by
    have h1 : AlgebraicIndependent S.E w915658 :=
      w512847.2.2.1.map' (f := IsScalarTower.toAlgHom S.E K₀ Ω) (IsScalarTower.toAlgHom S.E K₀ Ω).toRingHom.injective
    exact (w192698.w588566 S w915658).1 h1
  let w725258 : w198150 := { K := Ω, τ := T₀, y := w915658, indep := hind }
  have hxs : ∀ l, w854558 g w915658 (x l) := fun l => by
    obtain ⟨P, hP0, hPb, hPz⟩ := w512847.2.2.2 l
    refine ⟨P, hP0, hPb, ?_⟩
    have e : (fun o : Option T₀ => o.elim (x l) w915658) =
        fun o => algebraMap K₀ Ω (o.elim (ζ l) fun t : T₀ => ζ t) := by
      funext o
      cases o <;> rfl
    change aeval (fun o : Option T₀ => o.elim (x l) w915658) P = 0
    rw [e]
    exact (w932462.w306758 (algebraMap K₀ Ω) _ P).symm.trans (by rw [hPz, map_zero])
  have hb1 : v992012 (G g) (1 : MvPolynomial (Fin (S.r + 1)) ℤ) := by
    have := (w951798 (Fin (S.r + 1)) (Fin (S.r + 1)) (G g) (G g) 0 0).2.2.2.1 1
      (by simp [Nat.one_le_two_pow])
    simpa using this
  have w639332 : ∀ l i, w854558 (G (G g)) w915658 (((R l).map (aeval x).toRingHom).coeff i) := fun l i => by
    rw [Polynomial.coeff_map]
    exact (w890316 w725258 (G g) (Fin (S.r + 1))).1 x _ (fun j => (hxs j).mono (hG.v269580 g).le)
      ⟨(R l).coeff i, 1, (hR l).1.2 i, hb1, by simp, by simp⟩
  have w910540 : ∀ η ∈ Af, ∀ l, w854558 (G^[4] g) w915658 (w093081 η l) := fun η hη l => by
    have w018422 := w004698.mem_toFinset.1 hη
    have hr : ((R l).map (aeval x).toRingHom).eval (w093081 η l) = 0 := by
      rw [Polynomial.eval_map]
      exact w432456 η _ w018422.1 w018422.2.1 (w924030 η w018422) (w321228 η w018422) l
    have w795580 : ((R l).map (aeval x).toRingHom).natDegree ≤ G (G g) :=
      Polynomial.natDegree_map_le.trans ((hR l).1.1.trans (hG.v269580 (G g)).le)
    have h1 := w770658 w912555 w725258 (w639494 l) w795580 (w639332 l) hr
    refine h1.mono ?_
    have hm : 2 * G (G g) + 2 ≤ G (G (G g)) :=
      le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ G (G g) + 2)).trans (hG.2 _))
    exact hG.1 hm
  have w224482 : S.w534570 (G^[4] g) θ := hS.mono (hG.w016201 4 g)
  obtain ⟨o', z, hz, w658518, hzs⟩ := w192698.w370454 S w890316 hG w224482 hind hn
    (fun i => (Af.equivFin.symm i : S.G.v294081 Ω)) (fun i => w093081 (Af.equivFin.symm i))
    (fun i => w924030 _ (w004698.mem_toFinset.1 (Af.equivFin.symm i).2))
    (fun i l => w910540 _ (Af.equivFin.symm i).2 l)
  have w498260 : ∑ i, (Af.equivFin.symm i : S.G.v294081 Ω) = Ψ := by
    rw [Equiv.sum_comp Af.equivFin.symm (fun a : Af => (a : S.G.v294081 Ω))]
    exact Finset.sum_coe_sort Af id
  rw [w498260] at w658518
  refine ⟨Af.card, Ψ, o', z, hn, w463607.trans w462571, w005232, hinv, hz, w658518, fun l => (hzs l).mono ?_⟩
  rw [← Function.iterate_add_apply]
  exact hG.w324033 (by omega) le_rfl

end w387988.w430892.w525055
