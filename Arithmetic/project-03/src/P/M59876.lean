module
public import P.M52443
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

namespace w197102

variable {σ τ : Type} {G : ℕ → ℕ}



private theorem w577413 [Finite σ] {κ : Type} (I : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ) (N : ℕ)
    (w577065 : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f)) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ I, N ^ a₀ • F ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  choose! a ha using w577065
  refine ⟨1 + ∑ x ∈ s, a x, le_add_right le_rfl, ?_⟩
  have hle : I ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial σ ℤ) ((N : MvPolynomial σ ℤ) ^ (1 + ∑ x ∈ s, a x)))
      (Ideal.span (Set.range f)) := by
    rw [← hs, Ideal.span_le]
    intro x hx
    have hxI : x ∈ I := hs ▸ Ideal.subset_span hx
    have hax : a x ≤ 1 + ∑ y ∈ s, a y :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans (Nat.le_add_left _ _)
    have h1 := ha x hxI
    rw [nsmul_eq_mul, Nat.cast_pow] at h1
    show (N : MvPolynomial σ ℤ) ^ (1 + ∑ y ∈ s, a y) * x ∈ Ideal.span (Set.range f)
    rw [← Nat.sub_add_cancel hax, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  intro F hF
  have := hle hF
  simpa [nsmul_eq_mul, Nat.cast_pow] using this

private theorem w165189 {R : Type} [CommRing R] {J K : Ideal R} {c z : R} (hJK : ∀ y ∈ J, c * y ∈ K)
    (hz : z ∈ J.radical) : c * z ∈ K.radical := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨k + 1, ?_⟩
  have : (c * z) ^ (k + 1) = (c ^ k * z) * (c * z ^ k) := by ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (hJK _ hk)

private theorem w258436 {κ : Type} (q : κ → MvPolynomial σ ℤ) (u : MvPolynomial σ ℤ) (N : ℕ)
    (hN : (N : MvPolynomial (Option σ) ℤ) ∈ Ideal.span (Set.range fun o : Option κ =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j))) :
    C (N : ℤ) * u ∈ (Ideal.span (Set.range q)).radical := by
  classical
  set J := Ideal.span (Set.range q)
  let L := Localization.Away u
  let θ : MvPolynomial (Option σ) ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun o : Option σ => o.elim (IsLocalization.Away.invSelf u) fun i =>
      algebraMap (MvPolynomial σ ℤ) L (X i)
  have hθ : ∀ p, θ (rename some p) = algebraMap _ L p := by
    intro p
    have w855606 : (eval₂Hom (Int.castRingHom L) fun i => algebraMap (MvPolynomial σ ℤ) L (X i)) =
        algebraMap (MvPolynomial σ ℤ) L := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    show eval₂ _ _ (rename some p) = _
    rw [eval₂_rename]
    exact congrArg (fun ψ : MvPolynomial σ ℤ →+* L => ψ p) w855606
  have hmem : θ (N : MvPolynomial (Option σ) ℤ) ∈ J.map (algebraMap _ L) := by
    have h1 := Ideal.mem_map_of_mem θ hN
    rw [Ideal.map_span] at h1
    refine (Ideal.span_le.mpr ?_) h1
    rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
    cases o with
    | none =>
      simp only [Option.elim, map_sub, map_one, map_mul, hθ]
      have : θ (X none) = IsLocalization.Away.invSelf u := by simp [θ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
    | some j =>
      simp only [Option.elim, hθ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [map_natCast, ← map_natCast (algebraMap (MvPolynomial σ ℤ) L)] at hmem
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u) L).mp hmem
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers u) L] at hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := hx
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := hc
  simp only at hcx
  have w513829 : (N : MvPolynomial σ ℤ) * u ^ (j + i) ∈ J := by
    have : (N : MvPolynomial σ ℤ) * u ^ (j + i) = u ^ j * ((N : MvPolynomial σ ℤ) * u ^ i) := by ring
    rw [this, hcx]
    exact Ideal.mul_mem_left _ _ ha
  refine ⟨j + i + 1, ?_⟩
  have : (C (N : ℤ) * u) ^ (j + i + 1) = ((N : MvPolynomial σ ℤ) ^ (j + i) * u) * ((N : MvPolynomial σ ℤ) * u ^ (j + i)) := by
    rw [map_natCast]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ w513829

private theorem w814287 {w : σ → ℕ} {p : MvPolynomial σ ℤ} {e : ℕ} (hp : p.IsWeightedHomogeneous w e)
    (j : σ) : (pderiv j p).IsWeightedHomogeneous w (e - w j) ∧ (pderiv j p ≠ 0 → w j ≤ e) := by
  classical
  have key : ∀ m, (pderiv j p).coeff m ≠ 0 → Finsupp.weight w m + w j = e := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 := hp (left_ne_zero_of_mul hm)
    rw [map_add] at h1
    simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using h1
  refine ⟨fun m hm => ?_, fun h => ?_⟩
  · have := key m hm; omega
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h
    have := key m hm; omega




private theorem w607725 {ι : Type} [Fintype ι] [DecidableEq ι] {w : σ → ℕ} (v : ι → σ)
    (q : ι → MvPolynomial σ ℤ) (e : ι → ℕ) (hq : ∀ i, (q i).IsWeightedHomogeneous w (e i)) :
    ∃ d, (Matrix.of fun i j : ι => pderiv (v j) (q i)).det.IsWeightedHomogeneous w d := by
  classical
  refine ⟨∑ i, e i - ∑ i, w (v i), ?_⟩
  rw [← mem_weightedHomogeneousSubmodule, Matrix.det_apply]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_weightedHomogeneousSubmodule]
  by_cases h0 : ∏ i, (Matrix.of fun i j : ι => pderiv (v j) (q i)) (τ i) i = 0
  · rw [h0]; exact isWeightedHomogeneous_zero _ _ _
  have w713276 : ∀ i, pderiv (v i) (q (τ i)) ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp h0) i (Finset.mem_univ _)
  have hle : ∀ i, w (v i) ≤ e (τ i) := fun i => (w814287 (hq (τ i)) (v i)).2 (w713276 i)
  have hsum : ∑ i, (e (τ i) - w (v i)) = ∑ i, e i - ∑ i, w (v i) := by
    rw [Finset.sum_tsub_distrib _ fun i _ => hle i, Equiv.sum_comp τ e]
  rw [← hsum]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => (w814287 (hq (τ i)) (v i)).1

private def w175315 [Fintype σ] (d : ℕ) (p : MvPolynomial σ ℤ) : (σ → Fin (d + 1)) → Fin (2 ^ (d + 1) + 1) := fun v =>
  ⟨min (p.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ)) + 2 ^ d).toNat (2 ^ (d + 1)), by omega⟩

private theorem w797936 {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ p.support) (i : σ) :
    m i ≤ p.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hm)
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private theorem w775949 {d : ℕ} {p : MvPolynomial σ ℤ} (hp : v992012 d p) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ 2 ^ d := by
  classical
  by_cases hm : m ∈ p.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) hp.2
  · rw [notMem_support_iff.mp hm]; simp

private theorem w567003 [Fintype σ] (d : ℕ) : Set.InjOn (w175315 (σ := σ) d) {p | v992012 d p} := by
  classical
  intro p hp q hq hpq
  ext m
  by_cases w424745 : ∀ i, m i ≤ d
  · have h := congrFun hpq fun i => ⟨m i, Nat.lt_succ_of_le (w424745 i)⟩
    have hm : (Finsupp.equivFunOnFinite.symm fun i => ((⟨m i, Nat.lt_succ_of_le (w424745 i)⟩ : Fin (d + 1)) : ℕ)) = m := by
      ext i; simp
    simp only [w175315, hm, Fin.mk.injEq] at h
    have h1 := w775949 hp m
    have h2 := w775949 hq m
    have h3 : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    have h4 : ((2 ^ (d + 1) : ℕ) : ℤ) = 2 * 2 ^ d := by push_cast; ring
    omega
  · push Not at w424745
    obtain ⟨i, hi⟩ := w424745
    have hz : ∀ r : MvPolynomial σ ℤ, v992012 d r → r.coeff m = 0 := fun r hr => by
      by_contra h
      have := w797936 (mem_support_iff.mpr h) i
      have := hr.1
      omega
    rw [hz p hp, hz q hq]


private theorem w380956 (hG : w767388 G) {x y : ℕ} (hxy : x ≤ y) : (x + 2) ^ (x + 2) ≤ G y :=
  ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 y)

private theorem w598102 (hG : w767388 G) {x y : ℕ} (h : y ≤ (x + 2) ^ 2) : y ≤ G x :=
  h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (w380956 hG le_rfl))

private theorem w954386 (hG : w767388 G) {x y a b : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) (h : y ≤ a ^ b) : y ≤ G x :=
  h.trans (((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)).trans (w380956 hG le_rfl))

private theorem w655575 (hG : w767388 G) {n d : ℕ} (hnd : n ≤ d) : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ G (G d) := by
  have h1 : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ 2 ^ ((d + 2) * (d + 1) ^ n) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    rw [pow_succ 2 (d + 1)]
    have := Nat.one_le_two_pow (n := d + 1)
    omega
  have h2 : (d + 2) * (d + 1) ^ n ≤ G d := by
    refine le_trans ?_ (w380956 hG le_rfl)
    calc (d + 2) * (d + 1) ^ n ≤ (d + 2) * (d + 2) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (d + 2) ^ (n + 1) := by ring
      _ ≤ (d + 2) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine h1.trans ((Nat.pow_le_pow_right (by omega) h2).trans ?_)
  exact w954386 hG (a := 2) (b := G d) (by omega) (by omega) le_rfl

private theorem w452826 (Y : ℕ) : 3 * Y + 2 ≤ (Y + 2) ^ 2 := by nlinarith

private theorem w539095 (hG : w767388 G) {X a b c d e : ℕ} (hX : 3 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (hd : d ≤ X) (he : e ≤ X) : a * b * c * d * e ≤ G X := by
  refine w954386 hG (a := X) (b := 5) (by omega) (by omega) ?_
  have : X ^ 5 = X * X * X * X * X := by ring
  rw [this]
  gcongr




private theorem w586498 {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : v992012 g p) : v992012 g' p := (w951798 σ σ g g' p p).1 h hp
private theorem w480969 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : v992012 g p) : v992012 g (-p) := (w951798 σ σ g g p p).2.2.2.2.1 hp
private theorem w996726 {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : v992012 g p) (hq : v992012 g q) : v992012 (g + 1) (p + q) :=
  (w951798 σ σ g g p q).2.2.2.2.2.1 hp hq
private theorem w248387 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : v992012 g p) (hq : v992012 g' q) : v992012 (g + g') (p * q) :=
  (w951798 σ σ g g' p q).2.2.2.2.2.2.1 hp hq
private theorem w721313 (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) := (w951798 σ σ 0 0 0 0).2.2.1 i
private theorem w191211 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 m hm
private theorem w954167 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : v992012 g p) (i : σ) : v992012 (2 * g) (pderiv i p) :=
  (w951798 σ σ g g p p).2.2.2.2.2.2.2.2.1 hp i
private theorem w903527 {g : ℕ} {p : MvPolynomial σ ℤ} (f : σ → τ) (hp : v992012 g p) : v992012 g (rename f p) :=
  (w951798 σ τ g g p p).2.2.2.2.2.2.2.2.2.1 hp f
private theorem w975226 {g : ℕ} [Fintype τ] [DecidableEq τ] (w892880 : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, v992012 g (w892880 i j)) :
    v992012 (Fintype.card τ * (g + Fintype.card τ)) w892880.det :=
  (w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 w892880 h


end w197102

open w197102

variable {g M : ℕ}
theorem w617687 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {P : w466598 g M}
    {s B A S : ℕ} (hP : w340785 P s) (hsB : s ≤ B) (hBA : G^[7] B ≤ A) (w001722 : G^[3] A ≤ S)
    (w926297 : w131898 g M)
    (f : Fin B → MvPolynomial P.v185394 ℤ)
    (hf : ∀ j, f j ∈ P.v714870 ∧ v992012 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.v668546 e)
    (w577065 : ∀ F ∈ P.v714870, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.v185394 ℤ)
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f))
    (w703229 : ∀ f, v992012 B (W f)) (D : (Fin g → w935068 g M) → MvPolynomial P.v185394 ℤ)
    (hD : ∀ E, aeval P.w763552 (D E) = c * algebraMap (w034115 g) (w951984 g) (w829896 M E))
    (w826361 : ∀ E, v992012 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.v185394 ℤ)
    (hch : ∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ, (∀ σ, n σ ≠ 0 → w908040 σ) ∧
      aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w692956 M n))
    (w437142 : ∀ k, v992012 B (ch k))
    (w380926 : ∀ f, (W f).IsWeightedHomogeneous P.v668546 (w277345 g))
    (w706330 : ∀ E, (D E).IsWeightedHomogeneous P.v668546 (g + 2))
    (w967557 : ∀ k, (ch k).IsWeightedHomogeneous P.v668546 (4 ^ g))
 :
    ∃ (m : ℕ) (w667821 : Fin m → Fin r × Frame g M × (Fin g → w935068 g M))
      (eqn : ∀ α, w110054 P (w667821 α).2.1 → MvPolynomial P.v185394 ℤ) (Δ : Fin m → MvPolynomial P.v185394 ℤ),
      m ≤ S ∧ (∀ α i, eqn α i ∈ P.v714870) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.v668546 e) ∧
      (∀ α, (Matrix.of fun i j : w110054 P (w667821 α).2.1 => pderiv (j : P.v185394) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ F ∈ P.v714870, Δ α * F ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (w667821 α).2.1 ∉ P.v714870 ∧ D (w667821 α).2.2 ∉ P.v714870 ∧
        C (A ! : ℤ) * (ch (w667821 α).1 * D (w667821 α).2.2 * W (w667821 α).2.1) ∣ Δ α) ∧
      (∀ k f E, C (A ! : ℤ) * (ch k * D E * W f) ∈ (P.v714870 ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ α, (∀ i, eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ' : MvPolynomial P.v185394 ℤ),
        (∃ a, n ∣ S ! ^ a) ∧ Δ α = n • Δ' ∧ v992012 S Δ' ∧
        (Matrix.of fun i j : w110054 P (w667821 α).2.1 => pderiv (j : P.v185394) (eqn α i)).det ∣ Δ' ∧
        ∀ j, Δ' * f j ∈ Ideal.span (Set.range (eqn α)) := by
  classical
  have hgs : g ≤ s := by have := hP.level; omega
  have w611085 : 3 ≤ B := by have := hP.level; have := w926297.1; have := w926297.2.1; omega
  have hIs : Fintype.card P.v185394 ≤ s := by
    obtain ⟨τ, _, y, hy, -, hι, -⟩ := hP.sized
    rw [Fintype.card_sum] at hι
    omega
  have hIB : Fintype.card P.v185394 ≤ B := hIs.trans hsB
  have w536415 : Fintype.card (w935068 g M) ≤ B :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans hIB
  have w571671 : ∀ {i j : ℕ}, i ≤ j → G^[i] B ≤ G^[j] B := fun h => hG.w324033 h le_rfl
  have w826862 : B ≤ A := (w571671 (Nat.zero_le 7)).trans hBA
  have w774804 : A ≤ S := (hG.w016201 3 A).trans w001722
  have w272809 : G^[7] B ≤ S := hBA.trans w774804
  obtain ⟨a₀, ha₀, hn⟩ : ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ P.v714870, (A ! ^ a₀) • F ∈ Ideal.span (Set.range f) := by
    obtain ⟨a₀, ha₀, h⟩ := w577413 P.v714870 f (B !) w577065
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial w826862
    refine ⟨a₀, ha₀, fun F hF => ?_⟩
    rw [hc', mul_pow, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem _ _ (h F hF)
  let rep : Fin r → Fin r := fun k => (Finset.univ.filter fun j => ch j = ch k).min' ⟨k, by simp⟩
  have w768916 : ∀ k, ch (rep k) = ch k := fun k =>
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j => ch j = ch k) ⟨k, by simp⟩)).2
  have w387476 : ∀ k k', ch k = ch k' → rep k = rep k' := by
    intro k k' h
    simp only [rep]
    congr 1
    simp [h]
  have w383445 : ∀ k, rep (rep k) = rep k := fun k => w387476 _ _ (w768916 k)
  let minor : ∀ fr : Frame g M, (w110054 P fr → Fin B) → MvPolynomial P.v185394 ℤ := fun fr w996693 =>
    (Matrix.of fun i j : w110054 P fr => pderiv (j : P.v185394) (f (w996693 i))).det
  let good : (Σ t : Fin r × Frame g M × (Fin g → w935068 g M),
      (w110054 P t.2.1 → Fin B) × MvPolynomial P.v185394 ℤ) → Prop := fun x =>
    rep x.1.1 = x.1.1 ∧ W x.1.2.1 ∉ P.v714870 ∧ D x.1.2.2 ∉ P.v714870 ∧ v992012 (G^[2] B) x.2.2 ∧
      (∃ e, x.2.2.IsWeightedHomogeneous P.v668546 e) ∧
      ∀ F ∈ Ideal.span (Set.range f), x.2.2 * F ∈ Ideal.span (Set.range (f ∘ x.2.1))
  let Idx := {x // good x}
  let T := ((P.v185394 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) × Frame g M × (Fin g → w935068 g M) ×
    (P.v185394 → Option (Fin B)) × ((P.v185394 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1))
  let enc : Idx → T := fun x => (w175315 B (ch x.1.1.1), x.1.1.2.1, x.1.1.2.2,
    fun i => if hi : i ∈ w110054 P x.1.1.2.1 then some (x.1.2.1 ⟨i, hi⟩) else none, w175315 (G^[2] B) x.1.2.2)
  have w262127 : Function.Injective enc := by
    rintro ⟨⟨⟨k, fr, E⟩, w996693, h⟩, hx⟩ ⟨⟨⟨k', fr', E'⟩, w057020, h'⟩, hx'⟩ he
    have w681963 : (w175315 B (ch k), fr, E, _, w175315 (G^[2] B) h) = (w175315 B (ch k'), fr', E', _, w175315 (G^[2] B) h') := he
    simp only [Prod.mk.injEq] at w681963
    obtain ⟨h1, h2, h3, h4, h5⟩ := w681963
    subst h2 h3
    have hk : ch k = ch k' := w567003 B (w437142 k) (w437142 k') h1
    have w058584 : k = k' := calc k = rep k := hx.1.symm
      _ = rep k' := w387476 _ _    hk
      _ = k' := hx'.1
    subst w058584
    have hh : h = h' := w567003 _ hx.2.2.2.1 hx'.2.2.2.1 h5
    subst hh
    have hs : w996693 = w057020 := by
      funext i
      have := congrFun h4 i.1
      simpa [i.2] using this
    subst hs
    rfl
  let w674330 : Fintype ((P.v185394 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) := inferInstance
  let w399631 : Fintype (Frame g M) := inferInstance
  let w514551 : Fintype (Fin g → w935068 g M) := inferInstance
  let w532452 : Fintype (P.v185394 → Option (Fin B)) := inferInstance
  let w760360 : Fintype ((P.v185394 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) := inferInstance
  have : Finite T := by dsimp only [T]; infer_instance
  have : Finite Idx := Finite.of_injective enc w262127
  let _ : Fintype Idx := Fintype.ofFinite Idx
  have w555566 : 3 ≤ G^[4] B := le_trans (by norm_num) ((hG.w397981 B).trans (w571671 (by norm_num)))
  have w297803 : ∀ {y}, y ≤ G B → y ≤ G^[4] B := fun h => h.trans (w571671 (i := 1) (by norm_num))
  have w266059 : ∀ {y}, y ≤ G (G B) → y ≤ G^[4] B := fun h => h.trans (w571671 (i := 2) (by norm_num))
  have w280082 : Nat.card P.v185394 = Fintype.card P.v185394 := Nat.card_eq_fintype_card
  have hc1 : Nat.card ((P.v185394 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, w280082]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact w266059 (w655575 hG hIB)
  have w009678 : Nat.card (Frame g M) ≤ G^[4] B := by
    have hsi : Fintype.card (w574215 g) ≤ g * g :=
      (Fintype.card_subtype_le _).trans (by simp)
    rw [Nat.card_fun, Finite.card_option, Nat.card_eq_fintype_card (α := w935068 g M),
      Nat.card_eq_fintype_card (α := w574215 g)]
    have hgB : g * g ≤ B * B := Nat.mul_le_mul (hgs.trans hsB) (hgs.trans hsB)
    have hsq : B * B + 1 ≤ G B := w598102 hG (by nlinarith)
    refine w266059 ((w954386 hG (x := B * B + 1) (by nlinarith) (by omega) le_rfl).trans (hG.1 hsq))
  have hc3 : Nat.card (Fin g → w935068 g M) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := w935068 g M), Nat.card_eq_fintype_card (α := Fin g),
      Fintype.card_fin]
    exact w297803 (w954386 hG (by omega) (by omega) le_rfl)
  have w148024 : Nat.card (P.v185394 → Option (Fin B)) ≤ G^[4] B := by
    rw [Nat.card_fun, Finite.card_option, w280082, Nat.card_eq_fintype_card (α := Fin B), Fintype.card_fin]
    exact w297803 (w954386 hG (by omega) (by omega) le_rfl)
  have w377287 : Nat.card ((P.v185394 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, w280082]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact w655575 hG (hIB.trans (w571671 (Nat.zero_le 2)))
  have w390114 : Fintype.card Idx ≤ G^[5] B := by
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective enc w262127).trans ?_
    dsimp only [T]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact w539095 hG w555566 hc1 w009678 hc3 w148024 w377287
  let m := Fintype.card Idx
  let eq : Idx ≃ Fin m := Fintype.equivFin Idx
  let w667821 : Fin m → Fin r × Frame g M × (Fin g → w935068 g M) := fun α => (eq.symm α).1.1
  let eqn : ∀ α, w110054 P (w667821 α).2.1 → MvPolynomial P.v185394 ℤ := fun α i => f ((eq.symm α).1.2.1 i)
  let Δ' : Fin m → MvPolynomial P.v185394 ℤ := fun α => ch (w667821 α).1 * D (w667821 α).2.2 * W (w667821 α).2.1 *
    minor (w667821 α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2
  let n := A ! ^ a₀
  let Δ : Fin m → MvPolynomial P.v185394 ℤ := fun α => n • Δ' α
  have hcast : ∀ k : ℕ, (k : MvPolynomial P.v185394 ℤ) = C (k : ℤ) := fun k => (map_natCast C k).symm
  have hΔ : ∀ α, Δ α = C (n : ℤ) * Δ' α := fun α => by simp only [Δ, nsmul_eq_mul, hcast]
  have w716394 : ∀ α, v992012 (G^[4] B) (Δ' α) := by
    intro α
    have ht : Fintype.card (w110054 P (w667821 α).2.1) ≤ B :=
      (Fintype.card_le_of_injective _ Subtype.val_injective).trans hIB
    have w159613 := w975226 (Matrix.of fun i j : w110054 P (w667821 α).2.1 =>
      pderiv (j : P.v185394) (f ((eq.symm α).1.2.1 i))) fun i j => w954167 (hf _).2.1 _
    have h1 := w248387 (w248387 (w248387 (w248387 (w437142 (w667821 α).1) (w826361 (w667821 α).2.2))
      (w703229 (w667821 α).2.1)) w159613) (eq.symm α).2.2.2.2.1
    refine w586498 ?_ h1
    have w740289 : B + B + B + Fintype.card (w110054 P (w667821 α).2.1) *
        (2 * B + Fintype.card (w110054 P (w667821 α).2.1)) ≤ G (G B) := by
      refine le_trans ?_ (hG.1 (hG.v269580 B).le)
      refine w954386 hG (x := B) (a := B + 2) (b := 3) (by omega) (by omega) ?_
      have h4 := Nat.mul_le_mul ht (Nat.add_le_add_left ht (2 * B))
      have h3 : B * (2 * B + B) + (B + B + B) ≤ (B + 2) ^ 3 := by nlinarith [Nat.zero_le (B ^ 3)]
      linarith
    have h2 : G (G B) + G^[2] B ≤ G^[3] B := w598102 hG (by
      show G (G B) + G (G B) ≤ (G (G B) + 2) ^ 2
      nlinarith)
    calc _ ≤ G (G B) + G^[2] B := Nat.add_le_add_right w740289 _
      _ ≤ G^[3] B := h2
      _ ≤ G^[4] B := w571671 (by norm_num)
  refine ⟨m, w667821, eqn, Δ, w390114.trans ((w571671 (by norm_num)).trans w272809), fun α i => (hf _).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨w766643, w845982⟩ := (eq.symm α).2.2.2.2.2.1
    choose w160708 hef using fun j => (hf j).2.2
    obtain ⟨w293545, hdm⟩ := w607725 (w := P.v668546)
      (fun j : w110054 P (w667821 α).2.1 => (j : P.v185394)) (fun i => f ((eq.symm α).1.2.1 i))
      (fun i => w160708 ((eq.symm α).1.2.1 i)) fun i => hef _
    refine ⟨0 + (4 ^ g + (g + 2) + w277345 g + w293545 + w766643), ?_⟩
    rw [hΔ]
    exact (isWeightedHomogeneous_C _ _).mul ((((w967557 _).mul (w706330 _)).mul (w380926 _)).mul hdm |>.mul w845982)
  · intro α
    rw [hΔ]
    exact ((dvd_mul_left _ _).mul_right _).mul_left _
  · intro α F hF
    have hmem := (eq.symm α).2.2.2.2.2.2 _ (hn F hF)
    have e1 : Δ α * F = (ch (w667821 α).1 * D (w667821 α).2.2 * W (w667821 α).2.1 *
        minor (w667821 α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * (n • F)) := by
      rw [hΔ, nsmul_eq_mul, hcast]
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem
  · intro α
    refine ⟨(eq.symm α).2.2.1, (eq.symm α).2.2.2.1, ?_⟩
    obtain ⟨a', ha'⟩ : ∃ a', a₀ = a' + 1 := ⟨a₀ - 1, by omega⟩
    refine ⟨C ((A ! : ℤ) ^ a') * minor (w667821 α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2, ?_⟩
    have hnc : ((n : ℕ) : ℤ) = (A ! : ℤ) ^ a' * (A ! : ℤ) := by simp [n, ha', pow_succ]
    rw [hΔ, hnc]
    simp only [map_mul, map_pow, Δ']
    ring
  · intro k fr E
    set u := ch k * D E * W fr with hu
    let q : Fin B ⊕ Fin m → MvPolynomial P.v185394 ℤ := Sum.elim f Δ'
    let w146112 : Option (Fin B ⊕ Fin m) → MvPolynomial (Option P.v185394) ℤ := fun o =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j)
    have w911673 : G (G^[5] B) = G^[6] B := (Function.iterate_succ_apply' G 5 B).symm
    have h7 : G (G^[6] B) = G^[7] B := (Function.iterate_succ_apply' G 6 B).symm
    have w515378 : B ≤ G^[6] B := w571671 (Nat.zero_le 6)
    have hnz : (((G (G^[6] B))! : ℕ) : MvPolynomial (Option P.v185394) ℤ) ∈ Ideal.span (Set.range w146112) := by
      refine hT.2.1.2.2.2.1 (G^[6] B) (Option P.v185394) (Option (Fin B ⊕ Fin m)) w146112 ?_ ?_ ?_
      · rw [Fintype.card_option, Fintype.card_option, Fintype.card_sum (α := Fin B), Fintype.card_fin,
          Fintype.card_fin]
        have w349498 : B ≤ G^[5] B := w571671 (Nat.zero_le 5)
        rw [← w911673]
        refine w598102 hG (le_trans ?_ (w452826 _))
        omega
      · intro o
        cases o with
        | none =>
          have w108786 : v992012 (B + B + B) u := w248387 (w248387 (w437142 k) (w826361 E)) (w703229 fr)
          have h1 := w248387 (w721313 (none : Option P.v185394)) (w903527 some w108786)
          have h2 : v992012 (1 + (B + B + B)) (1 : MvPolynomial (Option P.v185394) ℤ) := by
            rw [← C_1]; exact w191211 1 (by simp [Nat.one_le_two_pow])
          have h3 := w996726 h2 (w480969 h1)
          show v992012 _ (1 - X none * rename some u)
          rw [sub_eq_add_neg]
          have hB1 : 1 + (B + B + B) + 1 ≤ G B := w598102 hG (by have := w452826 B; omega)
          exact w586498 (hB1.trans (w571671 (i := 1) (by norm_num))) h3
        | some j =>
          cases j with
          | inl j => exact w903527 some (w586498 w515378 (hf j).2.1)
          | inr α => exact w903527 some (w586498 (w571671 (by norm_num)) (w716394 α))
      · intro x
        by_contra hcon
        push Not at hcon
        let x' : P.v185394 → ℂ := fun i => x (some i)
        have w994600 : ∀ p : MvPolynomial P.v185394 ℤ, aeval x (rename some p) = aeval x' p := fun p => by
          rw [aeval_rename]; rfl
        have hx' : ∀ F ∈ P.v714870, aeval x' F = 0 := by
          intro F hF
          obtain ⟨a, ha⟩ := w577065 F hF
          have w441061 : Ideal.span (Set.range f) ≤ RingHom.ker (aeval x' : MvPolynomial P.v185394 ℤ →ₐ[ℤ] ℂ) := by
            rw [Ideal.span_le]
            rintro _ ⟨j, rfl⟩
            have := hcon (some (Sum.inl j))
            simp only [w146112, Option.elim, q, Sum.elim_inl, w994600] at this
            exact this
          have h1 := w441061 ha
          rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h1
          refine (mul_eq_zero.mp h1).resolve_left ?_
          exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero B)
        have w713276 : aeval x' (ch k * D E * W fr) ≠ 0 := by
          have h1 : aeval x (w146112 none) = 1 - x none * aeval x' (ch k * D E * W fr) := by
            simp only [w146112, Option.elim, map_sub, map_one, map_mul, aeval_X, w994600, hu]
          rw [hcon none] at h1
          intro h0
          rw [h0, mul_zero, sub_zero] at h1
          exact zero_ne_one h1
        obtain ⟨k', fr', E', w996693, h, hW', hD', hne', hb, hhom, w477261, w159613⟩ := w424313 hG hT hP hsB
          w926297 f hf w577065 hc W hW w703229 D hD w826361 ch hch w437142 w380926 w706330 w967557 x' hx' w713276
        let y : Idx := ⟨⟨(rep k', fr', E'), w996693, h⟩, w383445 k', hW', hD', hb, hhom, w477261⟩
        have hz := hcon (some (Sum.inr (eq y)))
        simp only [w146112, Option.elim, q, Sum.elim_inr, w994600] at hz
        have hy : eq.symm (eq y) = y := eq.symm_apply_apply y
        have w107972 : Δ' (eq y) = ch (rep k') * D E' * W fr' * minor fr' w996693 * h := by
          simp only [Δ', w667821]
          rw [hy]
        rw [w107972, w768916] at hz
        have hsplit : aeval x' (ch k' * D E' * W fr' * minor fr' w996693 * h) =
            aeval x' (ch k' * D E' * W fr') * aeval x' (h * minor fr' w996693) := by
          simp only [map_mul]; ring
        rw [hsplit] at hz
        exact mul_ne_zero hne' w159613 hz
    have w062432 := w258436 q u _ hnz
    have hJK : ∀ y ∈ Ideal.span (Set.range q), C (n : ℤ) * y ∈ P.v714870 ⊔ Ideal.span (Set.range Δ) := by
      intro y hy
      have hle : Ideal.span (Set.range q) ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial P.v185394 ℤ)
          (C (n : ℤ) : MvPolynomial P.v185394 ℤ)) (P.v714870 ⊔ Ideal.span (Set.range Δ)) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
        cases j with
        | inl j => exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (hf j).1)
        | inr α =>
          show C (n : ℤ) * Δ' α ∈ _
          rw [← hΔ]
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨α, rfl⟩)
      have := hle hy
      rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
    have h2 := w165189 hJK w062432
    obtain ⟨q0, w190203⟩ := Nat.factorial_dvd_factorial (h7 ▸ hBA : G (G^[6] B) ≤ A)
    refine Ideal.mem_radical_of_pow_mem (m := a₀ + 1) ?_
    have e1 : (C (A ! : ℤ) * u) ^ (a₀ + 1) =
        (C (q0 : ℤ) * u ^ a₀) * (C (n : ℤ) * (C (((G (G^[6] B))! : ℕ) : ℤ) * u)) := by
      simp only [n]
      rw [w190203]
      push_cast
      simp only [map_mul, map_pow]
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ h2
  · intro α
    refine ⟨fun i => ⟨_, rfl⟩, n, Δ' α, ⟨a₀, pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial w774804) _⟩, rfl,
      w586498 ((w571671 (by norm_num)).trans w272809) (w716394 α), (dvd_mul_left _ _).mul_right _, fun j => ?_⟩
    have hmem := (eq.symm α).2.2.2.2.2.2 (f j) (Ideal.subset_span ⟨j, rfl⟩)
    have e1 : Δ' α * f j = (ch (w667821 α).1 * D (w667821 α).2.2 * W (w667821 α).2.1 *
        minor (w667821 α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * f j) := by
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem

end w439130.w611278.w808686
